/*
 * FreeRTOS+TCP
 * Copyright (C) 2022 Amazon.com, Inc. or its affiliates.  All Rights Reserved.
 *
 * SPDX-License-Identifier: MIT
 *
 * Permission is hereby granted, free of charge, to any person obtaining a copy of
 * this software and associated documentation files (the "Software"), to deal in
 * the Software without restriction, including without limitation the rights to
 * use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of
 * the Software, and to permit persons to whom the Software is furnished to do so,
 * subject to the following conditions:
 *
 * The above copyright notice and this permission notice shall be included in all
 * copies or substantial portions of the Software.
 *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS
 * FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR
 * COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
 * IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN
 * CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
 *
 * http://aws.amazon.com/freertos
 * http://www.FreeRTOS.org
 */

/* Include Unity header */
#include "unity.h"

/* Include standard libraries */
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#include "FreeRTOS.h"
#include "FreeRTOS_IP.h"

#include "mock_task.h"
#include "mock_list.h"
#include "mock_queue.h"
#include "mock_FreeRTOS_Sockets.h"
#include "mock_FreeRTOS_Routing.h"
#include "mock_FreeRTOS_IP_Private.h"
#include "mock_NetworkBufferManagement.h"
#include "mock_FreeRTOS_DNS_Callback.h"
#include "mock_FreeRTOS_DNS_Cache.h"
#include "mock_FreeRTOS_DNS.h"
#include "mock_FreeRTOS_DNS_Networking.h"

#include "catch_assert.h"
#include "FreeRTOSIPConfig.h"
#include "FreeRTOS_DNS_Parser.h"
#include "FreeRTOS_DNS_Records.h"

/* ===========================   GLOBAL VARIABLES =========================== */

#define TEST_IPv4_ADDRESS_BYTES    { 192, 168, 1, 2 }
#define TEST_IPv6_ADDRESS_BYTES    { 0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0x02, 0x11, 0x22, 0xff, 0xfe, 0x33, 0x44, 0x55 }
#define TEST_MAX_RECORDS           8

extern BaseType_t xBufferAllocFixedSize;

static const uint8_t ucIPv4Address[ ipSIZE_OF_IPv4_ADDRESS ] = TEST_IPv4_ADDRESS_BYTES;
static const uint8_t ucIPv6Address[ ipSIZE_OF_IPv6_ADDRESS ] = TEST_IPv6_ADDRESS_BYTES;

static NetworkEndPoint_t xEndPoint;
static uint8_t ucEthernetBuffer[ ipconfigNETWORK_MTU + ipSIZE_OF_ETH_HEADER ];
static NetworkBufferDescriptor_t xNetworkBuffer;
static uint8_t ucDuplicateEthernetBuffer[ ipconfigNETWORK_MTU + ipSIZE_OF_ETH_HEADER ];
static NetworkBufferDescriptor_t xDuplicateBuffer;

/* Returned by pxUDPPayloadBuffer_to_NetworkBuffer(). */
static NetworkBufferDescriptor_t * pxBufferForPayload;

/* Set by a test to make pxDuplicateNetworkBufferWithDescriptor() fail. */
static BaseType_t xDuplicateFails;
/* The length requested by the last pxDuplicateNetworkBufferWithDescriptor() call. */
static size_t uxDuplicateLength;
/* Number of pxDuplicateNetworkBufferWithDescriptor() calls. */
static int iDuplicateCount;
/* Number of vReleaseNetworkBufferAndDescriptor() calls, always for the duplicate. */
static int iReleaseCount;
/* Number of replies sent with vReturnEthernetFrame(). */
static int iSendCount;
/* The buffer passed to the last vReturnEthernetFrame() call. */
static NetworkBufferDescriptor_t * pxSentBuffer;

/* The record table returned by the query hook, and its length. */
static DNSRecord_t xRecords[ TEST_MAX_RECORDS ];
static UBaseType_t uxRecordCount;
/* Set by a test to make the query hook return NULL. */
static BaseType_t xHookReturnsNull;
/* Number of xApplicationDNSRecordQueryHook_Multi() calls. */
static int iQueryHookCount;
/* Number of xApplicationDNSRecordsMatchedHook() calls. */
static int iMatchedHookCount;

/* Records that xApplicationDNSRecordsMatchedHook() marks as additional,
 * one bit per record, but only when record 0 is answered. */
static uint32_t ulAdditionalMask;

/* The DNS payload of the query, and the write position while building it. */
static uint8_t * pucPayload;
static uint8_t * pucWrite;

/* ============================  APPLICATION HOOKS  ========================= */

DNSRecord_t *xApplicationDNSRecordQueryHook_Multi( const struct xNetworkEndPoint * pxEP,
                                                   UBaseType_t * puxRecordCount )
{
    DNSRecord_t * pxReturn = xRecords;

    TEST_ASSERT_NOT_NULL( pxEP );
    iQueryHookCount++;
    *puxRecordCount = uxRecordCount;

    if( xHookReturnsNull == pdTRUE )
    {
        pxReturn = NULL;
    }

    return pxReturn;
}

void xApplicationDNSRecordsMatchedHook( void )
{
    UBaseType_t uxIndex;

    iMatchedHookCount++;

    if( xRecords[ 0 ].uxServeRecord == dnsRECORD_SERVE_ANSWER )
    {
        for(uxIndex = 0U; uxIndex < TEST_MAX_RECORDS; uxIndex++)
        {
            if( ( ulAdditionalMask & ( 1UL << uxIndex ) ) != 0U )
            {
                xRecords[ uxIndex ].uxServeRecord |= dnsRECORD_SERVE_ADDITIONAL;
            }
        }
    }
}

/* ============================  MOCK CALLBACKS  ============================ */

static uint16_t prvChar2u16( const uint8_t * pucPtr,
                             int cmock_num_calls )
{
    ( void ) cmock_num_calls;
    return ( uint16_t ) ( ( ( uint16_t ) pucPtr[ 0 ] << 8 ) | pucPtr[ 1 ] );
}

static NetworkBufferDescriptor_t *prvPayloadToBuffer( const void * pvBuffer,
                                                      int cmock_num_calls )
{
    ( void ) cmock_num_calls;

    if( pxBufferForPayload != NULL )
    {
        /* The code under test must pass the UDP payload of the received frame. */
        TEST_ASSERT_EQUAL_PTR( &( pxBufferForPayload->pucEthernetBuffer[ ipUDP_PAYLOAD_OFFSET_IPv4 ] ), pvBuffer );
    }

    return pxBufferForPayload;
}

static NetworkBufferDescriptor_t *prvDuplicate( const NetworkBufferDescriptor_t *const pxBuffer,
                                                size_t uxNewLength,
                                                int cmock_num_calls )
{
    NetworkBufferDescriptor_t * pxResult = NULL;

    ( void ) cmock_num_calls;
    iDuplicateCount++;
    uxDuplicateLength = uxNewLength;

    if( xDuplicateFails == pdFALSE )
    {
        TEST_ASSERT_LESS_OR_EQUAL( sizeof( ucDuplicateEthernetBuffer ), uxNewLength );
        ( void ) memcpy( ucDuplicateEthernetBuffer, pxBuffer->pucEthernetBuffer, pxBuffer->xDataLength );
        xDuplicateBuffer.pucEthernetBuffer = ucDuplicateEthernetBuffer;
        xDuplicateBuffer.xDataLength = uxNewLength;
        xDuplicateBuffer.pxEndPoint = pxBuffer->pxEndPoint;
        pxResult = &xDuplicateBuffer;
    }

    return pxResult;
}

static void prvRelease( NetworkBufferDescriptor_t *const pxBuffer,
                        int cmock_num_calls )
{
    ( void ) cmock_num_calls;
    TEST_ASSERT_EQUAL_PTR( &xDuplicateBuffer, pxBuffer );
    iReleaseCount++;
}

static void prvReturnFrame( NetworkBufferDescriptor_t * pxBuffer,
                            BaseType_t xReleaseAfterSend,
                            int cmock_num_calls )
{
    ( void ) cmock_num_calls;
    TEST_ASSERT_EQUAL( pdFALSE, xReleaseAfterSend );
    pxSentBuffer = pxBuffer;
    iSendCount++;
}

/* ============================  TEST FIXTURES  ============================= */

void setUp( void )
{
    ( void ) memset( &xEndPoint, 0, sizeof( xEndPoint ) );
    ( void ) memset( ucEthernetBuffer, 0, sizeof( ucEthernetBuffer ) );
    ( void ) memset( &xNetworkBuffer, 0, sizeof( xNetworkBuffer ) );
    ( void ) memset( ucDuplicateEthernetBuffer, 0, sizeof( ucDuplicateEthernetBuffer ) );
    ( void ) memset( &xDuplicateBuffer, 0, sizeof( xDuplicateBuffer ) );
    ( void ) memset( xRecords, 0, sizeof( xRecords ) );

    xBufferAllocFixedSize = pdFALSE;

    ( void ) memcpy( &( xEndPoint.ipv4_settings.ulIPAddress ), ucIPv4Address, sizeof( ucIPv4Address ) );
    ( void ) memcpy( xEndPoint.ipv6_settings.xIPAddress.ucBytes, ucIPv6Address, sizeof( ucIPv6Address ) );
    xEndPoint.bits.bIPv6 = pdFALSE_UNSIGNED;

    xNetworkBuffer.pucEthernetBuffer = ucEthernetBuffer;
    xNetworkBuffer.xDataLength = sizeof( ucEthernetBuffer );
    xNetworkBuffer.pxEndPoint = &xEndPoint;
    pxBufferForPayload = &xNetworkBuffer;

    xDuplicateFails = pdFALSE;
    uxDuplicateLength = 0U;
    iDuplicateCount = 0;
    iReleaseCount = 0;
    iSendCount = 0;
    pxSentBuffer = NULL;

    uxRecordCount = 0U;
    xHookReturnsNull = pdFALSE;
    iQueryHookCount = 0;
    iMatchedHookCount = 0;
    ulAdditionalMask = 0U;

    pucPayload = &( ucEthernetBuffer[ ipUDP_PAYLOAD_OFFSET_IPv4 ] );
    pucWrite = &( pucPayload[ sizeof( DNSMessage_t ) ] );

    usChar2u16_Stub( prvChar2u16 );
    pxUDPPayloadBuffer_to_NetworkBuffer_Stub( prvPayloadToBuffer );
    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );
    usGenerateChecksum_IgnoreAndReturn( 0U );
    usGenerateProtocolChecksum_IgnoreAndReturn( 0U );
    pxDuplicateNetworkBufferWithDescriptor_Stub( prvDuplicate );
    vReleaseNetworkBufferAndDescriptor_Stub( prvRelease );
    vReturnEthernetFrame_Stub( prvReturnFrame );
}

void tearDown( void )
{
}

/* ===============================  HELPERS  ================================ */

static uint16_t prvRead16( const uint8_t * pucPtr )
{
    return ( uint16_t ) ( ( ( uint16_t ) pucPtr[ 0 ] << 8 ) | pucPtr[ 1 ] );
}

static uint32_t prvRead32( const uint8_t * pucPtr )
{
    return ( ( uint32_t ) prvRead16( pucPtr ) << 16 ) | prvRead16( &( pucPtr[ 2 ] ) );
}

/* Encode a dotted name as DNS labels, returns the number of bytes. */
static size_t prvEncodeName( uint8_t * pucOutput,
                             const char * pcName )
{
    size_t uxOut = 0U;
    const char * pcLabel = pcName;

    for( ;; )
    {
        const char * pcDot = strchr( pcLabel, '.' );
        size_t uxLength = ( pcDot != NULL ) ? ( size_t ) ( pcDot - pcLabel ) : strlen( pcLabel );

        pucOutput[ uxOut ] = ( uint8_t ) uxLength;
        ( void ) memcpy( &( pucOutput[ uxOut + 1U ] ), pcLabel, uxLength );
        uxOut += uxLength + 1U;

        if( pcDot == NULL )
        {
            break;
        }

        pcLabel = &( pcDot[ 1 ] );
    }

    pucOutput[ uxOut ] = 0U;
    return uxOut + 1U;
}

static size_t prvOffset( void )
{
    return ( size_t ) ( pucWrite - pucPayload );
}

static void prvSetQuestionCount( uint16_t usQuestions )
{
    pucPayload[ 4 ] = ( uint8_t ) ( usQuestions >> 8 );
    pucPayload[ 5 ] = ( uint8_t ) ( usQuestions & 0xFFU );
}

static void prvPushName( const char * pcName )
{
    pucWrite += prvEncodeName( pucWrite, pcName );
}

/* Push a single label of the given length, which may contain NUL bytes. */
static void prvPushRawLabel( const char * pcData,
                             size_t uxLength )
{
    pucWrite[ 0 ] = ( uint8_t ) uxLength;
    ( void ) memcpy( &( pucWrite[ 1 ] ), pcData, uxLength );
    pucWrite += uxLength + 1U;
}

static void prvPushEnd( void )
{
    *pucWrite = 0U;
    pucWrite++;
}

static void prvPushPointer( size_t uxOffset )
{
    pucWrite[ 0 ] = ( uint8_t ) ( dnsNAME_IS_OFFSET | ( uxOffset >> 8 ) );
    pucWrite[ 1 ] = ( uint8_t ) ( uxOffset & 0xFFU );
    pucWrite += 2;
}

static void prvPushTypeAndClass( uint16_t usType,
                                 uint16_t usClass )
{
    pucWrite[ 0 ] = ( uint8_t ) ( usType >> 8 );
    pucWrite[ 1 ] = ( uint8_t ) ( usType & 0xFFU );
    pucWrite[ 2 ] = ( uint8_t ) ( usClass >> 8 );
    pucWrite[ 3 ] = ( uint8_t ) ( usClass & 0xFFU );
    pucWrite += 4;
}

static void prvPushTypeClass( uint16_t usType )
{
    prvPushTypeAndClass( usType, dnsCLASS_IN );
}

static void prvQuestion( const char * pcName,
                         uint16_t usType )
{
    prvPushName( pcName );
    prvPushTypeClass( usType );
}

/* Push a question whose name is the labels in pcLabels, or none when NULL,
 * ending in a compression pointer to uxOffset. */
static void prvQuestionWithPtr( const char * pcLabels,
                                size_t uxOffset,
                                uint16_t usType )
{
    if( pcLabels != NULL )
    {
        prvPushName( pcLabels );
        /* The name continues at the pointer, drop the terminator. */
        pucWrite--;
    }

    prvPushPointer( uxOffset );
    prvPushTypeClass( usType );
}

static void prvHandle( uint16_t usPort )
{
    vDNSRecords_HandleQuery( pucPayload, prvOffset(), usPort );
}

static const uint8_t *prvResponse( void )
{
    TEST_ASSERT_NOT_NULL( pxSentBuffer );
    return &( pxSentBuffer->pucEthernetBuffer[ ipUDP_PAYLOAD_OFFSET_IPv4 ] );
}

/* The reply ends at pucEnd: check the frame length set by prepareReplyDNSMessage(). */
static void prvCheckSentLength( const uint8_t * pucEnd )
{
    size_t uxDNSLength = ( size_t ) ( pucEnd - prvResponse() );

    TEST_ASSERT_EQUAL( uxDNSLength + ipSIZE_OF_IPv4_HEADER + ipSIZE_OF_UDP_HEADER + ipSIZE_OF_ETH_HEADER,
                       pxSentBuffer->xDataLength );
}

static void prvCheckHeader( uint16_t usFlags,
                            uint16_t usQuestions,
                            uint16_t usAnswers,
                            uint16_t usAdditionalRRs )
{
    const uint8_t * pucResponse = prvResponse();

    TEST_ASSERT_EQUAL_HEX16( usFlags, prvRead16( &( pucResponse[ 2 ] ) ) );
    TEST_ASSERT_EQUAL_UINT16( usQuestions, prvRead16( &( pucResponse[ 4 ] ) ) );
    TEST_ASSERT_EQUAL_UINT16( usAnswers, prvRead16( &( pucResponse[ 6 ] ) ) );
    TEST_ASSERT_EQUAL_UINT16( 0U, prvRead16( &( pucResponse[ 8 ] ) ) );
    TEST_ASSERT_EQUAL_UINT16( usAdditionalRRs, prvRead16( &( pucResponse[ 10 ] ) ) );
}

/* Check the resource record at *ppucRecord, advance *ppucRecord past it, and
 * return a pointer to its data. */
static const uint8_t *prvCheckRecord( const uint8_t ** ppucRecord,
                                      const char * pcName,
                                      uint16_t usType,
                                      uint16_t usDataLength )
{
    uint8_t ucEncoded[ 256 ];
    size_t uxNameLength = prvEncodeName( ucEncoded, pcName );
    const uint8_t * pucRecord = *ppucRecord;

    TEST_ASSERT_EQUAL_MEMORY( ucEncoded, pucRecord, uxNameLength );
    pucRecord = &( pucRecord[ uxNameLength ] );
    TEST_ASSERT_EQUAL_HEX16( usType, prvRead16( pucRecord ) );
    TEST_ASSERT_EQUAL_HEX16( dnsCLASS_IN, prvRead16( &( pucRecord[ 2 ] ) ) );
    TEST_ASSERT_EQUAL_UINT32( dnsLLMNR_TTL_VALUE, prvRead32( &( pucRecord[ 4 ] ) ) );
    TEST_ASSERT_EQUAL_UINT16( usDataLength, prvRead16( &( pucRecord[ 8 ] ) ) );

    *ppucRecord = &( pucRecord[ 10U + usDataLength ] );
    return &( pucRecord[ 10 ] );
}

/* Add a record to the table returned by the query hook. */
static DNSRecord_t *prvAddRecord( uint16_t usType,
                                  const char * pcName )
{
    DNSRecord_t * pxRecord;

    TEST_ASSERT_LESS_THAN( TEST_MAX_RECORDS, uxRecordCount );
    pxRecord = &( xRecords[ uxRecordCount ] );
    pxRecord->usRecordType = usType;
    pxRecord->pcName = pcName;
    uxRecordCount++;

    return pxRecord;
}

static void prvAssertNoReply( void )
{
    TEST_ASSERT_EQUAL( 0, iSendCount );
    TEST_ASSERT_EQUAL( iDuplicateCount, iReleaseCount );
}

/* =============================  TEST CASES  =============================== */

/**
 * @brief An mDNS question for an A record is answered with the address of the
 *        end-point, without a questions section.
 */
void test_vDNSRecords_HandleQuery_mdns_a_record( void )
{
    const uint8_t * pucRecord;
    const uint8_t * pucData;
    DNSRecord_t * pxRecord;

    pxRecord = prvAddRecord( dnsTYPE_A_HOST, "freertos.local" );
    prvSetQuestionCount( 1 );
    prvQuestion( "freertos.local", dnsTYPE_A_HOST );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iQueryHookCount );
    TEST_ASSERT_EQUAL( 1, iMatchedHookCount );
    TEST_ASSERT_EQUAL( 1, iSendCount );
    TEST_ASSERT_EQUAL_PTR( &xDuplicateBuffer, pxSentBuffer );
    TEST_ASSERT_EQUAL( 1, iReleaseCount );
    TEST_ASSERT_EQUAL( dnsRECORD_SERVE_ANSWER, pxRecord->uxServeRecord );

    prvCheckHeader( dnsMDNS_FLAGS_IS_RESPONSE, 0U, 1U, 0U );
    pucRecord = &( prvResponse()[ sizeof( DNSMessage_t ) ] );
    pucData = prvCheckRecord( &pucRecord, "freertos.local", dnsTYPE_A_HOST, ipSIZE_OF_IPv4_ADDRESS );
    TEST_ASSERT_EQUAL_MEMORY( ucIPv4Address, pucData, ipSIZE_OF_IPv4_ADDRESS );

    prvCheckSentLength( pucRecord );
    TEST_ASSERT_EQUAL( sizeof( DNSMessage_t ) + sizeof( UDPHeader_t ) + sizeof( EthernetHeader_t ) + ipSIZE_OF_IPv4_HEADER +
                       ( strlen( "freertos.local" ) + 2U ) + 10U + ipSIZE_OF_IPv4_ADDRESS,
                       uxDuplicateLength );
}

/**
 * @brief An LLMNR response repeats the questions section, and the answers
 *        follow it.
 */
void test_vDNSRecords_HandleQuery_llmnr_keeps_questions( void )
{
    const uint8_t * pucRecord;
    size_t uxQuestionsEnd;
    uint8_t ucQuestions[ 64 ];

    prvAddRecord( dnsTYPE_A_HOST, "freertos" );
    prvSetQuestionCount( 1 );
    prvQuestion( "freertos", dnsTYPE_A_HOST );
    uxQuestionsEnd = prvOffset();
    ( void ) memcpy( ucQuestions, &( pucPayload[ sizeof( DNSMessage_t ) ] ), uxQuestionsEnd - sizeof( DNSMessage_t ) );

    prvHandle( ipLLMNR_PORT );

    TEST_ASSERT_EQUAL( 1, iSendCount );
    prvCheckHeader( dnsLLMNR_FLAGS_IS_RESPONSE, 1U, 1U, 0U );
    TEST_ASSERT_EQUAL_MEMORY( ucQuestions, &( prvResponse()[ sizeof( DNSMessage_t ) ] ), uxQuestionsEnd - sizeof( DNSMessage_t ) );

    pucRecord = &( prvResponse()[ uxQuestionsEnd ] );
    ( void ) prvCheckRecord( &pucRecord, "freertos", dnsTYPE_A_HOST, ipSIZE_OF_IPv4_ADDRESS );
    prvCheckSentLength( pucRecord );
}

/**
 * @brief Name comparison is case insensitive.
 */
void test_vDNSRecords_HandleQuery_case_insensitive( void )
{
    prvAddRecord( dnsTYPE_A_HOST, "FreeRTOS.local" );
    prvSetQuestionCount( 1 );
    prvQuestion( "fREErtos.LOCAL", dnsTYPE_A_HOST );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iSendCount );
}

/**
 * @brief Names that differ, are a prefix, or have a longer label do not match.
 */
void test_vDNSRecords_HandleQuery_name_mismatch( void )
{
    prvAddRecord( dnsTYPE_A_HOST, "freertos.local" );
    prvSetQuestionCount( 4 );
    prvQuestion( "freertos", dnsTYPE_A_HOST );
    prvQuestion( "freertos.local.org", dnsTYPE_A_HOST );
    prvQuestion( "freertos.locals", dnsTYPE_A_HOST );
    prvQuestion( "freertos2.local", dnsTYPE_A_HOST );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iQueryHookCount );
    TEST_ASSERT_EQUAL( 0, iMatchedHookCount );
    TEST_ASSERT_EQUAL( 0, iDuplicateCount );
    prvAssertNoReply();
}

/**
 * @brief The type must match, unless the question asks for any type.
 */
void test_vDNSRecords_HandleQuery_type_mismatch_and_any( void )
{
    prvAddRecord( dnsTYPE_A_HOST, "freertos.local" );
    prvSetQuestionCount( 1 );
    prvQuestion( "freertos.local", dnsTYPE_TXT );

    prvHandle( ipMDNS_PORT );
    prvAssertNoReply();

    pucWrite = &( pucPayload[ sizeof( DNSMessage_t ) ] );
    prvQuestion( "freertos.local", dnsTYPE_ANY_HOST );

    prvHandle( ipMDNS_PORT );
    TEST_ASSERT_EQUAL( 1, iSendCount );
}

/**
 * @brief A name that ends in a compression pointer is followed.
 */
void test_vDNSRecords_HandleQuery_compression_pointer( void )
{
    size_t uxNameOffset;

    prvAddRecord( dnsTYPE_A_HOST, "freertos.local" );
    prvSetQuestionCount( 2 );
    uxNameOffset = prvOffset();
    prvQuestion( "prefix.freertos.local", dnsTYPE_A_HOST );
    /* Point to "freertos.local", after the length byte and characters of "prefix". */
    prvQuestionWithPtr( NULL, uxNameOffset + 1U + strlen( "prefix" ), dnsTYPE_A_HOST );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iSendCount );
    prvCheckHeader( dnsMDNS_FLAGS_IS_RESPONSE, 0U, 1U, 0U );
}

/**
 * @brief Labels followed by a compression pointer are matched as one name.
 */
void test_vDNSRecords_HandleQuery_labels_then_pointer( void )
{
    size_t uxOffset;

    prvAddRecord( dnsTYPE_A_HOST, "host.freertos.local" );
    prvSetQuestionCount( 2 );
    uxOffset = prvOffset();
    prvQuestion( "freertos.local", dnsTYPE_TXT );
    prvQuestionWithPtr( "host", uxOffset, dnsTYPE_A_HOST );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iSendCount );
}

/**
 * @brief A pointer that points to itself must not cause an endless loop.
 */
void test_vDNSRecords_HandleQuery_pointer_loop( void )
{
    prvAddRecord( dnsTYPE_A_HOST, "freertos" );
    prvSetQuestionCount( 1 );
    prvQuestionWithPtr( NULL, prvOffset(), dnsTYPE_A_HOST );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 0, iMatchedHookCount );
    prvAssertNoReply();
}

/**
 * @brief A pointer to a pointer is followed.
 */
void test_vDNSRecords_HandleQuery_nested_pointer( void )
{
    size_t uxNameOffset;
    size_t uxPointerOffset;

    prvAddRecord( dnsTYPE_A_HOST, "freertos" );
    prvSetQuestionCount( 3 );
    uxNameOffset = prvOffset();
    prvQuestion( "freertos", dnsTYPE_TXT );
    uxPointerOffset = prvOffset();
    prvQuestionWithPtr( NULL, uxNameOffset, dnsTYPE_TXT );
    prvQuestionWithPtr( NULL, uxPointerOffset, dnsTYPE_A_HOST );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iSendCount );
}

/**
 * @brief A pointer to data that is not a valid name must not cause a read
 *        past the end of the message.
 */
void test_vDNSRecords_HandleQuery_pointer_out_of_bounds( void )
{
    size_t uxOffset;

    prvAddRecord( dnsTYPE_A_HOST, "freertos" );
    prvSetQuestionCount( 2 );
    prvPushName( "0" );
    /* Points to the character '0', which reads as a label of 48 bytes. */
    uxOffset = prvOffset() - 2U;
    prvPushTypeClass( dnsTYPE_A_HOST );
    prvQuestionWithPtr( NULL, uxOffset, dnsTYPE_A_HOST );

    prvHandle( ipMDNS_PORT );

    prvAssertNoReply();
}

/**
 * @brief A label longer than 63 bytes in a question never matches.
 */
void test_vDNSRecords_HandleQuery_question_label_too_long( void )
{
    static const char cLongLabel[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";

    prvAddRecord( dnsTYPE_A_HOST, cLongLabel );
    prvSetQuestionCount( 1 );
    prvQuestion( cLongLabel, dnsTYPE_A_HOST );

    prvHandle( ipMDNS_PORT );

    prvAssertNoReply();
}

/**
 * @brief A question that can not be skipped stops the processing.
 */
void test_vDNSRecords_HandleQuery_malformed_question( void )
{
    prvAddRecord( dnsTYPE_A_HOST, "freertos" );
    prvSetQuestionCount( 1 );
    /* A label without terminator. */
    prvPushRawLabel( "freertos", 8U );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 0, iMatchedHookCount );
    prvAssertNoReply();
}

/**
 * @brief A malformed question stops the processing, even with more questions
 *        announced in the header.
 */
void test_vDNSRecords_HandleQuery_malformed_first_question( void )
{
    prvAddRecord( dnsTYPE_A_HOST, "freertos" );
    prvSetQuestionCount( 2 );
    /* A label without terminator. */
    prvPushRawLabel( "freertos", 8U );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 0, iMatchedHookCount );
    prvAssertNoReply();
}

/**
 * @brief Only questions in class IN, or any class, are answered.
 */
void test_vDNSRecords_HandleQuery_class_not_in( void )
{
    prvAddRecord( dnsTYPE_A_HOST, "freertos.local" );
    prvSetQuestionCount( 1 );
    prvPushName( "freertos.local" );
    prvPushTypeAndClass( dnsTYPE_A_HOST, 0x0003U ); /* Class CH. */

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 0, iMatchedHookCount );
    prvAssertNoReply();
}

/**
 * @brief A question for any class is answered.
 */
void test_vDNSRecords_HandleQuery_class_any( void )
{
    prvAddRecord( dnsTYPE_A_HOST, "freertos.local" );
    prvSetQuestionCount( 1 );
    prvPushName( "freertos.local" );
    prvPushTypeAndClass( dnsTYPE_A_HOST, 0x00FFU );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iSendCount );
}

/**
 * @brief The mDNS unicast-response bit in QCLASS does not prevent a match.
 */
void test_vDNSRecords_HandleQuery_class_unicast_response_bit( void )
{
    prvAddRecord( dnsTYPE_A_HOST, "freertos.local" );
    prvSetQuestionCount( 1 );
    prvPushName( "freertos.local" );
    prvPushTypeAndClass( dnsTYPE_A_HOST, 0x8000U | dnsCLASS_IN );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iSendCount );
}

/**
 * @brief A question without room for its type and class is rejected, even
 *        if an earlier question matched.
 */
void test_vDNSRecords_HandleQuery_truncated_type_class( void )
{
    prvAddRecord( dnsTYPE_A_HOST, "freertos" );
    prvSetQuestionCount( 2 );
    prvQuestion( "freertos", dnsTYPE_A_HOST );
    prvPushName( "freertos" );
    /* This is not enough space */
    pucWrite += 2;

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 0, iMatchedHookCount );
    prvAssertNoReply();
}

/**
 * @brief An SRV record is answered with priority, weight, port and target.
 */
void test_vDNSRecords_HandleQuery_srv_record( void )
{
    const uint8_t * pucRecord;
    const uint8_t * pucData;
    uint8_t ucTarget[ 32 ];
    size_t uxTargetLength = prvEncodeName( ucTarget, "host.local" );
    DNSRecord_t * pxRecord;

    pxRecord = prvAddRecord( dnsTYPE_SRV, "inst._svc._udp.local" );
    pxRecord->xData.xSrvRecord.pcTarget = "host.local";
    pxRecord->xData.xSrvRecord.usPort = 1234U;
    prvSetQuestionCount( 1 );
    prvQuestion( "inst._svc._udp.local", dnsTYPE_SRV );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iSendCount );
    pucRecord = &( prvResponse()[ sizeof( DNSMessage_t ) ] );
    pucData = prvCheckRecord( &pucRecord, "inst._svc._udp.local", dnsTYPE_SRV, ( uint16_t ) ( 6U + uxTargetLength ) );
    TEST_ASSERT_EQUAL_UINT16( 0U, prvRead16( pucData ) );
    TEST_ASSERT_EQUAL_UINT16( 0U, prvRead16( &( pucData[ 2 ] ) ) );
    TEST_ASSERT_EQUAL_UINT16( 1234U, prvRead16( &( pucData[ 4 ] ) ) );
    TEST_ASSERT_EQUAL_MEMORY( ucTarget, &( pucData[ 6 ] ), uxTargetLength );
    prvCheckSentLength( pucRecord );
}

/**
 * @brief A TXT record contains each string preceded by its length.
 */
void test_vDNSRecords_HandleQuery_txt_record( void )
{
    static const char *const pcStrings[] = { "name=FreeRTOS", "", "example=DNS-SD" };
    const uint8_t * pucRecord;
    const uint8_t * pucData;
    DNSRecord_t * pxRecord;

    pxRecord = prvAddRecord( dnsTYPE_TXT, "inst._svc._udp.local" );
    pxRecord->xData.xTxtRecord.ppcStrings = pcStrings;
    pxRecord->xData.xTxtRecord.uxStringCount = 3U;
    prvSetQuestionCount( 1 );
    prvQuestion( "inst._svc._udp.local", dnsTYPE_TXT );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iSendCount );
    pucRecord = &( prvResponse()[ sizeof( DNSMessage_t ) ] );
    pucData = prvCheckRecord( &pucRecord, "inst._svc._udp.local", dnsTYPE_TXT, 13U + 1U + 1U + 14U + 1U );
    TEST_ASSERT_EQUAL_UINT8( 13U, pucData[ 0 ] );
    TEST_ASSERT_EQUAL_MEMORY( "name=FreeRTOS", &( pucData[ 1 ] ), 13U );
    TEST_ASSERT_EQUAL_UINT8( 0U, pucData[ 14 ] );
    TEST_ASSERT_EQUAL_UINT8( 14U, pucData[ 15 ] );
    TEST_ASSERT_EQUAL_MEMORY( "example=DNS-SD", &( pucData[ 16 ] ), 14U );
    prvCheckSentLength( pucRecord );
}

/**
 * @brief A PTR record is answered with the encoded name it points to.
 */
void test_vDNSRecords_HandleQuery_ptr_record( void )
{
    const uint8_t * pucRecord;
    const uint8_t * pucData;
    uint8_t ucPointed[ 64 ];
    size_t uxPointedLength = prvEncodeName( ucPointed, "inst._svc._udp.local" );
    DNSRecord_t * pxRecord;

    pxRecord = prvAddRecord( dnsTYPE_PTR, "_svc._udp.local" );
    pxRecord->xData.pcPtrRecord = "inst._svc._udp.local";
    prvSetQuestionCount( 1 );
    prvQuestion( "_svc._udp.local", dnsTYPE_PTR );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iSendCount );
    pucRecord = &( prvResponse()[ sizeof( DNSMessage_t ) ] );
    pucData = prvCheckRecord( &pucRecord, "_svc._udp.local", dnsTYPE_PTR, ( uint16_t ) uxPointedLength );
    TEST_ASSERT_EQUAL_MEMORY( ucPointed, pucData, uxPointedLength );
}

/**
 * @brief Multiple questions can produce multiple answers.
 */
void test_vDNSRecords_HandleQuery_multiple_answers( void )
{
    const uint8_t * pucRecord;
    DNSRecord_t * pxUnasked;

    prvAddRecord( dnsTYPE_A_HOST, "one.local" );
    prvAddRecord( dnsTYPE_A_HOST, "two.local" );
    pxUnasked = prvAddRecord( dnsTYPE_A_HOST, "three.local" );
    prvSetQuestionCount( 2 );
    prvQuestion( "two.local", dnsTYPE_A_HOST );
    prvQuestion( "one.local", dnsTYPE_A_HOST );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iSendCount );
    prvCheckHeader( dnsMDNS_FLAGS_IS_RESPONSE, 0U, 2U, 0U );
    /* Answers are written in the order of the records. */
    pucRecord = &( prvResponse()[ sizeof( DNSMessage_t ) ] );
    ( void ) prvCheckRecord( &pucRecord, "one.local", dnsTYPE_A_HOST, ipSIZE_OF_IPv4_ADDRESS );
    ( void ) prvCheckRecord( &pucRecord, "two.local", dnsTYPE_A_HOST, ipSIZE_OF_IPv4_ADDRESS );
    prvCheckSentLength( pucRecord );
    TEST_ASSERT_EQUAL( dnsRECORD_SERVE_NO, pxUnasked->uxServeRecord );
}

/**
 * @brief The serve state of a previous query is not reused.
 */
void test_vDNSRecords_HandleQuery_serve_state_reset( void )
{
    DNSRecord_t * pxStale;

    prvAddRecord( dnsTYPE_A_HOST, "one.local" );
    pxStale = prvAddRecord( dnsTYPE_A_HOST, "two.local" );
    pxStale->uxServeRecord = dnsRECORD_SERVE_ANSWER;
    prvSetQuestionCount( 1 );
    prvQuestion( "one.local", dnsTYPE_A_HOST );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iSendCount );
    prvCheckHeader( dnsMDNS_FLAGS_IS_RESPONSE, 0U, 1U, 0U );
    TEST_ASSERT_EQUAL( dnsRECORD_SERVE_NO, pxStale->uxServeRecord );
}

/**
 * @brief Records marked by xApplicationDNSRecordsMatchedHook() are written as
 *        additional records, after the answers.
 */
void test_vDNSRecords_HandleQuery_additional_records( void )
{
    const uint8_t * pucRecord;
    DNSRecord_t * pxRecord;

    /* We ask a question that matches the first record, */
    /* but the second and third records are returned */
    /* as additionals. */

    pxRecord = prvAddRecord( dnsTYPE_PTR, "_svc._udp.local" );
    pxRecord->xData.pcPtrRecord = "inst._svc._udp.local";
    pxRecord = prvAddRecord( dnsTYPE_SRV, "inst._svc._udp.local" );
    pxRecord->xData.xSrvRecord.pcTarget = "host.local";
    pxRecord->xData.xSrvRecord.usPort = 80U;
    prvAddRecord( dnsTYPE_A_HOST, "host.local" );
    ulAdditionalMask = ( 1UL << 1 ) | ( 1UL << 2 );
    prvSetQuestionCount( 1 );
    prvQuestion( "_svc._udp.local", dnsTYPE_PTR );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iSendCount );
    prvCheckHeader( dnsMDNS_FLAGS_IS_RESPONSE, 0U, 1U, 2U );
    pucRecord = &( prvResponse()[ sizeof( DNSMessage_t ) ] );
    ( void ) prvCheckRecord( &pucRecord, "_svc._udp.local", dnsTYPE_PTR, ( uint16_t ) ( strlen( "inst._svc._udp.local" ) + 2U ) );
    ( void ) prvCheckRecord( &pucRecord, "inst._svc._udp.local", dnsTYPE_SRV, ( uint16_t ) ( 6U + strlen( "host.local" ) + 2U ) );
    ( void ) prvCheckRecord( &pucRecord, "host.local", dnsTYPE_A_HOST, ipSIZE_OF_IPv4_ADDRESS );
    prvCheckSentLength( pucRecord );
}

/**
 * @brief Marking an answer as additional leaves it an answer.
 */
void test_vDNSRecords_HandleQuery_answer_marked_additional( void )
{
    prvAddRecord( dnsTYPE_A_HOST, "freertos.local" );
    ulAdditionalMask = 1UL << 0;
    prvSetQuestionCount( 1 );
    prvQuestion( "freertos.local", dnsTYPE_A_HOST );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iSendCount );
    prvCheckHeader( dnsMDNS_FLAGS_IS_RESPONSE, 0U, 1U, 0U );
}

/**
 * @brief A record marked as additional that the end-point can not serve, here
 *        an AAAA record on an IPv4 end-point, is left out.
 */
void test_vDNSRecords_HandleQuery_unservable_additional( void )
{
    const uint8_t * pucRecord;

    prvAddRecord( dnsTYPE_A_HOST, "freertos.local" );
    prvAddRecord( dnsTYPE_AAAA_HOST, "freertos.local" );
    ulAdditionalMask = 1UL << 1;
    prvSetQuestionCount( 1 );
    prvQuestion( "freertos.local", dnsTYPE_A_HOST );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iSendCount );
    prvCheckHeader( dnsMDNS_FLAGS_IS_RESPONSE, 0U, 1U, 0U );
    pucRecord = &( prvResponse()[ sizeof( DNSMessage_t ) ] );
    ( void ) prvCheckRecord( &pucRecord, "freertos.local", dnsTYPE_A_HOST, ipSIZE_OF_IPv4_ADDRESS );
    prvCheckSentLength( pucRecord );
    /* Nothing was allocated for the AAAA record. */
    TEST_ASSERT_EQUAL( pxSentBuffer->xDataLength, uxDuplicateLength );
}

/**
 * @brief An additional record that can not be written is skipped.
 */
void test_vDNSRecords_HandleQuery_invalid_additional_skipped( void )
{
    static char cTooLong[ 300 ];
    static const char * pcStrings[ 1 ];
    DNSRecord_t * pxRecord;

    ( void ) memset( cTooLong, 'x', sizeof( cTooLong ) - 1U );
    cTooLong[ sizeof( cTooLong ) - 1U ] = '\0';
    pcStrings[ 0 ] = cTooLong;

    prvAddRecord( dnsTYPE_A_HOST, "freertos.local" );
    pxRecord = prvAddRecord( dnsTYPE_TXT, "freertos.local" );
    pxRecord->xData.xTxtRecord.ppcStrings = pcStrings;
    pxRecord->xData.xTxtRecord.uxStringCount = 1U;
    ulAdditionalMask = 1UL << 1;
    prvSetQuestionCount( 1 );
    prvQuestion( "freertos.local", dnsTYPE_A_HOST );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iSendCount );
    prvCheckHeader( dnsMDNS_FLAGS_IS_RESPONSE, 0U, 1U, 0U );
}

/**
 * @brief No reply is sent when none of the answers can be written.
 */
void test_vDNSRecords_HandleQuery_invalid_answers( void )
{
    static char cTooLong[ 300 ];
    static const char * pcStrings[ 1 ];
    static char cLongLabel[ 70 ];
    DNSRecord_t * pxRecord;

    ( void ) memset( cTooLong, 'x', sizeof( cTooLong ) - 1U );
    cTooLong[ sizeof( cTooLong ) - 1U ] = '\0';
    pcStrings[ 0 ] = cTooLong;
    ( void ) memset( cLongLabel, 'y', sizeof( cLongLabel ) - 1U );
    cLongLabel[ sizeof( cLongLabel ) - 1U ] = '\0';

    pxRecord = prvAddRecord( dnsTYPE_TXT, "freertos.local" );
    pxRecord->xData.xTxtRecord.ppcStrings = pcStrings;
    pxRecord->xData.xTxtRecord.uxStringCount = 1U;
    pxRecord = prvAddRecord( dnsTYPE_PTR, "freertos.local" );
    pxRecord->xData.pcPtrRecord = "empty..label";
    pxRecord = prvAddRecord( dnsTYPE_SRV, "freertos.local" );
    pxRecord->xData.xSrvRecord.pcTarget = cLongLabel;
    pxRecord = prvAddRecord( dnsTYPE_PTR, "freertos.local" );
    pxRecord->xData.pcPtrRecord = "trailing.dot.";
    prvSetQuestionCount( 1 );
    prvQuestion( "freertos.local", dnsTYPE_ANY_HOST );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iMatchedHookCount );
    TEST_ASSERT_EQUAL( 1, iDuplicateCount );
    prvAssertNoReply();
}

/**
 * @brief Records of an unsupported type are never served.
 */
void test_vDNSRecords_HandleQuery_unsupported_type( void )
{
    prvAddRecord( 0x000DU, "freertos.local" );
    prvSetQuestionCount( 1 );
    prvQuestion( "freertos.local", 0x000DU );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 0, iMatchedHookCount );
    prvAssertNoReply();
}

/**
 * @brief An IPv4 end-point without an address does not answer A questions.
 */
void test_vDNSRecords_HandleQuery_no_ipv4_address( void )
{
    xEndPoint.ipv4_settings.ulIPAddress = 0U;
    prvAddRecord( dnsTYPE_A_HOST, "freertos.local" );
    prvSetQuestionCount( 1 );
    prvQuestion( "freertos.local", dnsTYPE_A_HOST );

    prvHandle( ipMDNS_PORT );

    prvAssertNoReply();
}

/**
 * @brief An A question received on an IPv6 end-point is not answered.
 */
void test_vDNSRecords_HandleQuery_a_record_on_ipv6_endpoint( void )
{
    xEndPoint.bits.bIPv6 = pdTRUE_UNSIGNED;
    prvAddRecord( dnsTYPE_A_HOST, "freertos.local" );
    prvSetQuestionCount( 1 );
    prvQuestion( "freertos.local", dnsTYPE_A_HOST );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 0, iSendCount );
}

/**
 * @brief An AAAA question on an IPv6 end-point is answered with its address.
 */
void test_vDNSRecords_HandleQuery_aaaa_record( void )
{
    const uint8_t * pucRecord;
    const uint8_t * pucData;

    xEndPoint.bits.bIPv6 = pdTRUE_UNSIGNED;
    prvAddRecord( dnsTYPE_AAAA_HOST, "freertos.local" );
    prvSetQuestionCount( 1 );
    prvQuestion( "freertos.local", dnsTYPE_AAAA_HOST );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iSendCount );
    pucRecord = &( prvResponse()[ sizeof( DNSMessage_t ) ] );
    pucData = prvCheckRecord( &pucRecord, "freertos.local", dnsTYPE_AAAA_HOST, ipSIZE_OF_IPv6_ADDRESS );
    TEST_ASSERT_EQUAL_MEMORY( ucIPv6Address, pucData, ipSIZE_OF_IPv6_ADDRESS );
}

/**
 * @brief An IPv4 end-point does not answer AAAA questions.
 */
void test_vDNSRecords_HandleQuery_aaaa_record_on_ipv4_endpoint( void )
{
    prvAddRecord( dnsTYPE_AAAA_HOST, "freertos.local" );
    prvSetQuestionCount( 1 );
    prvQuestion( "freertos.local", dnsTYPE_AAAA_HOST );

    prvHandle( ipMDNS_PORT );

    prvAssertNoReply();
}

/**
 * @brief With fixed size buffers the answer is written in the received buffer.
 */
void test_vDNSRecords_HandleQuery_fixed_size_buffers( void )
{
    xBufferAllocFixedSize = pdTRUE;
    prvAddRecord( dnsTYPE_A_HOST, "freertos.local" );
    prvSetQuestionCount( 1 );
    prvQuestion( "freertos.local", dnsTYPE_A_HOST );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iSendCount );
    TEST_ASSERT_EQUAL_PTR( &xNetworkBuffer, pxSentBuffer );
    TEST_ASSERT_EQUAL( 0, iDuplicateCount );
    TEST_ASSERT_EQUAL( 0, iReleaseCount );
    prvCheckHeader( dnsMDNS_FLAGS_IS_RESPONSE, 0U, 1U, 0U );
}

/**
 * @brief With fixed size buffers, an answer that does not fit is not sent.
 */
void test_vDNSRecords_HandleQuery_fixed_size_buffers_too_small( void )
{
    static char cString[ 251 ];
    static const char * pcStrings[ 7 ];
    UBaseType_t uxIndex;
    DNSRecord_t * pxRecord;

    ( void ) memset( cString, 'x', sizeof( cString ) - 1U );
    cString[ sizeof( cString ) - 1U ] = '\0';

    for(uxIndex = 0U; uxIndex < 7U; uxIndex++)
    {
        pcStrings[ uxIndex ] = cString;
    }

    xBufferAllocFixedSize = pdTRUE;
    pxRecord = prvAddRecord( dnsTYPE_TXT, "freertos.local" );
    pxRecord->xData.xTxtRecord.ppcStrings = pcStrings;
    pxRecord->xData.xTxtRecord.uxStringCount = 7U;
    prvSetQuestionCount( 1 );
    prvQuestion( "freertos.local", dnsTYPE_TXT );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iMatchedHookCount );
    prvAssertNoReply();
}

/**
 * @brief No reply is sent when a network buffer can not be allocated.
 */
void test_vDNSRecords_HandleQuery_duplicate_fails( void )
{
    xDuplicateFails = pdTRUE;
    prvAddRecord( dnsTYPE_A_HOST, "freertos.local" );
    prvSetQuestionCount( 1 );
    prvQuestion( "freertos.local", dnsTYPE_A_HOST );

    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 1, iDuplicateCount );
    TEST_ASSERT_EQUAL( 0, iSendCount );
    TEST_ASSERT_EQUAL( 0, iReleaseCount );
}

/**
 * @brief Only LLMNR and mDNS queries are answered.
 */
void test_vDNSRecords_HandleQuery_wrong_port( void )
{
    prvAddRecord( dnsTYPE_A_HOST, "freertos.local" );
    prvSetQuestionCount( 1 );
    prvQuestion( "freertos.local", dnsTYPE_A_HOST );

    prvHandle( ipDNS_PORT );

    TEST_ASSERT_EQUAL( 0, iQueryHookCount );
    prvAssertNoReply();
}

/**
 * @brief A message shorter than the DNS header is ignored.
 */
void test_vDNSRecords_HandleQuery_short_message( void )
{
    prvAddRecord( dnsTYPE_A_HOST, "freertos.local" );

    vDNSRecords_HandleQuery( pucPayload, sizeof( DNSMessage_t ) - 1U, ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 0, iQueryHookCount );
    prvAssertNoReply();
}

/**
 * @brief Nothing is done without a network buffer or end-point.
 */
void test_vDNSRecords_HandleQuery_no_buffer_or_endpoint( void )
{
    prvAddRecord( dnsTYPE_A_HOST, "freertos.local" );
    prvSetQuestionCount( 1 );
    prvQuestion( "freertos.local", dnsTYPE_A_HOST );

    pxBufferForPayload = NULL;
    prvHandle( ipMDNS_PORT );

    pxBufferForPayload = &xNetworkBuffer;
    xNetworkBuffer.pxEndPoint = NULL;
    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 0, iQueryHookCount );
    prvAssertNoReply();
}

/**
 * @brief Nothing is done when the application has no records.
 */
void test_vDNSRecords_HandleQuery_no_records( void )
{
    prvSetQuestionCount( 1 );
    prvQuestion( "freertos.local", dnsTYPE_A_HOST );

    prvHandle( ipMDNS_PORT );

    prvAddRecord( dnsTYPE_A_HOST, "freertos.local" );
    xHookReturnsNull = pdTRUE;
    prvHandle( ipMDNS_PORT );

    TEST_ASSERT_EQUAL( 2, iQueryHookCount );
    TEST_ASSERT_EQUAL( 0, iMatchedHookCount );
    prvAssertNoReply();
}

/**
 * @brief DNS_ParseDNSReply() hands an mDNS query to vDNSRecords_HandleQuery().
 */
void test_DNS_ParseDNSReply_query_answered_from_records( void )
{
    struct freertos_addrinfo * pxAddressInfo = NULL;
    uint32_t ulResult;

    prvAddRecord( dnsTYPE_A_HOST, "freertos.local" );
    prvSetQuestionCount( 1 );
    prvQuestion( "freertos.local", dnsTYPE_A_HOST );

    ulResult = DNS_ParseDNSReply( pucPayload, prvOffset(), &pxAddressInfo, pdFALSE, ipMDNS_PORT, NULL );

    TEST_ASSERT_EQUAL( 0U, ulResult );
    TEST_ASSERT_EQUAL( 1, iQueryHookCount );
    TEST_ASSERT_EQUAL( 1, iSendCount );
    prvCheckHeader( dnsMDNS_FLAGS_IS_RESPONSE, 0U, 1U, 0U );
}
