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

#include "mock_FreeRTOS_Sockets.h"
#include "mock_FreeRTOS_Routing.h"
#include "mock_FreeRTOS_IP_Private.h"
#include "mock_task.h"
#include "mock_list.h"
#include "mock_queue.h"
#include "mock_FreeRTOS_DNS_Callback.h"
#include "mock_FreeRTOS_DNS_Cache.h"
#include "mock_FreeRTOS_DNS_Networking.h"
#include "mock_NetworkBufferManagement.h"
#include "mock_FreeRTOS_DNS.h"

#include "catch_assert.h"
#include "FreeRTOSIPConfig.h"
#include "FreeRTOS_DNS_Parser.h"

#define LLMNR_ADDRESS     "freertos"
#define GOOD_ADDRESS      "www.freertos.org"
#define BAD_ADDRESS       "this is a bad address"
#define DOTTED_ADDRESS    "192.268.0.1"

#define prvROUND_UP_TO( SIZE, ALIGNMENT )    ( ( ( SIZE ) + ( ALIGNMENT ) -1 ) / ( ALIGNMENT ) *( ALIGNMENT ) )

#define prvALIGNED_UDP_PAYLOAD_OFFSET_IPv4    prvROUND_UP_TO( ipUDP_PAYLOAD_OFFSET_IPv4, sizeof( void * ) )

typedef void (* FOnDNSEvent ) ( const char * /* pcName */,
                                void * /* pvSearchID */,
                                struct freertos_addrinfo * /* pxAddressInfo */ );

/* ===========================   GLOBAL VARIABLES =========================== */
static int callback_called = 0;
static void * pvCallbackSearchID = NULL;
static struct freertos_addrinfo * pxCallbackAddress = NULL;
static BaseType_t hook_return = pdFALSE;
static BaseType_t hook_called = pdFALSE;



/* ===========================  STATIC FUNCTIONS  =========================== */
static void dns_callback( const char * pcName,
                          void * pvSearchID,
                          struct freertos_addrinfo * pxAddressInfo )
{
    callback_called = 1;
    pvCallbackSearchID = pvSearchID;
    pxCallbackAddress = pxAddressInfo;
}

/* Hands out a different search ID on each call, as xDNSDoCallback() does when
 * it matches a different pending request. */
static FOnDNSEvent xStubDNSDoCallback( ParseSet_t * pxSet,
                                       void ** ppvSearchID,
                                       int cmock_num_calls )
{
    *ppvSearchID = ( cmock_num_calls == 0 ) ? ( void * ) 0x1111 : ( void * ) 0x2222;
    return dns_callback;
}

/* ===========================  EXTERN VARIABLES  =========================== */

extern BaseType_t xBufferAllocFixedSize;

extern struct freertos_addrinfo pucAddrBuffer[ 2 ];
extern struct freertos_sockaddr pucSockAddrBuffer[ 1 ];

/* ============================  TEST FIXTURES  ============================= */

/**
 * @brief calls at the beginning of each test case
 */
void setUp( void )
{
    xBufferAllocFixedSize = pdFALSE;
    callback_called = 0;
    pvCallbackSearchID = NULL;
}

/**
 * @brief calls at the end of each test case
 */
void tearDown( void )
{
    hook_return = pdFALSE;
    hook_called = pdFALSE;
}

/* =============================  TEST MACROS  =============================== */
#define ASSERT_DNS_QUERY_HOOK_CALLED()            \
    do {                                          \
        TEST_ASSERT_EQUAL( pdTRUE, hook_called ); \
    } while( 0 )

#define ASSERT_DNS_QUERY_HOOK_NOT_CALLED()         \
    do {                                           \
        TEST_ASSERT_EQUAL( pdFALSE, hook_called ); \
    } while( 0 )

/* =============================  TEST CASES  =============================== */

/**
 * @brief ensures when there is no empty spots in the  pucByte buffer zero is
 *        returned
 */
void test_DNS_ReadNameField_success_empty_uxRemainingBytes( void )
{
    uint8_t pucByte[ 300 ];
    size_t ret;
    ParseSet_t xSet = { 0 };

    memset( pucByte, 0x00, 300 );
    ret = DNS_ReadNameField( &xSet, sizeof( xSet.pcName ) );
    TEST_ASSERT_EQUAL( 0, ret );
}

/**
 * @brief ensures that if the dns name is dnsNAME_IS_OFFSET  and the source
 *        length is less than 2 bytes zero is returned
 */
void test_DNS_ReadNameField_fail_offset_dns_name( void )
{
    uint8_t pucByte[ 300 ] = { 0 };
    size_t ret;
    ParseSet_t xSet = { 0 };

    memset( pucByte, 0x00, 300 );
    pucByte[ 0 ] = dnsNAME_IS_OFFSET;

    ret = DNS_ReadNameField( &xSet, sizeof( xSet.pcName ) );

    TEST_ASSERT_EQUAL( 0, ret );
}

/**
 * @brief ensures that if the dns name is dnsNAME_IS_OFFSET  and the source
 *        length is greater than 2 bytes 2 is returned (sizeof (uint16_t)
 */
void test_DNS_ReadNameField_success_fully_coded_gt_uint16( void )
{
    uint8_t pucByte[ 300 ] = { 0 };
    size_t ret;
    ParseSet_t xSet = { 0 };

    memset( pucByte, 0x00, 300 );
    pucByte[ 0 ] = dnsNAME_IS_OFFSET;
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = 8;

    ret = DNS_ReadNameField( &xSet, 234 );

    TEST_ASSERT_EQUAL( sizeof( uint16_t ), ret );
}

/**
 * @brief ensures that if the dns name is dnsNAME_IS_OFFSET  and the source
 *        length is equal to 2 bytes 0 is returned
 */
void test_DNS_ReadNameField_success_half_coded_gt_uint16( void )
{
    uint8_t pucByte[ 300 ] = { 0 };
    size_t ret;
    ParseSet_t xSet = { 0 };

    memset( pucByte, 0x00, 300 );
    pucByte[ 0 ] = dnsNAME_IS_OFFSET;
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = 2;

    ret = DNS_ReadNameField( &xSet, 234 );

    TEST_ASSERT_EQUAL( 0, ret );
}

/**
 * @brief ensures when the next name field size is zero, zero is returned
 */
void test_DNS_ReadNameField_zero_size_walk_over_nothing_to_do( void )
{
    uint8_t pucByte[ 300 ] = { 0 };
    size_t ret;
    ParseSet_t xSet = { 0 };

    memset( pucByte, 0x00, 300 );
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = 300;

    pucByte[ 0 ] = 0;

    ret = DNS_ReadNameField( &xSet, 234 );

    TEST_ASSERT_EQUAL( 0, ret );
}

/**
 * @brief ensures when the name is 8 bytes 10 is returned . + '\0', and the name
 *        field is copied to pcName
 */
void test_DNS_ReadNameField_walk_over_copy_name( void )
{
    uint8_t pucByte[ 300 ] = { 0 };
    char pcName[ 300 ] = { 0 };
    size_t ret;
    ParseSet_t xSet = { 0 };

    memset( pucByte, 0x00, 300 );
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = 300;
    pucByte[ 0 ] = 8;
    strcpy( pucByte + 1, "FreeRTOS" );

    ret = DNS_ReadNameField( &xSet, 254 );

    TEST_ASSERT_EQUAL( 10, ret );
    TEST_ASSERT_EQUAL_STRING( "FreeRTOS", xSet.pcName );
}

/**
 * @brief ensures when the name is 8 bytes and the size passed is smaller
 *        zero is returned and field id copied to pcName
 */
void test_DNS_ReadNameField_walk_over_exact_source_length( void )
{
    uint8_t pucByte[ 300 ] = { 0 };
    char pcName[ 300 ] = { 0 };
    size_t ret;
    ParseSet_t xSet = { 0 };
    size_t uxDestLen;

    memset( pucByte, 0x00, 300 );
    memset( xSet.pcName, 0x00, sizeof( xSet.pcName ) );
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = 9;
    pucByte[ 0 ] = 8;
    strcpy( pucByte + 1, "FreeRTOS" );

    ret = DNS_ReadNameField( &xSet, 254 );

    TEST_ASSERT_EQUAL( 0, ret );
    TEST_ASSERT_EQUAL_STRING( "FreeRTOS", xSet.pcName );
    TEST_ASSERT_EQUAL( 0, xSet.pcName[ 8 ] );
    TEST_ASSERT_EQUAL( 0, xSet.pcName[ 9 ] );
    TEST_ASSERT_EQUAL( 0, xSet.pcName[ 10 ] );
}

/**
 * @brief ensures when we have 2 names fields
 *        their total + 2(dot, and \0) are returned
 *        and the result string in pcName
 */
void test_DNS_ReadNameField_walk_over_copy_2_names( void )
{
    uint8_t pucByte[ 300 ] = { 0 };
    char pcName[ 300 ] = { 0 };
    ParseSet_t xSet = { 0 };
    size_t ret;

    memset( pucByte, 0x00, 300 );
    memset( xSet.pcName, 0x00, sizeof( xSet.pcName ) );
    pucByte[ 0 ] = 8;
    strcpy( pucByte + 1, "FreeRTOS" );
    pucByte[ 9 ] = 7;
    strcpy( pucByte + 10, "PlusTCP" );
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = 300;

    ret = DNS_ReadNameField( &xSet, 254 );

    TEST_ASSERT_EQUAL( 18, ret );
    TEST_ASSERT_EQUAL_STRING( "FreeRTOS.PlusTCP", xSet.pcName );
}

/**
 * @brief ensures that when the destination buffer (pcName) is shorter than the
 *        total string name field, zero is returned and the string is truncated i
 *        pcName
 */
void test_DNS_ReadNameField_short_destination( void )
{
    uint8_t pucByte[ 300 ] = { 0 };
    char pcName[ 300 ] = { 0 };
    ParseSet_t xSet = { 0 };

    memset( pucByte, 0x00, 300 );
    memset( xSet.pcName, 0x00, sizeof( xSet.pcName ) );
    pucByte[ 0 ] = 8;
    strcpy( pucByte + 1, "FreeRTOS" );
    pucByte[ 9 ] = 7;
    strcpy( pucByte + 10, "PlusTCP" );
    size_t ret;
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = 300;

    ret = DNS_ReadNameField( &xSet, 12 );
    TEST_ASSERT_EQUAL( 0, ret );
    TEST_ASSERT_EQUAL_STRING( "FreeRTOS.", xSet.pcName );
}

/**
 * @brief ensures that when the source buffer (pucByte) is shorter than the size
 *        of the name field, zero is returned, and the resulting string (pcName)
 *        is truncated
 */
void test_DNS_ReadNameField_short_source( void )
{
    uint8_t pucByte[ 300 ] = { 0 };
    char pcName[ 300 ] = { 0 };
    ParseSet_t xSet = { 0 };

    memset( pucByte, 0x00, 300 );
    memset( xSet.pcName, 0x00, sizeof( xSet.pcName ) );
    pucByte[ 0 ] = 8;
    strcpy( pucByte + 1, "FreeRTOS" );
    pucByte[ 9 ] = 7;
    strcpy( pucByte + 10, "PlusTCP" );
    size_t ret;
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = 10;

    ret = DNS_ReadNameField( &xSet, 254 );
    TEST_ASSERT_EQUAL( 0, ret );
    TEST_ASSERT_EQUAL_STRING( "FreeRTOS.", xSet.pcName );
}

/**
 * @brief ensures when the second name does not fit the destination zero is
 *        returned and only the first string is returned
 */
void test_DNS_ReadNameField_fail_name_len_gt_destlen( void )
{
    uint8_t pucByte[ 15 ] = { 0 };
    char pcName[ 10 ] = { 0 };
    ParseSet_t xSet = { 0 };
    size_t uxDestLen;

    memset( pucByte, 0x00, 15 );
    pucByte[ 0 ] = 8;
    strcpy( pucByte + 1, "FreeRTOS" );
    pucByte[ 9 ] = 1;
    size_t ret;
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = 15;

    ret = DNS_ReadNameField( &xSet, 10 );
    TEST_ASSERT_EQUAL( 0, ret );
    TEST_ASSERT_EQUAL_STRING( "FreeRTOS.", xSet.pcName );
}


/* ==================== Testing  DNS_SkipNameField ===========================*/

/**
 * @brief ensures that if pucByte has a size of zero, zero is returned
 */
void test_DNS_SkipNameField_failed_zero_length()
{
    size_t ret;
    uint8_t pucByte[ 20 ];

    memset( pucByte, 0x00, 20 );

    ret = DNS_SkipNameField( pucByte, 0 );

    TEST_ASSERT_EQUAL( 0, ret );
}

/**
 * @brief ensures that the appropriate size is returned + dot, dot, and \0
 */
void test_DNS_SkipNameField_failed_()
{
    uint8_t pucByte[ 300 ] = { 0 };
    size_t ret;

    memset( pucByte, 0x00, 300 );
    pucByte[ 0 ] = 8;
    strcpy( pucByte + 1, "FreeRTOS" );
    pucByte[ 9 ] = 7;
    strcpy( pucByte + 10, "PlusTCP" );

    ret = DNS_SkipNameField( pucByte, 300 );

    TEST_ASSERT_EQUAL( 18, ret );
}


/**
 * @brief ensures that when it is an offset packet and the size is less than 2
 *        bytes, zero is returned
 */
void test_DNS_SkipNameField_fail_fully_coded( void )
{
    uint8_t pucByte[ 2 ] = { 0 };
    size_t ret;

    memset( pucByte, 0x00, 2 );
    pucByte[ 0 ] = dnsNAME_IS_OFFSET;

    ret = DNS_SkipNameField( pucByte, 2 );

    TEST_ASSERT_EQUAL( 0, ret );
}

/**
 * @brief ensures that when it is an offset packet and the size is greater
 *        than 2, 2 is returned
 */
void test_DNS_SkipNameField_success_fully_coded_gt_uint16( void )
{
    uint8_t pucByte[ 300 ] = { 0 };
    size_t ret;

    memset( pucByte, 0x00, 300 );
    pucByte[ 0 ] = dnsNAME_IS_OFFSET;

    ret = DNS_SkipNameField( pucByte, 84 );

    TEST_ASSERT_EQUAL( sizeof( uint16_t ), ret );
}

/**
 * @brief ensures that when the source is shorter than the size markings
 *        zero is returned
 */
void test_DNS_SkipNameField_short_source( void )
{
    uint8_t pucByte[ 300 ] = { 0 };

    memset( pucByte, 0x00, 300 );
    pucByte[ 0 ] = 8;
    strcpy( pucByte + 1, "FreeRTOS" );
    pucByte[ 9 ] = 7;
    strcpy( pucByte + 10, "PlusTCP" );
    size_t ret;

    ret = DNS_SkipNameField( pucByte, 10 );

    TEST_ASSERT_EQUAL( 0, ret );
}

/**
 * @brief ensures that when the last name field is less than the buffer
 *        remaining size, zero is returned
 */
void test_DNS_SkipNameField_small_buffer( void )
{
    uint8_t pucByte[ 300 ] = { 0 };

    memset( pucByte, 0x00, 300 );
    pucByte[ 0 ] = 8;
    strcpy( pucByte + 1, "FreeRTOS" );
    pucByte[ 9 ] = 7;
    strcpy( pucByte + 10, "PlusTCP" );
    size_t ret;

    ret = DNS_SkipNameField( pucByte, 6 );

    TEST_ASSERT_EQUAL( 0, ret );
}

/**
 * @brief A label followed by a compression pointer is stepped over. The pointer
 *        terminates the name, so there is no trailing zero octet.
 */
void test_DNS_SkipNameField_label_then_offset( void )
{
    uint8_t pucByte[ 300 ] = { 0 };
    size_t ret;

    memset( pucByte, 0x00, 300 );
    pucByte[ 0 ] = 3;
    strcpy( ( char * ) pucByte + 1, "www" );
    pucByte[ 4 ] = dnsNAME_IS_OFFSET;
    pucByte[ 5 ] = 12;

    ret = DNS_SkipNameField( pucByte, 300 );

    TEST_ASSERT_EQUAL( 6, ret );
}

/**
 * @brief A label followed by a compression pointer that is cut short by the end
 *        of the message is a malformed name.
 */
void test_DNS_SkipNameField_label_then_truncated_offset( void )
{
    uint8_t pucByte[ 300 ] = { 0 };
    size_t ret;

    memset( pucByte, 0x00, 300 );
    pucByte[ 0 ] = 1;
    pucByte[ 1 ] = 'a';
    pucByte[ 2 ] = dnsNAME_IS_OFFSET;
    pucByte[ 3 ] = 12;

    ret = DNS_SkipNameField( pucByte, 4 );

    TEST_ASSERT_EQUAL( 0, ret );
}

/* ======================== test DNS_DecodeName ============================== */

/**
 * @brief An inline name of two labels decodes to a dotted string.
 */
void test_DNS_DecodeName_inline_name( void )
{
    uint8_t pucMessage[ 32 ] = { 0 };
    char pcName[ 32 ];
    BaseType_t xReturn;

    pucMessage[ 0 ] = 3;
    memcpy( pucMessage + 1, "www", 3 );
    pucMessage[ 4 ] = 3;
    memcpy( pucMessage + 5, "org", 3 );
    pucMessage[ 8 ] = 0;

    xReturn = DNS_DecodeName( pucMessage, sizeof( pucMessage ),
                              pucMessage, sizeof( pucMessage ),
                              pcName, sizeof( pcName ) );

    TEST_ASSERT_EQUAL( pdTRUE, xReturn );
    TEST_ASSERT_EQUAL_STRING( "www.org", pcName );
}

/**
 * @brief A compression pointer is resolved against the start of the message.
 */
void test_DNS_DecodeName_offset_resolved( void )
{
    uint8_t pucMessage[ 32 ] = { 0 };
    char pcName[ 32 ];
    BaseType_t xReturn;

    pucMessage[ 0 ] = dnsNAME_IS_OFFSET;
    pucMessage[ 1 ] = 16;
    pucMessage[ 16 ] = 3;
    memcpy( pucMessage + 17, "org", 3 );
    pucMessage[ 20 ] = 0;

    xReturn = DNS_DecodeName( pucMessage, sizeof( pucMessage ),
                              pucMessage, sizeof( pucMessage ),
                              pcName, sizeof( pcName ) );

    TEST_ASSERT_EQUAL( pdTRUE, xReturn );
    TEST_ASSERT_EQUAL_STRING( "org", pcName );
}

/**
 * @brief A zero-sized destination is rejected without being written to.
 */
void test_DNS_DecodeName_zero_destination( void )
{
    uint8_t pucMessage[ 8 ] = { 0 };
    char pcName[ 2 ] = { 'x', 'y' };
    BaseType_t xReturn;

    xReturn = DNS_DecodeName( pucMessage, sizeof( pucMessage ),
                              pucMessage, sizeof( pucMessage ),
                              pcName, 0U );

    TEST_ASSERT_EQUAL( pdFALSE, xReturn );
    TEST_ASSERT_EQUAL( 'x', pcName[ 0 ] );
}

/**
 * @brief A name with no bytes available decodes to nothing.
 */
void test_DNS_DecodeName_no_bytes_remaining( void )
{
    uint8_t pucMessage[ 8 ] = { 0 };
    char pcName[ 8 ] = { 'x' };
    BaseType_t xReturn;

    xReturn = DNS_DecodeName( pucMessage, sizeof( pucMessage ),
                              pucMessage, 0U,
                              pcName, sizeof( pcName ) );

    TEST_ASSERT_EQUAL( pdFALSE, xReturn );
    TEST_ASSERT_EQUAL_STRING( "", pcName );
}

/**
 * @brief A name that is nothing but the root label is not a usable name.
 */
void test_DNS_DecodeName_root_only( void )
{
    uint8_t pucMessage[ 8 ] = { 0 };
    char pcName[ 8 ] = { 'x' };
    BaseType_t xReturn;

    xReturn = DNS_DecodeName( pucMessage, sizeof( pucMessage ),
                              pucMessage, sizeof( pucMessage ),
                              pcName, sizeof( pcName ) );

    TEST_ASSERT_EQUAL( pdFALSE, xReturn );
    TEST_ASSERT_EQUAL_STRING( "", pcName );
}

/**
 * @brief A compression pointer cut short by the end of the message is rejected.
 */
void test_DNS_DecodeName_truncated_offset( void )
{
    uint8_t pucMessage[ 8 ] = { 0 };
    char pcName[ 8 ];
    BaseType_t xReturn;

    pucMessage[ 7 ] = dnsNAME_IS_OFFSET;

    xReturn = DNS_DecodeName( pucMessage, sizeof( pucMessage ),
                              &( pucMessage[ 7 ] ), 1U,
                              pcName, sizeof( pcName ) );

    TEST_ASSERT_EQUAL( pdFALSE, xReturn );
    TEST_ASSERT_EQUAL_STRING( "", pcName );
}

/**
 * @brief A compression pointer with no message to resolve it against is rejected.
 */
void test_DNS_DecodeName_offset_without_message( void )
{
    uint8_t pucName[ 8 ] = { 0 };
    char pcName[ 8 ];
    BaseType_t xReturn;

    pucName[ 0 ] = dnsNAME_IS_OFFSET;
    pucName[ 1 ] = 0;

    xReturn = DNS_DecodeName( NULL, 0U,
                              pucName, sizeof( pucName ),
                              pcName, sizeof( pcName ) );

    TEST_ASSERT_EQUAL( pdFALSE, xReturn );
    TEST_ASSERT_EQUAL_STRING( "", pcName );
}

/**
 * @brief A compression pointer targeting a byte outside the message is rejected.
 */
void test_DNS_DecodeName_offset_out_of_bounds( void )
{
    uint8_t pucMessage[ 8 ] = { 0 };
    char pcName[ 8 ];
    BaseType_t xReturn;

    pucMessage[ 0 ] = dnsNAME_IS_OFFSET;
    pucMessage[ 1 ] = 200;

    xReturn = DNS_DecodeName( pucMessage, sizeof( pucMessage ),
                              pucMessage, sizeof( pucMessage ),
                              pcName, sizeof( pcName ) );

    TEST_ASSERT_EQUAL( pdFALSE, xReturn );
    TEST_ASSERT_EQUAL_STRING( "", pcName );
}

/**
 * @brief A chain of compression pointers longer than the hop limit is rejected.
 */
void test_DNS_DecodeName_offset_hop_limit( void )
{
    uint8_t pucMessage[ 32 ] = { 0 };
    char pcName[ 8 ];
    BaseType_t xReturn;
    size_t uxIndex;

    /* More hops than the decoder is willing to follow. */
    for( uxIndex = 0U; uxIndex < 30U; uxIndex += 2U )
    {
        pucMessage[ uxIndex ] = dnsNAME_IS_OFFSET;
        pucMessage[ uxIndex + 1U ] = ( uint8_t ) ( uxIndex + 2U );
    }

    xReturn = DNS_DecodeName( pucMessage, sizeof( pucMessage ),
                              pucMessage, sizeof( pucMessage ),
                              pcName, sizeof( pcName ) );

    TEST_ASSERT_EQUAL( pdFALSE, xReturn );
    TEST_ASSERT_EQUAL_STRING( "", pcName );
}

/**
 * @brief A label that runs past the end of the message is rejected.
 */
void test_DNS_DecodeName_label_past_end_of_message( void )
{
    uint8_t pucMessage[ 8 ] = { 0 };
    char pcName[ 16 ];
    BaseType_t xReturn;

    pucMessage[ 0 ] = 10;

    xReturn = DNS_DecodeName( pucMessage, sizeof( pucMessage ),
                              pucMessage, sizeof( pucMessage ),
                              pcName, sizeof( pcName ) );

    TEST_ASSERT_EQUAL( pdFALSE, xReturn );
    TEST_ASSERT_EQUAL_STRING( "", pcName );
}

/**
 * @brief A name that does not fit the destination is rejected, not truncated.
 */
void test_DNS_DecodeName_does_not_fit_destination( void )
{
    uint8_t pucMessage[ 16 ] = { 0 };
    char pcName[ 4 ];
    BaseType_t xReturn;

    pucMessage[ 0 ] = 8;
    memcpy( pucMessage + 1, "FreeRTOS", 8 );
    pucMessage[ 9 ] = 0;

    xReturn = DNS_DecodeName( pucMessage, sizeof( pucMessage ),
                              pucMessage, sizeof( pucMessage ),
                              pcName, sizeof( pcName ) );

    TEST_ASSERT_EQUAL( pdFALSE, xReturn );
    TEST_ASSERT_EQUAL_STRING( "", pcName );
}

/* =================== test prepare Reply DNS Message ======================= */

/**
 * @brief Send a DNS message successfully : IPv4
 */
void test_prepareReplyDNSMessage_success( void )
{
    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    uint8_t ether_buffer[ 300 ] = { 0 };
    size_t uxDataLength;
    NetworkEndPoint_t xEndPoint = { 0 };

    pxNetworkBuffer.pucEthernetBuffer = ether_buffer;
    pxNetworkBuffer.xDataLength = 300;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;


    BaseType_t lNetLength = 50;
    UDPPacket_t * pxUDPPacket;
    IPHeader_t * pxIPHeader;
    UDPHeader_t * pxUDPHeader;

    pxUDPPacket = ( ( UDPPacket_t * )
                    pxNetworkBuffer.pucEthernetBuffer );
    pxIPHeader = &pxUDPPacket->xIPHeader;
    pxIPHeader->ucVersionHeaderLength = 0x0;
    pxUDPHeader = &pxUDPPacket->xUDPHeader;
    IPPacket_t * xIPPacket = ( ( IPPacket_t * ) pxNetworkBuffer.pucEthernetBuffer );

    pxIPHeader->ulSourceIPAddress = 1234;

    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );

    usGenerateChecksum_ExpectAnyArgsAndReturn( 555 );
    usGenerateProtocolChecksum_ExpectAnyArgsAndReturn( 444 );

    prepareReplyDNSMessage( &pxNetworkBuffer,
                            lNetLength );

    uxDataLength = ( ( size_t ) lNetLength ) + ipSIZE_OF_IPv4_HEADER +
                   ipSIZE_OF_UDP_HEADER + ipSIZE_OF_ETH_HEADER;

    TEST_ASSERT_EQUAL( pxNetworkBuffer.xDataLength, uxDataLength );
    TEST_ASSERT_EQUAL( pxIPHeader->ucTimeToLive, ipconfigUDP_TIME_TO_LIVE );
}

/**
 * @brief Send a DNS message used in MDNS successfully : IPv4
 */
void test_prepareReplyDNSMessage_success_MDNS( void )
{
    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    uint8_t ether_buffer[ 300 ] = { 0 };
    size_t uxDataLength;
    NetworkEndPoint_t xEndPoint = { 0 };

    pxNetworkBuffer.pucEthernetBuffer = ether_buffer;
    pxNetworkBuffer.xDataLength = 300;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;

    BaseType_t lNetLength = 50;
    UDPPacket_t * pxUDPPacket;
    IPHeader_t * pxIPHeader;
    UDPHeader_t * pxUDPHeader;

    pxUDPPacket = ( ( UDPPacket_t * )
                    pxNetworkBuffer.pucEthernetBuffer );
    pxIPHeader = &pxUDPPacket->xIPHeader;
    pxIPHeader->ucVersionHeaderLength = 0x0;
    pxUDPHeader = &pxUDPPacket->xUDPHeader;
    IPPacket_t * xIPPacket = ( ( IPPacket_t * ) pxNetworkBuffer.pucEthernetBuffer );

    pxIPHeader->ulSourceIPAddress = 1234;
    pxIPHeader->ulDestinationIPAddress = ipMDNS_IP_ADDRESS;

    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );

    usGenerateChecksum_ExpectAnyArgsAndReturn( 555 );
    usGenerateProtocolChecksum_ExpectAnyArgsAndReturn( 444 );

    prepareReplyDNSMessage( &pxNetworkBuffer,
                            lNetLength );

    uxDataLength = ( ( size_t ) lNetLength ) + ipSIZE_OF_IPv4_HEADER +
                   ipSIZE_OF_UDP_HEADER + ipSIZE_OF_ETH_HEADER;

    TEST_ASSERT_EQUAL( pxNetworkBuffer.xDataLength, uxDataLength );
    TEST_ASSERT_EQUAL( pxIPHeader->ucTimeToLive, ipMDNS_TIME_TO_LIVE );
}

/**
 * @brief Send a DNS message , but end point on NetMask is NULL : IPv4
 */
void test_prepareReplyDNSMessage_NullEndPoint( void )
{
    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    uint8_t ether_buffer[ 300 ] = { 0 };
    size_t uxDataLength;
    NetworkEndPoint_t xEndPoint = { 0 };

    pxNetworkBuffer.pucEthernetBuffer = ether_buffer;
    pxNetworkBuffer.xDataLength = 300;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;


    BaseType_t lNetLength = 50;
    UDPPacket_t * pxUDPPacket;
    IPHeader_t * pxIPHeader;
    UDPHeader_t * pxUDPHeader;

    pxUDPPacket = ( ( UDPPacket_t * )
                    pxNetworkBuffer.pucEthernetBuffer );
    pxIPHeader = &pxUDPPacket->xIPHeader;
    pxIPHeader->ucVersionHeaderLength = 0x0;
    pxUDPHeader = &pxUDPPacket->xUDPHeader;
    IPPacket_t * xIPPacket = ( ( IPPacket_t * ) pxNetworkBuffer.pucEthernetBuffer );

    pxIPHeader->ulSourceIPAddress = 1234;

    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );

    usGenerateChecksum_ExpectAnyArgsAndReturn( 555 );
    usGenerateProtocolChecksum_ExpectAnyArgsAndReturn( 444 );

    prepareReplyDNSMessage( &pxNetworkBuffer,
                            lNetLength );

    uxDataLength = ( ( size_t ) lNetLength ) + ipSIZE_OF_IPv4_HEADER +
                   ipSIZE_OF_UDP_HEADER + ipSIZE_OF_ETH_HEADER;

    TEST_ASSERT_EQUAL( pxNetworkBuffer.xDataLength, uxDataLength );
}

/**
 * @brief Send a DNS message successfully , when frame type is IPv6
 */
void test_prepareReplyDNSMessage_IPv6success( void )
{
    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    uint8_t ether_buffer[ 300 ] = { 0 };
    size_t uxDataLength;
    NetworkEndPoint_t xEndPoint = { 0 };

    pxNetworkBuffer.pucEthernetBuffer = ether_buffer;
    pxNetworkBuffer.xDataLength = 300;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;

    BaseType_t lNetLength = 50;

    IPPacket_IPv6_t * xIPPacket_IPv6 = ( ( IPPacket_IPv6_t * ) pxNetworkBuffer.pucEthernetBuffer );
    xIPPacket_IPv6->xEthernetHeader.usFrameType = ipIPv6_FRAME_TYPE;

    UDPPacket_t * pxUDPPacket;
    IPHeader_t * pxIPHeader;
    UDPHeader_t * pxUDPHeader;

    pxUDPPacket = ( ( UDPPacket_t * )
                    pxNetworkBuffer.pucEthernetBuffer );
    pxIPHeader = &pxUDPPacket->xIPHeader;
    pxUDPHeader = &pxUDPPacket->xUDPHeader;
    IPPacket_t * xIPPacket = ( ( IPPacket_t * ) pxNetworkBuffer.pucEthernetBuffer );

    pxIPHeader->ulSourceIPAddress = 1234;
    pxIPHeader->ucVersionHeaderLength = 0x60U;

    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv6_HEADER );

    usGenerateProtocolChecksum_ExpectAnyArgsAndReturn( 444 );

    prepareReplyDNSMessage( &pxNetworkBuffer,
                            lNetLength );

    uxDataLength = ( ( size_t ) lNetLength ) + ipSIZE_OF_IPv6_HEADER +
                   ipSIZE_OF_UDP_HEADER + ipSIZE_OF_ETH_HEADER;

    TEST_ASSERT_EQUAL( pxNetworkBuffer.xDataLength, uxDataLength );
}

/**
 * @brief Send a DNS message fail , when frame type is IPv6
 */
void test_prepareReplyDNSMessage_IPv6Fail( void )
{
    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    uint8_t ether_buffer[ 300 ] = { 0 };
    size_t uxDataLength;
    NetworkEndPoint_t xEndPoint = { 0 };

    pxNetworkBuffer.pucEthernetBuffer = ether_buffer;
    pxNetworkBuffer.xDataLength = 300;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;

    BaseType_t lNetLength = 50;
    UDPPacket_t * pxUDPPacket;
    IPHeader_t * pxIPHeader;
    UDPHeader_t * pxUDPHeader;

    pxUDPPacket = ( ( UDPPacket_t * )
                    pxNetworkBuffer.pucEthernetBuffer );
    pxIPHeader = &pxUDPPacket->xIPHeader;
    pxIPHeader->ucVersionHeaderLength = 0x0;
    pxUDPHeader = &pxUDPPacket->xUDPHeader;
    IPPacket_t * xIPPacket = ( ( IPPacket_t * ) pxNetworkBuffer.pucEthernetBuffer );

    pxIPHeader->ulSourceIPAddress = 1234;
    pxIPHeader->ucVersionHeaderLength = 0x0U;

    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv6_HEADER );

    usGenerateChecksum_ExpectAnyArgsAndReturn( 555 );
    usGenerateProtocolChecksum_ExpectAnyArgsAndReturn( 444 );

    prepareReplyDNSMessage( &pxNetworkBuffer,
                            lNetLength );

    uxDataLength = ( ( size_t ) lNetLength ) + ipSIZE_OF_IPv6_HEADER +
                   ipSIZE_OF_UDP_HEADER + ipSIZE_OF_ETH_HEADER;

    TEST_ASSERT_EQUAL( pxNetworkBuffer.xDataLength, uxDataLength );
    TEST_ASSERT_EQUAL( pxIPHeader->ucTimeToLive, ipconfigUDP_TIME_TO_LIVE );
}

/* / * =========================== test DNS_TreatNBNS  ========================== * / */

/**
 * @brief ensures that when buffer with size less than 92 bytes is passed,
 *        vReturnEthernetFrame is not called
 */
void test_DNS_TreatNBNS_Fail_MinimumBufferSize( void )
{
    uint8_t pucPayload[ 300 ] = { 0 };
    size_t uxBufferLength;
    uint32_t ulIPAddress;
    struct xNetworkEndPoint xEndPoint = { 0 };
    NetworkBufferDescriptor_t xNetworkBuffer;
    uint16_t * pusFlags, offset_of_uc = offsetof( NBNSRequest_t, usFlags );

    xNetworkBuffer.pxEndPoint = &xEndPoint;

    DNS_TreatNBNS( pucPayload,
                   91, /*minimum buffer size: 92 bytes*/
                   1234 );
}

/**
 * @brief ensures that when Payload of the message passed is NULL,
 *        vReturnEthernetFrame is not called
 */
void test_DNS_TreatNBNS_Fail_NullPayload( void )
{
    uint8_t * pucPayload = NULL;
    size_t uxBufferLength;
    uint32_t ulIPAddress;
    struct xNetworkEndPoint xEndPoint = { 0 };
    NetworkBufferDescriptor_t xNetworkBuffer;
    uint16_t * pusFlags, offset_of_uc = offsetof( NBNSRequest_t, usFlags );

    xNetworkBuffer.pxEndPoint = &xEndPoint;

    DNS_TreatNBNS( pucPayload,
                   300,
                   1234 );
}

/**
 * @brief ensures that when a random payload is passed, vReturnEthernetFrame is
 *        not called
 */
void test_DNS_TreatNBNS_success( void )
{
    uint8_t pucPayload[ 300 ] = { 0 };
    size_t uxBufferLength;
    uint32_t ulIPAddress;
    struct xNetworkEndPoint xEndPoint = { 0 };
    NetworkBufferDescriptor_t xNetworkBuffer;
    uint16_t * pusFlags, offset_of_uc = offsetof( NBNSRequest_t, usFlags );

    xNetworkBuffer.pxEndPoint = &xEndPoint;

    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( NULL );

/*
 *  usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );
 *  usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );
 *  usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );
 */
    DNS_TreatNBNS( pucPayload,
                   300,
                   1234 );
}

/**
 * @brief ensures that when a NULL payload is passed, no API is called
 *
 */
void test_DNS_TreatNBNS_FailNullPayload( void )
{
    uint8_t * pucPayload = NULL;
    size_t uxBufferLength;
    uint32_t ulIPAddress;
    struct xNetworkEndPoint xEndPoint = { 0 };
    NetworkBufferDescriptor_t xNetworkBuffer;
    uint16_t * pusFlags, offset_of_uc = offsetof( NBNSRequest_t, usFlags );

    xNetworkBuffer.pxEndPoint = &xEndPoint;

/*
 *  usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );
 *  usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );
 *  usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );
 */
    DNS_TreatNBNS( pucPayload,
                   300,
                   1234 );
}

/**
 * @brief ensures that when a Length of the buffer is lesser than uxBytesNeeded , no API is called
 *
 */
void test_DNS_TreatNBNS_FailLessBufferSize( void )
{
    uint8_t * pucPayload = NULL;
    size_t uxBufferLength;
    uint32_t ulIPAddress;
    struct xNetworkEndPoint xEndPoint = { 0 };
    NetworkBufferDescriptor_t xNetworkBuffer;
    uint16_t * pusFlags, offset_of_uc = offsetof( NBNSRequest_t, usFlags );

    xNetworkBuffer.pxEndPoint = &xEndPoint;

/*
 *  usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );
 *  usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );
 *  usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );
 */
    DNS_TreatNBNS( pucPayload,
                   ( sizeof( UDPPacket_t ) + sizeof( NBNSRequest_t ) - 1 ),
                   1234 );
}

/**
 * @brief ensures that when a random payload is passed, vReturnEthernetFrame is
 *        not called
 */
void test_DNS_TreatNBNS_success_nbns_mask( void )
{
    uint8_t pucPayload[ 300 ] = { 0 };
    size_t uxBufferLength;
    uint32_t ulIPAddress;
    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };

    pxNetworkBuffer.pucEthernetBuffer = pucPayload;

    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );

    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_MASK );

    DNS_TreatNBNS( pucPayload,
                   300,
                   1234 );
}

/**
 * @brief ensures that when new buffer is NULL, vReturnEthernetFrame is not
 *        called
 */
void test_DNS_TreatNBNS_success_nbns_query_trailing_space( void )
{
    uint8_t pucPayload[ 300 ] = { 0 };
    uint8_t ether_buffer[ 300 ] = { 0 };
    size_t uxBufferLength;
    uint32_t ulIPAddress;

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };

    pxNetworkBuffer.pucEthernetBuffer = ether_buffer;

    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY );

    DNS_TreatNBNS( pucPayload,
                   300,
                   1234 );
    ASSERT_DNS_QUERY_HOOK_NOT_CALLED();
}

/**
 * @brief ensures that when buffer is NULL, vReturnEthernetFrame is not
 *        called
 */
void test_DNS_TreatNBNS_success_nbns_query( void )
{
    uint8_t pucPayload[ 300 ] = { 0 };
    uint8_t ether_buffer[ 300 ] = { 0 };
    size_t uxBufferLength;
    uint32_t ulIPAddress;

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };

    pxNetworkBuffer.pucEthernetBuffer = ether_buffer;

    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY );
/*  FreeRTOS_FindEndPointOnNetMask_ExpectAnyArgsAndReturn( NULL ); */
/*  pxDuplicateNetworkBufferWithDescriptor_ExpectAnyArgsAndReturn( NULL ); */

    DNS_TreatNBNS( pucPayload,
                   300,
                   1234 );
    ASSERT_DNS_QUERY_HOOK_NOT_CALLED();
}

/**
 * @brief ensures that when new buffer is NULL, vReturnEthernetFrame is not
 *        called
 */
void test_DNS_TreatNBNS_success_nbns_query_network_buffer_null( void )
{
    uint8_t pucPayload[ 300 ] = { 0 };
    size_t uxBufferLength = 300;
    uint32_t ulIPAddress;


    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( NULL );

/*
 *  usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY );
 *  usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );
 *  usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY );
 */

    DNS_TreatNBNS( pucPayload,
                   uxBufferLength,
                   1234 );
    /*ASSERT_DNS_QUERY_HOOK_CALLED(); */
}

/**
 * @brief success path, formed packet is sent over the network with
 *        vReturnEthernetFrame
 */
void test_DNS_TreatNBNS_success_nbns_non_fixed_size_buffer( void )
{
/*	XXX */
    uint8_t pucPayload[ 300 ] = { 0 };
    size_t uxBufferLength = 300;
    uint32_t ulIPAddress;

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    struct xNetworkEndPoint xEndPoint = { 0 };

    xEndPoint.ipv4_settings.ulIPAddress = 0xABCD1234;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;
    pxNetworkBuffer.pucEthernetBuffer = pucPayload;
    pxNetworkBuffer.xDataLength = 300;

    NetworkBufferDescriptor_t pxNewBuffer = { 0 };
    pxNewBuffer.pxEndPoint = &xEndPoint;
    pxNewBuffer.pucEthernetBuffer = pucPayload;
    pxNewBuffer.xDataLength = 300;

    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );
    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY ); /* usFlags */
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );      /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY );
    pxResizeNetworkBufferWithDescriptor_ExpectAnyArgsAndReturn( &pxNewBuffer );

    usGenerateChecksum_ExpectAnyArgsAndReturn( 4 );
    usGenerateProtocolChecksum_ExpectAnyArgsAndReturn( 4 );
    vReturnEthernetFrame_Expect( &pxNetworkBuffer, pdFALSE ); /* goal */


    DNS_TreatNBNS( pucPayload,
                   uxBufferLength,
                   1234 );
    ASSERT_DNS_QUERY_HOOK_CALLED();
}

/**
 * @brief success path, BufferAllocation_1.c is used, the Network Buffers can contain at least
 *  ipconfigNETWORK_MTU + ipSIZE_OF_ETH_HEADER.
 */
void test_DNS_TreatNBNS_Fail_BufferAllocation1( void )
{
/*	XXX */
    uint8_t pucPayload[ 300 ] = { 0 };
    size_t uxBufferLength = 300;
    uint32_t ulIPAddress;

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    struct xNetworkEndPoint xEndPoint = { 0 };

    xEndPoint.ipv4_settings.ulIPAddress = 0xABCD1234;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;
    pxNetworkBuffer.pucEthernetBuffer = pucPayload;
    pxNetworkBuffer.xDataLength = 3000;

    hook_return = pdTRUE;
    xBufferAllocFixedSize = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );
    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY ); /* usFlags */
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );      /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY );

    DNS_TreatNBNS( pucPayload, uxBufferLength, 1234 );
    ASSERT_DNS_QUERY_HOOK_CALLED();
}

/**
 * @brief success path, BufferAllocation_1.c is used, the Network Buffers can contain at least
 *  ipconfigNETWORK_MTU + ipSIZE_OF_ETH_HEADER.
 */
void test_DNS_TreatNBNS_success_BufferAllocation1( void )
{
/*	XXX */
    uint8_t pucPayload[ 300 ] = { 0 };
    size_t uxBufferLength = 300;
    uint32_t ulIPAddress;

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    struct xNetworkEndPoint xEndPoint = { 0 };

    xEndPoint.ipv4_settings.ulIPAddress = 0xABCD1234;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;
    pxNetworkBuffer.pucEthernetBuffer = pucPayload;
    pxNetworkBuffer.xDataLength = 300;

    hook_return = pdTRUE;
    xBufferAllocFixedSize = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );
    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY ); /* usFlags */
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );      /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY );

    usGenerateChecksum_ExpectAnyArgsAndReturn( 4 );
    usGenerateProtocolChecksum_ExpectAnyArgsAndReturn( 4 );
    vReturnEthernetFrame_Expect( &pxNetworkBuffer, pdFALSE ); /* goal */

    DNS_TreatNBNS( pucPayload, uxBufferLength, 1234 );
    ASSERT_DNS_QUERY_HOOK_CALLED();
}

/**
 * @brief fail path : application informs that the name in 'ucNBNSName' does not refer to this host.
 */
void test_DNS_TreatNBNS_fail_DNSHookFail( void )
{
/*	XXX */
    uint8_t pucPayload[ 300 ] = { 0 };
    size_t uxBufferLength = 300;
    uint32_t ulIPAddress;

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    struct xNetworkEndPoint xEndPoint = { 0 };

    pxNetworkBuffer.pxEndPoint = &xEndPoint;
    pxNetworkBuffer.pucEthernetBuffer = pucPayload;
    pxNetworkBuffer.xDataLength = 300;

    hook_return = pdFALSE;

    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );
    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY ); /* usFlags */
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );      /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY );

    DNS_TreatNBNS( pucPayload, uxBufferLength, 1234 );
    ASSERT_DNS_QUERY_HOOK_CALLED();
}

/**
 * @brief ensures that when pxResizeNetworkBufferWithDescriptor() fails to allocate buffer
 *        we break out of the loop and nothing is sent over the network
 */
void test_DNS_TreatNBNS_success_nbns_null_buffer( void )
{
/*	XXX */
    uint8_t pucPayload[ 300 ] = { 0 };
    size_t uxBufferLength = 300;
    uint32_t ulIPAddress;

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    struct xNetworkEndPoint xEndPoint = { 0 };

    xEndPoint.ipv4_settings.ulIPAddress = 0xABCD1234;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;
    pxNetworkBuffer.pucEthernetBuffer = pucPayload;
    pxNetworkBuffer.xDataLength = 300;

    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );
    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY ); /* usFlags */
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );      /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY );
    pxResizeNetworkBufferWithDescriptor_ExpectAnyArgsAndReturn( NULL );

    DNS_TreatNBNS( pucPayload,
                   uxBufferLength,
                   1234 );
    ASSERT_DNS_QUERY_HOOK_CALLED();
}

/**
 * @brief success path, formed packet is sent over the network with
 *        vReturnEthernetFrame
 */
void test_DNS_TreatNBNS_success_nbns_non_fixed_size_buffer2( void )
{
    uint8_t pucPayload[ 300 ] = { 0 };
    size_t uxBufferLength = 300;
    uint32_t ulIPAddress;

    xBufferAllocFixedSize = pdFALSE;
    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    struct xNetworkEndPoint xEndPoint = { 0 };

    xEndPoint.ipv4_settings.ulIPAddress = 0xABCD1234;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;
    pxNetworkBuffer.pucEthernetBuffer = pucPayload;
    pxNetworkBuffer.xDataLength = 300;

    hook_return = pdTRUE;
    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY ); /* usFlags */
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );      /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY );
    pxResizeNetworkBufferWithDescriptor_ExpectAnyArgsAndReturn( &pxNetworkBuffer );

    usGenerateChecksum_ExpectAnyArgsAndReturn( 4 );
    usGenerateProtocolChecksum_ExpectAnyArgsAndReturn( 4 );
    vReturnEthernetFrame_Expect( &pxNetworkBuffer, pdFALSE ); /* goal */

    DNS_TreatNBNS( pucPayload,
                   uxBufferLength,
                   1234 );
    ASSERT_DNS_QUERY_HOOK_CALLED();
}

/**
 * @brief success path, formed packet is sent over the network with
 *        vReturnEthernetFrame
 */
void test_DNS_TreatNBNS_success_nbns_non_fixed_size_buffer3( void )
{
    uint8_t pucPayload[ 300 ] = { 0 };
    size_t uxBufferLength = 300;
    uint32_t ulIPAddress;

    NetworkBufferDescriptor_t xNetworkBuffer;
    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    struct xNetworkEndPoint xEndPoint = { 0 };

    xEndPoint.ipv4_settings.ulIPAddress = 0xABCD1234;
    xNetworkBuffer.pxEndPoint = &xEndPoint;
    uint8_t buffer[ 300 ];

    pxNetworkBuffer.pucEthernetBuffer = buffer;
    pxNetworkBuffer.xDataLength = 300;

    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY ); /* usFlags */
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_CLASS_IN );           /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY );

    DNS_TreatNBNS( pucPayload,
                   uxBufferLength,
                   1234 );
}

/**
 * @brief Endpoint is not fully up (invalid IP)
 */
void test_DNS_TreatNBNS_EndpointHasNoValidIP( void )
{
    uint8_t pucPayload[ 300 ] = { 0 };
    size_t uxBufferLength = 300;
    uint32_t ulIPAddress;

    NetworkBufferDescriptor_t xNetworkBuffer = { 0 };
    struct xNetworkEndPoint xEndPoint = { 0 };

    xNetworkBuffer.pxEndPoint = &xEndPoint;
    uint8_t buffer[ 300 ];

    xNetworkBuffer.pucEthernetBuffer = buffer;
    xNetworkBuffer.xDataLength = 300;
    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &xNetworkBuffer );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY ); /* usFlags */
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );      /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY );

    DNS_TreatNBNS( pucPayload,
                   uxBufferLength,
                   1234 );
}

/**
 * @brief ensures that when pucPayload + dnsNBNS_ENCODED_NAME_LENGTH = 41U = 'A'
 *        we break out of the loop and nothing is sent over the network if the
 *        whole name if not in capital letters and terminated with '\0'
 */
void test_DNS_TreatNBNS_success_empty_char_nbns_name( void )
{
    uint8_t pucPayload[ 300 ] = { 0 };
    NetworkBufferDescriptor_t xNetworkBuffer;
    struct xNetworkEndPoint xEndPoint = { 0 };

    xNetworkBuffer.pxEndPoint = &xEndPoint;

    pucPayload[ ( dnsNBNS_ENCODED_NAME_LENGTH - 2 ) +
                offsetof( NBNSRequest_t, ucName ) ] = 2 + 0x41U;
    pucPayload[ ( dnsNBNS_ENCODED_NAME_LENGTH - 2 ) +
                offsetof( NBNSRequest_t, ucName ) + 1 ] = ' ' + 0x41U;

    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &xNetworkBuffer );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY | dnsNBNS_FLAGS_RESPONSE );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY );
    FreeRTOS_dns_update_ExpectAnyArgsAndReturn( 1 );

    DNS_TreatNBNS( pucPayload,
                   300,
                   1234 );
}

/**
 * @brief ensures that when pucPayload + dnsNBNS_ENCODED_NAME_LENGTH = 41U = 'A'
 *        we break out of the loop and nothing is sent over the network if the
 *        whole name if not in capital letters and terminated with '\0'
 */
void test_DNS_TreatNBNS_success_empty_char_nbns_name2( void )
{
    uint8_t pucPayload[ 300 ] = { 0 };
    NetworkBufferDescriptor_t xNetworkBuffer;
    struct xNetworkEndPoint xEndPoint = { 0 };

    xNetworkBuffer.pxEndPoint = &xEndPoint;

    pucPayload[ ( dnsNBNS_ENCODED_NAME_LENGTH - 2 ) +
                offsetof( NBNSRequest_t, ucName ) ] = 2 + 0x41U;

    pucPayload[ ( dnsNBNS_ENCODED_NAME_LENGTH - 2 ) + /* 32 - 2 */
                offsetof( NBNSRequest_t, ucName ) + 1 ] = ' ' + 0x41U;

    pucPayload[ ( dnsNBNS_ENCODED_NAME_LENGTH - 2 ) + /* 32 - 2 */
                offsetof( NBNSRequest_t, ucName ) - 1 ] = ' ' + 0x41U;

    pucPayload[ ( dnsNBNS_ENCODED_NAME_LENGTH - 2 ) + /* 32 - 2 */
                offsetof( NBNSRequest_t, ucName ) - 2 ] = ' ' + 0x42U;

    pucPayload[ ( dnsNBNS_ENCODED_NAME_LENGTH - 2 ) + /* 32 - 2 */
                offsetof( NBNSRequest_t, ucName ) - 3 ] = ' ' + 0x41U;

    pucPayload[ ( dnsNBNS_ENCODED_NAME_LENGTH - 2 ) + /* 32 - 2 */
                offsetof( NBNSRequest_t, ucName ) - 4 ] = ' ' + 0x41U;

    pucPayload[ ( dnsNBNS_ENCODED_NAME_LENGTH - 2 ) + /* 32 - 2 */
                offsetof( NBNSRequest_t, ucName ) - 5 ] = ' ' + 0x41U;

    pucPayload[ ( dnsNBNS_ENCODED_NAME_LENGTH - 2 ) + /* 32 - 2 */
                offsetof( NBNSRequest_t, ucName ) - 6 ] = ' ' + 0x41U;

    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &xNetworkBuffer );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY | dnsNBNS_FLAGS_RESPONSE );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_TYPE_NET_BIOS );
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY );
    FreeRTOS_dns_update_ExpectAnyArgsAndReturn( 1 );

    DNS_TreatNBNS( pucPayload,
                   300,
                   1234 );
}
/* ======================== test DNS_ParseDNSReply ========================== */

/**
 * @brief ensures that when the passed buffer is smaller than DNS_Message_t
 *        false is returned
 */
void test_DNS_ParseDNSReply_fail_small_buffer( void )
{
    uint32_t ret;
    uint8_t pucUDPPayloadBuffer[ sizeof( DNSMessage_t ) - 2 ];
    size_t uxBufferLength = sizeof( DNSMessage_t ) - 2;
    BaseType_t xExpected = pdFALSE;
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );
    TEST_ASSERT_EQUAL( pdFALSE, ret );
}

/**
 * @brief ensures that when the buffer is empty false is returned
 */
void test_DNS_ParseDNSReply_fail_no_namefield( void )
{
    uint32_t ret;
    uint8_t pucUDPPayloadBuffer[ 300 ] = { 0 };
    size_t uxBufferLength = 300;
    BaseType_t xExpected = pdFALSE;
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );
    TEST_ASSERT_EQUAL( pdFALSE, ret );
}


/**
 * @brief
 */
void test_DNS_ParseDNSReply_fail( void )
{
    uint32_t ret;
    uint8_t pucUDPPayloadBuffer[ 300 ];
    size_t uxBufferLength = 300;
    BaseType_t xExpected = pdFALSE;
    int beg = sizeof( DNSMessage_t );
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;

    memset( pucUDPPayloadBuffer, 0x00, 300 );

    pucUDPPayloadBuffer[ beg++ ] = 8;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOS" );


    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );
    TEST_ASSERT_EQUAL( pdFALSE, ret );
}

/**
 * @brief
 */
void test_DNS_ParseDNSReply_fail_empty_namefield( void )
{
    uint32_t ret;
    uint8_t pucUDPPayloadBuffer[ 300 ];
    size_t uxBufferLength = 300;
    BaseType_t xExpected = pdFALSE;
    uint8_t beg = sizeof( DNSMessage_t );
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );
    pucUDPPayloadBuffer[ offsetof( DNSMessage_t, usQuestions ) ] = 4;

    pucUDPPayloadBuffer[ beg++ ] = 8;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOS" );

    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY ); /* usClass */

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );
    TEST_ASSERT_EQUAL( pdFALSE, ret );
}

/**
 * @brief
 */
void test_DNS_ParseDNSReply_fail_not_enough_space_lt_32( void )
{
    uint32_t ret;
    uint8_t pucUDPPayloadBuffer[ 250 ];
    size_t uxBufferLength = 250;
    char dns[ 64 ];
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );
    memset( dns, 'a', 64 );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    pucUDPPayloadBuffer[ offsetof( DNSMessage_t, usQuestions ) ] = 4;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOS111111111111111111111111111111" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOS111111111111111111111111111111" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOS111111111111111111111111111111" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOS111111111111111111111111111111" );
    beg += 38;

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );
    TEST_ASSERT_EQUAL( pdFALSE, ret );
}

/**
 * @brief
 */
void test_DNS_ParseDNSReply_answer_record_no_answers( void )
{
    uint32_t ret;
    uint8_t pucUDPPayloadBuffer[ 250 ];
    size_t uxBufferLength = 250;
    char dns[ 64 ];
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;
    const uint16_t usFlags = ( dnsRX_FLAGS_MASK | dnsEXPECTED_RX_FLAGS );

    memset( dns, 'a', 64 );
    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    pucUDPPayloadBuffer[ offsetof( DNSMessage_t, usQuestions ) ] = 0;
    pucUDPPayloadBuffer[ offsetof( DNSMessage_t, usAnswers ) ] = 0;

    memcpy( &pucUDPPayloadBuffer[ offsetof( DNSMessage_t, usFlags ) ], &usFlags, sizeof( uint16_t ) );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );
    TEST_ASSERT_EQUAL( pdFALSE, ret );
}

/**
 * @brief Check the case when the DNS answer record
 * doesn't have any answers.
 */
void test_DNS_ParseDNSReply_answer_record_no_answers2( void )
{
    uint32_t ret;
    uint8_t pucUDPPayloadBuffer[ 250 ];
    size_t uxBufferLength = 250;
    char dns[ 64 ];
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;
    const uint16_t usFlags = dnsEXPECTED_RX_FLAGS;

    memset( dns, 'a', 64 );
    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    pucUDPPayloadBuffer[ offsetof( DNSMessage_t, usQuestions ) ] = 0;
    pucUDPPayloadBuffer[ offsetof( DNSMessage_t, usAnswers ) ] = 0;

    memcpy( &pucUDPPayloadBuffer[ offsetof( DNSMessage_t, usFlags ) ], &usFlags, sizeof( uint16_t ) );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );
    TEST_ASSERT_EQUAL( pdFALSE, ret );
}

/**
 * @brief Check the case when the DNS answer record
 * doesn't have any questions.
 */
void test_DNS_ParseDNSReply_answer_record_no_questions( void )
{
    uint32_t ret;
    uint8_t pucUDPPayloadBuffer[ 250 ];
    size_t uxBufferLength = 250;
    char dns[ 64 ];
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;
    const uint16_t usFlags = dnsEXPECTED_RX_FLAGS;

    memset( dns, 'a', 64 );
    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) &pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 0 );
    dns_header->usAnswers = FreeRTOS_htons( 1 );

    memcpy( &pucUDPPayloadBuffer[ offsetof( DNSMessage_t, usFlags ) ], &usFlags, sizeof( uint16_t ) );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */

    hook_return = pdTRUE;

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );
    TEST_ASSERT_EQUAL( pdFALSE, ret );
}

/**
 * @brief Test DNS_ParseDNSReply when the endpoint has an invalid IP (0)
 */
void test_DNS_ParseDNSReply_InvalidEndpointIP( void )
{
    uint32_t ret;
    uint8_t udp_buffer[ 250 + ipUDP_PAYLOAD_OFFSET_IPv4 ] = { 0 };
    uint8_t * pucUDPPayloadBuffer = ( ( uint8_t * ) udp_buffer ) + ipUDP_PAYLOAD_OFFSET_IPv4;
    size_t uxBufferLength = 250;
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;

    xBufferAllocFixedSize = pdTRUE;
    uint8_t * nullAddress = NULL;
    NetworkEndPoint_t xEndPoint = { 0 };

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    pxNetworkBuffer.pucEthernetBuffer = udp_buffer;
    pxNetworkBuffer.xDataLength = uxBufferLength;

    NetworkBufferDescriptor_t pxNewBuffer;
    pxNewBuffer.pucEthernetBuffer = udp_buffer;
    pxNewBuffer.xDataLength = uxBufferLength;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;

    char dns[ 64 ];
    memset( dns, 'a', 64 );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdTRUE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 2 );
    dns_header->usFlags = dnsDNS_PORT;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    beg += sizeof( uint32_t );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    uint8_t * pucNewBuffer = NULL;
    pucNewBuffer = &( pucUDPPayloadBuffer[ ipUDP_PAYLOAD_OFFSET_IPv4 ] );
    LLMNRAnswer_t * pxAnswer = ( LLMNRAnswer_t * ) &( pucNewBuffer[ 56 ] ); /* xOffset1 = 56 */

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST );                    /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );                       /* usClass */

    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );
    TEST_ASSERT_EQUAL( pdFALSE, ret );
}

/**
 * @brief Test DNS_ParseDNSReply when the endpoint is non matching (IPv6)
 */
void test_DNS_ParseDNSReply_InvalidEndpointType( void )
{
    uint32_t ret;
    uint8_t udp_buffer[ prvALIGNED_UDP_PAYLOAD_OFFSET_IPv4 + 250 ] = { 0 };
    uint8_t * pucUDPPayloadBuffer = udp_buffer + prvALIGNED_UDP_PAYLOAD_OFFSET_IPv4;
    size_t uxBufferLength = 250;
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;

    xBufferAllocFixedSize = pdTRUE;
    uint8_t * nullAddress = NULL;
    NetworkEndPoint_t xEndPoint = { 0 };

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    pxNetworkBuffer.pucEthernetBuffer = udp_buffer + prvALIGNED_UDP_PAYLOAD_OFFSET_IPv4 - ipUDP_PAYLOAD_OFFSET_IPv4;
    pxNetworkBuffer.xDataLength = uxBufferLength;

    NetworkBufferDescriptor_t pxNewBuffer;
    pxNewBuffer.pucEthernetBuffer = udp_buffer + prvALIGNED_UDP_PAYLOAD_OFFSET_IPv4 - ipUDP_PAYLOAD_OFFSET_IPv4;
    pxNewBuffer.xDataLength = uxBufferLength;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;
    xEndPoint.bits.bIPv6 = pdTRUE;
    xEndPoint.ipv4_settings.ulIPAddress = 0xABCD1234;

    char dns[ 64 ];
    memset( dns, 'a', 64 );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdTRUE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 2 );
    dns_header->usFlags = dnsDNS_PORT;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    beg += sizeof( uint32_t );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    uint8_t * pucNewBuffer = NULL;
    pucNewBuffer = &( pucUDPPayloadBuffer[ ipUDP_PAYLOAD_OFFSET_IPv4 ] );
    LLMNRAnswer_t * pxAnswer = ( LLMNRAnswer_t * ) &( pucNewBuffer[ 56 ] ); /* xOffset1 = 56 */

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST );                    /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );                       /* usClass */

    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );
    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );
    usGenerateChecksum_ExpectAnyArgsAndReturn( 555 );
    usGenerateProtocolChecksum_ExpectAnyArgsAndReturn( 444 );
    vReturnEthernetFrame_Expect( &pxNetworkBuffer, pdFALSE );

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );
    TEST_ASSERT_EQUAL( pdFALSE, ret );
}

/**
 * @brief
 */
void test_DNS_ParseDNSReply_answer_record_too_many_answers( void )
{
    uint32_t ret;
    uint8_t pucUDPPayloadBuffer[ 250 ] = { 0 };
    size_t uxBufferLength = 250;
    char dns[ 64 ];
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;

    memset( dns, 'a', 64 );
    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) &pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 2 );
    dns_header->usFlags = dnsEXPECTED_RX_FLAGS;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    beg += sizeof( uint32_t );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    /* The records are owned by another name, so they are skipped. The number
     * of records reached is not what this test is about. */
    usChar2u16_IgnoreAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY );

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
}

/**
 * @brief A reply about another name is rejected despite a matching identifier.
 *        Only two usChar2u16() calls are registered, so reaching the answers fails.
 */
void test_DNS_ParseDNSReply_requested_name_mismatch_rejected( void )
{
    uint32_t ret;
    uint8_t pucUDPPayloadBuffer[ 250 ];
    size_t uxBufferLength = 250;
    struct freertos_addrinfo * pxAddressInfo = NULL;
    uint16_t usPort = 80;
    DNSMessage_t * dns_header;
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    size_t beg = sizeof( DNSMessage_t );

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;
    dns_header->usFlags = dnsEXPECTED_RX_FLAGS;
    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 1 );

    /* Self-consistent about "aaa"; nothing refers to the requested name. */
    pucUDPPayloadBuffer[ beg++ ] = 3;
    memcpy( &( pucUDPPayloadBuffer[ beg ] ), "aaa", 3 );
    beg += 3;
    pucUDPPayloadBuffer[ beg++ ] = 0;
    beg += sizeof( uint32_t ); /* The question's type and class. */

    pucUDPPayloadBuffer[ beg++ ] = 3;
    memcpy( &( pucUDPPayloadBuffer[ beg ] ), "aaa", 3 );
    beg += 3;
    pucUDPPayloadBuffer[ beg++ ] = 0;

    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) &( pucUDPPayloadBuffer[ beg ] );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( 0 );

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* question usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );    /* question usClass */

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             pdTRUE,
                             usPort,
                             "bbb" );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
    TEST_ASSERT_NULL( pxAddressInfo );
}

/**
 * @brief The same reply is parsed when it is about the requested name. A third
 *        usChar2u16() call is registered, so a wrong rejection fails the test.
 */
void test_DNS_ParseDNSReply_requested_name_match_accepted( void )
{
    uint32_t ret;
    uint8_t pucUDPPayloadBuffer[ 250 ];
    size_t uxBufferLength = 250;
    struct freertos_addrinfo * pxAddressInfo = NULL;
    uint16_t usPort = 80;
    DNSMessage_t * dns_header;
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    size_t beg = sizeof( DNSMessage_t );

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;
    dns_header->usFlags = dnsEXPECTED_RX_FLAGS;
    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 1 );

    pucUDPPayloadBuffer[ beg++ ] = 3;
    memcpy( &( pucUDPPayloadBuffer[ beg ] ), "aaa", 3 );
    beg += 3;
    pucUDPPayloadBuffer[ beg++ ] = 0;
    beg += sizeof( uint32_t ); /* The question's type and class. */

    pucUDPPayloadBuffer[ beg++ ] = 3;
    memcpy( &( pucUDPPayloadBuffer[ beg ] ), "aaa", 3 );
    beg += 3;
    pucUDPPayloadBuffer[ beg++ ] = 0;

    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) &( pucUDPPayloadBuffer[ beg ] );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( 0 );

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* question usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );    /* question usClass */

    /* Not an address record, so it is skipped. Reaching this read is the point. */
    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_CNAME_HOST ); /* answer usType */

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             pdTRUE,
                             usPort,
                             "aaa" );

    TEST_ASSERT_EQUAL( 0U, ret );
}


/* Parse a reply without answers to a look-up of "aaa", and return what
 * DNS_ParseDNSReply() returns. */
static uint32_t prvParseReplyWithoutAnswers( uint16_t usFlags,
                                             uint16_t usQuestions,
                                             uint8_t ucNameLength,
                                             uint16_t usPort )
{
    uint8_t pucUDPPayloadBuffer[ sizeof( DNSMessage_t ) + 9U ];
    DNSMessage_t * pxHeader = ( DNSMessage_t * ) pucUDPPayloadBuffer;

    memset( pucUDPPayloadBuffer, 0x00, sizeof( pucUDPPayloadBuffer ) );
    pxHeader->usFlags = usFlags;
    pxHeader->usQuestions = FreeRTOS_htons( usQuestions );
    pucUDPPayloadBuffer[ sizeof( DNSMessage_t ) ] = ucNameLength;
    memcpy( &( pucUDPPayloadBuffer[ sizeof( DNSMessage_t ) + 1U ] ), "aaa", 3 );

    callback_called = 0;
    pvCallbackSearchID = NULL;
    pxCallbackAddress = ( struct freertos_addrinfo * ) 0x1234;

    return DNS_ParseDNSReply( pucUDPPayloadBuffer,
                              sizeof( pucUDPPayloadBuffer ),
                              NULL,
                              pdFALSE,
                              usPort,
                              NULL );
}

/**
 * @brief The server says that the name does not exist. The look-up is told
 *        at once, without an address.
 */
void test_DNS_ParseDNSReply_name_error_calls_callback( void )
{
    uint32_t ret;

    xDNSDoCallback_Stub( xStubDNSDoCallback );

    ret = prvParseReplyWithoutAnswers( dnsNAME_ERROR_RX_FLAGS, 1U, 3U, ipDNS_PORT );

    TEST_ASSERT_EQUAL( 0U, ret );
    TEST_ASSERT_EQUAL( 1, callback_called );
    TEST_ASSERT_EQUAL_PTR( 0x1111, pvCallbackSearchID );
    TEST_ASSERT_NULL( pxCallbackAddress );
}

/**
 * @brief The name exists but has no address of the type that was asked for.
 */
void test_DNS_ParseDNSReply_no_records_calls_callback( void )
{
    uint32_t ret;

    xDNSDoCallback_Stub( xStubDNSDoCallback );

    ret = prvParseReplyWithoutAnswers( dnsEXPECTED_RX_FLAGS, 1U, 3U, ipDNS_PORT );

    TEST_ASSERT_EQUAL( 0U, ret );
    TEST_ASSERT_EQUAL( 1, callback_called );
    TEST_ASSERT_EQUAL_PTR( 0x1111, pvCallbackSearchID );
    TEST_ASSERT_NULL( pxCallbackAddress );
}

/**
 * @brief No look-up has this identifier and name, so nothing is called.
 */
void test_DNS_ParseDNSReply_name_error_no_matching_lookup( void )
{
    xDNSDoCallback_ExpectAnyArgsAndReturn( NULL );

    TEST_ASSERT_EQUAL( 0U, prvParseReplyWithoutAnswers( dnsNAME_ERROR_RX_FLAGS, 1U, 3U, ipDNS_PORT ) );
    TEST_ASSERT_EQUAL( 0, callback_called );
}

/**
 * @brief Without a question, with a name that runs past the end, or from the
 *        mDNS port, no look-up is searched for: xDNSDoCallback() has no
 *        expectation here, so CMock fails when it is called.
 */
void test_DNS_ParseDNSReply_name_error_ignored( void )
{
    TEST_ASSERT_EQUAL( 0U, prvParseReplyWithoutAnswers( dnsNAME_ERROR_RX_FLAGS, 0U, 3U, ipDNS_PORT ) );
    TEST_ASSERT_EQUAL( 0U, prvParseReplyWithoutAnswers( dnsNAME_ERROR_RX_FLAGS, 1U, 60U, ipDNS_PORT ) );
    TEST_ASSERT_EQUAL( 0U, prvParseReplyWithoutAnswers( dnsNAME_ERROR_RX_FLAGS, 1U, 3U, ipMDNS_PORT ) );
    TEST_ASSERT_EQUAL( 0, callback_called );
}

/**
 * @brief ensures that the ip set in Setup is passed to the network with
 *        vReturnEthernetFrame
 */
void test_DNS_ParseDNSReply_answer_lmmnr_reply_xBufferAllocFixedsize( void )
{
    uint32_t ret;
    uint8_t udp_buffer[ prvALIGNED_UDP_PAYLOAD_OFFSET_IPv4 + 250 ] = { 0 };
    uint8_t * pucUDPPayloadBuffer = udp_buffer + prvALIGNED_UDP_PAYLOAD_OFFSET_IPv4;
    size_t uxBufferLength = 250;
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;

    xBufferAllocFixedSize = pdTRUE;
    uint8_t * nullAddress = NULL;
    NetworkEndPoint_t xEndPoint = { 0 };

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    pxNetworkBuffer.pucEthernetBuffer = udp_buffer + prvALIGNED_UDP_PAYLOAD_OFFSET_IPv4 - ipUDP_PAYLOAD_OFFSET_IPv4;
    pxNetworkBuffer.xDataLength = uxBufferLength;

    NetworkBufferDescriptor_t pxNewBuffer;
    pxNewBuffer.pucEthernetBuffer = udp_buffer + prvALIGNED_UDP_PAYLOAD_OFFSET_IPv4 - ipUDP_PAYLOAD_OFFSET_IPv4;
    pxNewBuffer.xDataLength = uxBufferLength;

    char dns[ 64 ];
    memset( dns, 'a', 64 );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdTRUE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 2 );
    dns_header->usFlags = dnsDNS_PORT;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    beg += sizeof( uint32_t );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    uint8_t * pucNewBuffer = NULL;
    pucNewBuffer = &( pucUDPPayloadBuffer[ ipUDP_PAYLOAD_OFFSET_IPv4 ] );
    LLMNRAnswer_t * pxAnswer = ( LLMNRAnswer_t * ) &( pucNewBuffer[ 56 ] ); /* xOffset1 = 56 */

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST );                    /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );                       /* usClass */

    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );


    TEST_ASSERT_EQUAL( dnsPARSE_ERROR, ret );
}

/**
 * @brief ensures that the ip set in Setup is passed to the network with
 *        vReturnEthernetFrame
 */
void test_DNS_ParseDNSReply_answer_lmmnr_reply( void )
{
    uint32_t ret;
    uint8_t udp_buffer[ prvALIGNED_UDP_PAYLOAD_OFFSET_IPv4 + 250 ] = { 0 };
    uint8_t * pucUDPPayloadBuffer = udp_buffer + prvALIGNED_UDP_PAYLOAD_OFFSET_IPv4;
    size_t uxBufferLength = 250;
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;
    NetworkEndPoint_t xEndPoint = { 0 };

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    pxNetworkBuffer.pucEthernetBuffer = udp_buffer + prvALIGNED_UDP_PAYLOAD_OFFSET_IPv4 - ipUDP_PAYLOAD_OFFSET_IPv4;
    pxNetworkBuffer.xDataLength = uxBufferLength;

    char dns[ 64 ];
    memset( dns, 'a', 64 );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 2 );
    dns_header->usFlags = dnsDNS_PORT;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    beg += sizeof( uint32_t );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    uint8_t * pucNewBuffer = NULL;
    pucNewBuffer = &( pucUDPPayloadBuffer[ 0 ] );
    LLMNRAnswer_t * pxAnswer = ( LLMNRAnswer_t * ) &( pucNewBuffer[ 56 ] ); /* xOffset1 = 56 */

    xEndPoint.ipv4_settings.ulIPAddress = 11;

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );    /* usClass */
    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );
    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
    ASSERT_DNS_QUERY_HOOK_NOT_CALLED();
}

/**
 * @brief ensures that the ip set in Setup is passed to the network with
 *        vReturnEthernetFrame : uxUDPOffset = ipUDP_PAYLOAD_OFFSET_IPv6
 */
void test_DNS_ParseDNSReply_answer_lmmnr_reply2( void )
{
    uint32_t ret;
    uint8_t udp_buffer[ 250 + ipUDP_PAYLOAD_OFFSET_IPv6 ] = { 0 };
    uint8_t * pucUDPPayloadBuffer = ( ( uint8_t * ) udp_buffer ) + ipUDP_PAYLOAD_OFFSET_IPv6;
    size_t uxBufferLength = 250;
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;
    NetworkEndPoint_t xEndPoint = { 0 };

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    pxNetworkBuffer.pucEthernetBuffer = udp_buffer;
    pxNetworkBuffer.xDataLength = uxBufferLength;

    char dns[ 64 ];
    memset( dns, 'a', 64 );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 2 );
    dns_header->usFlags = dnsDNS_PORT;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    beg += sizeof( uint32_t );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    uint8_t * pucNewBuffer = NULL;
    pucNewBuffer = &( pucUDPPayloadBuffer[ 0 ] );
    LLMNRAnswer_t * pxAnswer = ( LLMNRAnswer_t * ) &( pucNewBuffer[ 56 ] ); /* xOffset1 = 56 */

    xEndPoint.ipv4_settings.ulIPAddress = 11;

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );    /* usClass */
    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );
    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
    ASSERT_DNS_QUERY_HOOK_NOT_CALLED();
}

/**
 * @brief ensures that the ip set in Setup is passed to the network with
 *        vReturnEthernetFrame : uxUDPOffset != ipUDP_PAYLOAD_OFFSET_IPv4 || uxUDPOffset != ipUDP_PAYLOAD_OFFSET_IPv6
 */
void test_DNS_ParseDNSReply_answer_lmmnr_reply3( void )
{
    uint32_t ret = 0xDEADC0DE;
    uint8_t udp_buffer[ 250 + ipUDP_PAYLOAD_OFFSET_IPv4 ] = { 0 };
    uint8_t * pucUDPPayloadBuffer = ( ( uint8_t * ) udp_buffer ) + ipUDP_PAYLOAD_OFFSET_IPv4 - 1;
    size_t uxBufferLength = 250;
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;
    NetworkEndPoint_t xEndPoint = { 0 };

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    pxNetworkBuffer.pucEthernetBuffer = udp_buffer;
    pxNetworkBuffer.xDataLength = uxBufferLength;

    char dns[ 64 ];
    memset( dns, 'a', 64 );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 2 );
    dns_header->usFlags = dnsDNS_PORT;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    beg += sizeof( uint32_t );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    uint8_t * pucNewBuffer = NULL;
    pucNewBuffer = &( pucUDPPayloadBuffer[ 0 ] );
    LLMNRAnswer_t * pxAnswer = ( LLMNRAnswer_t * ) &( pucNewBuffer[ 56 ] ); /* xOffset1 = 56 */

    xEndPoint.ipv4_settings.ulIPAddress = 11;

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );    /* usClass */
    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );
    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );

    catch_assert( ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                                           uxBufferLength,
                                           &pxAddressInfo,
                                           xExpected,
                                           usPort,
                                           NULL ) );

    /* ret is not reassigned, because the function asserts. */
    TEST_ASSERT_EQUAL( 0xDEADC0DE, ret );
    ASSERT_DNS_QUERY_HOOK_NOT_CALLED();
}

/**
 * @brief ensures that the ip set in Setup is passed to the network with
 *        vReturnEthernetFrame : usType = dnsTYPE_AAAA_HOST
 */
void test_DNS_ParseDNSReply_answer_lmmnr_reply_diffUsType( void )
{
    uint32_t ret;
    uint8_t udp_buffer[ 250 + ipUDP_PAYLOAD_OFFSET_IPv4 ] = { 0 };
    uint8_t * pucUDPPayloadBuffer = ( ( uint8_t * ) udp_buffer ) + ipUDP_PAYLOAD_OFFSET_IPv4;
    size_t uxBufferLength = 250;
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;
    NetworkEndPoint_t xEndPoint = { 0 };

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    pxNetworkBuffer.pucEthernetBuffer = udp_buffer;
    pxNetworkBuffer.xDataLength = uxBufferLength;

    NetworkBufferDescriptor_t pxNewBuffer;
    pxNewBuffer.pucEthernetBuffer = udp_buffer;
    pxNewBuffer.xDataLength = uxBufferLength;

    char dns[ 64 ];
    memset( dns, 'a', 64 );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 2 );
    dns_header->usFlags = dnsDNS_PORT;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    beg += sizeof( uint32_t );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    uint8_t * pucNewBuffer = NULL;
    pucNewBuffer = &( pucUDPPayloadBuffer[ 0 ] );
    LLMNRAnswer_t * pxAnswer = ( LLMNRAnswer_t * ) &( pucNewBuffer[ 56 ] ); /* xOffset1 = 56 */

    xEndPoint.ipv4_settings.ulIPAddress = 11;

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_AAAA_HOST ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );       /* usClass */
    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );
    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
    ASSERT_DNS_QUERY_HOOK_NOT_CALLED();
}

/**
 * @brief ensures that the ip set in Setup is passed to the network with
 *        vReturnEthernetFrame : pxNetworkBuffer = NULL
 */
void test_DNS_ParseDNSReply_answer_lmmnr_reply_NullNetworkBuffer( void )
{
    uint32_t ret;
    uint8_t udp_buffer[ 250 + ipUDP_PAYLOAD_OFFSET_IPv4 ] = { 0 };
    uint8_t * pucUDPPayloadBuffer = ( ( uint8_t * ) udp_buffer ) + ipUDP_PAYLOAD_OFFSET_IPv4;
    size_t uxBufferLength = 250;
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;
    NetworkEndPoint_t xEndPoint = { 0 };

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    pxNetworkBuffer.pucEthernetBuffer = udp_buffer;
    pxNetworkBuffer.xDataLength = uxBufferLength;

    NetworkBufferDescriptor_t pxNewBuffer;
    pxNewBuffer.pucEthernetBuffer = udp_buffer;
    pxNewBuffer.xDataLength = uxBufferLength;

    char dns[ 64 ];
    memset( dns, 'a', 64 );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 2 );
    dns_header->usFlags = dnsDNS_PORT;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    beg += sizeof( uint32_t );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    uint8_t * pucNewBuffer = NULL;
    pucNewBuffer = &( pucUDPPayloadBuffer[ 0 ] );
    LLMNRAnswer_t * pxAnswer = ( LLMNRAnswer_t * ) &( pucNewBuffer[ 56 ] ); /* xOffset1 = 56 */

    xEndPoint.ipv4_settings.ulIPAddress = 11;

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_AAAA_HOST ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );       /* usClass */
    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( NULL );
    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
    ASSERT_DNS_QUERY_HOOK_NOT_CALLED();
}

/**
 * @brief ensures that the ip set in Setup is passed to the network with
 *        vReturnEthernetFrame : usType = 0
 */
void test_DNS_ParseDNSReply_answer_lmmnr_reply4( void )
{
    uint32_t ret;
    uint8_t udp_buffer[ 250 + ipUDP_PAYLOAD_OFFSET_IPv4 ] = { 0 };
    uint8_t * pucUDPPayloadBuffer = ( ( uint8_t * ) udp_buffer ) + ipUDP_PAYLOAD_OFFSET_IPv4;
    size_t uxBufferLength = 250;
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    pxNetworkBuffer.pucEthernetBuffer = udp_buffer;
    pxNetworkBuffer.xDataLength = uxBufferLength;

    NetworkBufferDescriptor_t pxNewBuffer;
    pxNewBuffer.pucEthernetBuffer = udp_buffer;
    pxNewBuffer.xDataLength = uxBufferLength;

    char dns[ 64 ];
    memset( dns, 'a', 64 );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 1 ); /* 0000000100000000 */
    dns_header->usAnswers = FreeRTOS_htons( 2 );   /* 0000001000000000 */
    dns_header->usFlags = dnsDNS_PORT;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    beg += sizeof( uint32_t );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    uint8_t * pucNewBuffer = NULL;
    pucNewBuffer = &( pucUDPPayloadBuffer[ ipUDP_PAYLOAD_OFFSET_IPv4 ] );
    LLMNRAnswer_t * pxAnswer = ( LLMNRAnswer_t * ) &( pucNewBuffer[ 56 ] ); /* xOffset1 = 56 */

    usChar2u16_ExpectAnyArgsAndReturn( 0 );                                 /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );                       /* usClass */
    hook_return = pdTRUE;

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
}

/**
 * @brief ensures that the ip set in Setup is passed to the network with
 *        vReturnEthernetFrame : usClass != dnsCLASS_IN
 */
void test_DNS_ParseDNSReply_answer_lmmnr_reply5( void )
{
    uint32_t ret;
    uint8_t udp_buffer[ 250 + ipUDP_PAYLOAD_OFFSET_IPv4 ] = { 0 };
    uint8_t * pucUDPPayloadBuffer = ( ( uint8_t * ) udp_buffer ) + ipUDP_PAYLOAD_OFFSET_IPv4;
    size_t uxBufferLength = 250;
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    pxNetworkBuffer.pucEthernetBuffer = udp_buffer;
    pxNetworkBuffer.xDataLength = uxBufferLength;

    NetworkBufferDescriptor_t pxNewBuffer;
    pxNewBuffer.pucEthernetBuffer = udp_buffer;
    pxNewBuffer.xDataLength = uxBufferLength;

    char dns[ 64 ];
    memset( dns, 'a', 64 );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 2 );
    dns_header->usFlags = dnsDNS_PORT;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    beg += sizeof( uint32_t );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    uint8_t * pucNewBuffer = NULL;
    pucNewBuffer = &( pucUDPPayloadBuffer[ ipUDP_PAYLOAD_OFFSET_IPv4 ] );
    LLMNRAnswer_t * pxAnswer = ( LLMNRAnswer_t * ) &( pucNewBuffer[ 56 ] ); /* xOffset1 = 56 */

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST );                    /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsNBNS_FLAGS_OPCODE_QUERY );        /* usClass */
    hook_return = pdTRUE;

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );


    TEST_ASSERT_EQUAL( pdFALSE, ret );
}

/**
 * @brief ensures that when the dns query hook returns pdFALSE, the ip is not
 *        set and no packet is sent over the network
 */
void test_DNS_ParseDNSReply_answer_lmmnr_reply_query_hook_false( void )
{
    uint32_t ret;
    uint8_t udp_buffer[ 250 + ipUDP_PAYLOAD_OFFSET_IPv4 ] = { 0 };
    uint8_t * pucUDPPayloadBuffer = ( ( uint8_t * ) udp_buffer ) + ipUDP_PAYLOAD_OFFSET_IPv4;
    struct freertos_addrinfo * pxAddressInfo;
    struct xNetworkEndPoint xEndPoint = { 0 };
    uint16_t usPort = 80;

    memset( pucUDPPayloadBuffer, 0x0, 250 );
    size_t uxBufferLength = 250;

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    pxNetworkBuffer.pucEthernetBuffer = udp_buffer;
    pxNetworkBuffer.xDataLength = uxBufferLength;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;

    NetworkBufferDescriptor_t pxNewBuffer;
    pxNewBuffer.pucEthernetBuffer = udp_buffer;
    pxNewBuffer.xDataLength = uxBufferLength;

    char dns[ 64 ];
    memset( dns, 'a', 64 );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 2 );
    dns_header->usFlags = dnsDNS_PORT;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    beg += sizeof( uint32_t );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );    /* usClass */
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );

    hook_return = pdFALSE;

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
    ASSERT_DNS_QUERY_HOOK_CALLED();
}

/**
 * @brief ensures that when the duplicated network buffer is null, no packet is
 *        sent over the network
 */
void test_DNS_ParseDNSReply_answer_lmmnr_reply_null_new_netbuffer( void )
{
    uint32_t ret;
    uint8_t udp_buffer[ 250 + ipUDP_PAYLOAD_OFFSET_IPv4 ] = { 0 };
    uint8_t * pucUDPPayloadBuffer = ( ( uint8_t * ) udp_buffer ) + ipUDP_PAYLOAD_OFFSET_IPv4;
    size_t uxBufferLength = 250;
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;
    NetworkEndPoint_t xEndPoint = { 0 };

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    xEndPoint.ipv4_settings.ulIPAddress = 0xABCD1234;
    pxNetworkBuffer.pucEthernetBuffer = udp_buffer;
    pxNetworkBuffer.xDataLength = uxBufferLength;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;

    NetworkBufferDescriptor_t pxNewBuffer;
    pxNewBuffer.pucEthernetBuffer = udp_buffer;
    pxNewBuffer.xDataLength = uxBufferLength;

    char dns[ 64 ];
    memset( dns, 'a', 64 );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 2 );
    dns_header->usFlags = dnsDNS_PORT;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    beg += sizeof( uint32_t );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );
    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );    /* usClass */
    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );
    pxDuplicateNetworkBufferWithDescriptor_ExpectAnyArgsAndReturn( NULL );

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
    ASSERT_DNS_QUERY_HOOK_CALLED();
}

/**
 * @brief ensures that when the duplicated network buffer is null, no packet is
 *        sent over the network
 */
void test_DNS_ParseDNSReply_answer_lmmnr_reply_null_new_netbuffer2( void )
{
    uint32_t ret;
    uint8_t udp_buffer[ 250 + ipUDP_PAYLOAD_OFFSET_IPv4 ] = { 0 };
    uint8_t * pucUDPPayloadBuffer = ( ( uint8_t * ) udp_buffer ) + ipUDP_PAYLOAD_OFFSET_IPv4;
    size_t uxBufferLength = 250;
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;
    NetworkEndPoint_t xEndPoint = { 0 };

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    xEndPoint.ipv4_settings.ulIPAddress = 0xABCD1234;
    pxNetworkBuffer.pucEthernetBuffer = udp_buffer;
    pxNetworkBuffer.xDataLength = uxBufferLength;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;

    NetworkBufferDescriptor_t pxNewBuffer;
    pxNewBuffer.pucEthernetBuffer = udp_buffer;
    pxNewBuffer.xDataLength = uxBufferLength;

    char dns[ 64 ];
    memset( dns, 'a', 64 );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 2 );
    dns_header->usFlags = dnsDNS_PORT;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    beg += sizeof( uint32_t );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );
    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_AAAA_HOST ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );       /* usClass */
    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );
    pxDuplicateNetworkBufferWithDescriptor_ExpectAnyArgsAndReturn( NULL );

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
    ASSERT_DNS_QUERY_HOOK_CALLED();
}

/**
 * @brief ensures that when the duplicated network buffer is valid, packet is
 *        sent over the network
 */
void test_DNS_ParseDNSReply_answer_lmmnr_reply_valid_new_netbuffer( void )
{
    uint32_t ret;
    uint8_t udp_buffer[ 250 + ipUDP_PAYLOAD_OFFSET_IPv4 ] = { 0 };
    uint8_t * pucUDPPayloadBuffer = ( ( uint8_t * ) udp_buffer ) + ipUDP_PAYLOAD_OFFSET_IPv4;
    size_t uxBufferLength = 250;
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;
    NetworkEndPoint_t xEndPoint = { 0 };

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    xEndPoint.ipv4_settings.ulIPAddress = 0xABCD1234;
    pxNetworkBuffer.pucEthernetBuffer = udp_buffer;
    pxNetworkBuffer.xDataLength = uxBufferLength;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;

    UDPPacket_t * pxUDPPacket;
    IPHeader_t * pxIPHeader;
    UDPHeader_t * pxUDPHeader;

    pxUDPPacket = ( ( UDPPacket_t * )
                    pxNetworkBuffer.pucEthernetBuffer );
    pxIPHeader = &pxUDPPacket->xIPHeader;
    pxIPHeader->ucVersionHeaderLength = 0x0;
    pxUDPHeader = &pxUDPPacket->xUDPHeader;
    IPPacket_t * xIPPacket = ( ( IPPacket_t * ) pxNetworkBuffer.pucEthernetBuffer );

    pxIPHeader->ulSourceIPAddress = 1234;

    NetworkBufferDescriptor_t pxNewBuffer;
    pxNewBuffer.pucEthernetBuffer = udp_buffer;
    pxNewBuffer.xDataLength = uxBufferLength;

    char dns[ 64 ];
    memset( dns, 'a', 64 );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 2 );
    dns_header->usFlags = dnsDNS_PORT;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    beg += sizeof( uint32_t );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );
    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );    /* usClass */
    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );
    pxDuplicateNetworkBufferWithDescriptor_ExpectAnyArgsAndReturn( &pxNetworkBuffer );

    usGenerateChecksum_ExpectAnyArgsAndReturn( 555 );
    usGenerateProtocolChecksum_ExpectAnyArgsAndReturn( 444 );
    vReturnEthernetFrame_Expect( &pxNetworkBuffer, pdFALSE );
    vReleaseNetworkBufferAndDescriptor_Expect( &pxNetworkBuffer );

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
    ASSERT_DNS_QUERY_HOOK_CALLED();
}

/**
 * @brief ensures that when the duplicated network buffer is valid, packet is
 *        sent over the network
 */
void test_DNS_ParseDNSReply_answer_lmmnr_reply_valid_new_netbuffer2( void )
{
    uint32_t ret;
    uint8_t udp_buffer[ 250 + ipUDP_PAYLOAD_OFFSET_IPv4 ] = { 0 };
    uint8_t * pucUDPPayloadBuffer = ( ( uint8_t * ) udp_buffer ) + ipUDP_PAYLOAD_OFFSET_IPv4;
    size_t uxBufferLength = 250;
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;
    NetworkEndPoint_t xEndPoint = { 0 };

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    xEndPoint.ipv4_settings.ulIPAddress = 0xABCD1234;
    pxNetworkBuffer.pucEthernetBuffer = udp_buffer;
    pxNetworkBuffer.xDataLength = uxBufferLength;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;

    UDPPacket_t * pxUDPPacket;
    IPHeader_t * pxIPHeader;
    UDPHeader_t * pxUDPHeader;

    pxUDPPacket = ( ( UDPPacket_t * )
                    pxNetworkBuffer.pucEthernetBuffer );
    pxIPHeader = &pxUDPPacket->xIPHeader;
    pxIPHeader->ucVersionHeaderLength = 0x0;
    pxUDPHeader = &pxUDPPacket->xUDPHeader;
    IPPacket_t * xIPPacket = ( ( IPPacket_t * ) pxNetworkBuffer.pucEthernetBuffer );

    pxIPHeader->ulSourceIPAddress = 1234;

    NetworkBufferDescriptor_t pxNewBuffer;
    pxNewBuffer.pucEthernetBuffer = udp_buffer;
    pxNewBuffer.xDataLength = uxBufferLength;

    char dns[ 64 ];
    memset( dns, 'a', 64 );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 2 );
    dns_header->usFlags = dnsDNS_PORT;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    beg += sizeof( uint32_t );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );
    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_AAAA_HOST ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );       /* usClass */
    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );
    pxDuplicateNetworkBufferWithDescriptor_ExpectAnyArgsAndReturn( &pxNetworkBuffer );

    usGenerateChecksum_ExpectAnyArgsAndReturn( 555 );
    usGenerateProtocolChecksum_ExpectAnyArgsAndReturn( 444 );
    vReturnEthernetFrame_Expect( &pxNetworkBuffer, pdFALSE );
    vReleaseNetworkBufferAndDescriptor_Expect( &pxNetworkBuffer );

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
    ASSERT_DNS_QUERY_HOOK_CALLED();
}

/**
 * @brief ensures that when the duplicated network buffer is valid, packet is
 *        sent over the network, buffer allocation 1 scheme is used
 */
void test_DNS_ParseDNSReply_answer_lmmnr_reply_valid_new_netbuffer3( void )
{
    uint32_t ret;
    uint8_t udp_buffer[ 250 + ipUDP_PAYLOAD_OFFSET_IPv4 ] = { 0 };
    uint8_t * pucUDPPayloadBuffer = ( ( uint8_t * ) udp_buffer ) + ipUDP_PAYLOAD_OFFSET_IPv4;
    size_t uxBufferLength = 250;
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;
    NetworkEndPoint_t xEndPoint = { 0 };

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    xEndPoint.ipv4_settings.ulIPAddress = 0xABCD1234;
    pxNetworkBuffer.pucEthernetBuffer = udp_buffer;
    pxNetworkBuffer.xDataLength = uxBufferLength;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;

    UDPPacket_t * pxUDPPacket;
    IPHeader_t * pxIPHeader;
    UDPHeader_t * pxUDPHeader;

    pxUDPPacket = ( ( UDPPacket_t * )
                    pxNetworkBuffer.pucEthernetBuffer );
    pxIPHeader = &pxUDPPacket->xIPHeader;
    pxIPHeader->ucVersionHeaderLength = 0x0;
    pxUDPHeader = &pxUDPPacket->xUDPHeader;
    IPPacket_t * xIPPacket = ( ( IPPacket_t * ) pxNetworkBuffer.pucEthernetBuffer );

    pxIPHeader->ulSourceIPAddress = 1234;

    NetworkBufferDescriptor_t pxNewBuffer;
    pxNewBuffer.pucEthernetBuffer = udp_buffer;
    pxNewBuffer.xDataLength = uxBufferLength;

    char dns[ 64 ];
    memset( dns, 'a', 64 );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 2 );
    dns_header->usFlags = dnsDNS_PORT;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    beg += sizeof( uint32_t );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );
    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_AAAA_HOST ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );       /* usClass */
    hook_return = pdTRUE;
    xBufferAllocFixedSize = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );

    usGenerateChecksum_ExpectAnyArgsAndReturn( 555 );
    usGenerateProtocolChecksum_ExpectAnyArgsAndReturn( 444 );
    vReturnEthernetFrame_Expect( &pxNetworkBuffer, pdFALSE );

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
    ASSERT_DNS_QUERY_HOOK_CALLED();
}

/**
 * @brief ensures that when the re-use network buffer is reused when xBufferAllocFixedSize
 *        is set, then packet is sent over the network.
 */
void test_DNS_ParseDNSReply_answer_lmmnr_reply_valid_fixed_buffer( void )
{
    uint32_t ret;
    uint8_t udp_buffer[ ipconfigNETWORK_MTU + ipSIZE_OF_ETH_HEADER ] = { 0 };
    uint8_t * pucUDPPayloadBuffer = ( ( uint8_t * ) udp_buffer ) + ipUDP_PAYLOAD_OFFSET_IPv4;
    size_t uxBufferLength = 250;
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;
    NetworkEndPoint_t xEndPoint = { 0 };

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );

    xBufferAllocFixedSize = pdTRUE;

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    xEndPoint.ipv4_settings.ulIPAddress = 0xABCD1234;
    pxNetworkBuffer.pucEthernetBuffer = udp_buffer;
    pxNetworkBuffer.xDataLength = uxBufferLength;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;

    UDPPacket_t * pxUDPPacket;
    IPHeader_t * pxIPHeader;
    UDPHeader_t * pxUDPHeader;

    pxUDPPacket = ( ( UDPPacket_t * )
                    pxNetworkBuffer.pucEthernetBuffer );
    pxIPHeader = &pxUDPPacket->xIPHeader;
    pxIPHeader->ucVersionHeaderLength = 0x0;
    pxUDPHeader = &pxUDPPacket->xUDPHeader;
    IPPacket_t * xIPPacket = ( ( IPPacket_t * ) pxNetworkBuffer.pucEthernetBuffer );

    pxIPHeader->ulSourceIPAddress = 1234;

    NetworkBufferDescriptor_t pxNewBuffer;
    pxNewBuffer.pucEthernetBuffer = udp_buffer;
    pxNewBuffer.xDataLength = uxBufferLength;

    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 2 );
    dns_header->usFlags = dnsDNS_PORT;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    beg += sizeof( uint32_t );

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    pucUDPPayloadBuffer[ beg ] = 38;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38;

    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );
    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_AAAA_HOST ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );       /* usClass */
    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );

    usGenerateChecksum_ExpectAnyArgsAndReturn( 555 );
    usGenerateProtocolChecksum_ExpectAnyArgsAndReturn( 444 );
    vReturnEthernetFrame_Expect( &pxNetworkBuffer, pdFALSE );

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
    ASSERT_DNS_QUERY_HOOK_CALLED();
}

/**
 * @brief ensures that when the re-use network buffer is reused when xBufferAllocFixedSize
 *        is set, but packet is not sent over the network due to buffer overflow.
 */
void test_DNS_ParseDNSReply_answer_lmmnr_reply_fixed_buffer_full_content( void )
{
    uint32_t ret;
    uint8_t udp_buffer[ ipconfigNETWORK_MTU + ipSIZE_OF_ETH_HEADER ] = { 0 };
    uint8_t * pucUDPPayloadBuffer = ( ( uint8_t * ) udp_buffer ) + ipUDP_PAYLOAD_OFFSET_IPv4;
    /* Maximum UDP payload length is 1500 + 14 - 42 = 1472. */
    size_t uxBufferLength = ipconfigNETWORK_MTU + ipSIZE_OF_ETH_HEADER - ipUDP_PAYLOAD_OFFSET_IPv4;
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = 80;
    NetworkEndPoint_t xEndPoint = { 0 };
    int i;

    memset( pucUDPPayloadBuffer, 0x00, uxBufferLength );

    xBufferAllocFixedSize = pdTRUE;

    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    xEndPoint.ipv4_settings.ulIPAddress = 0xABCD1234;
    pxNetworkBuffer.pucEthernetBuffer = udp_buffer;
    pxNetworkBuffer.xDataLength = uxBufferLength;
    pxNetworkBuffer.pxEndPoint = &xEndPoint;

    UDPPacket_t * pxUDPPacket;
    IPHeader_t * pxIPHeader;
    UDPHeader_t * pxUDPHeader;

    pxUDPPacket = ( ( UDPPacket_t * )
                    pxNetworkBuffer.pucEthernetBuffer );
    pxIPHeader = &pxUDPPacket->xIPHeader;
    pxIPHeader->ucVersionHeaderLength = 0x0;
    pxUDPHeader = &pxUDPPacket->xUDPHeader;
    IPPacket_t * xIPPacket = ( ( IPPacket_t * ) pxNetworkBuffer.pucEthernetBuffer );

    pxIPHeader->ulSourceIPAddress = 1234;

    NetworkBufferDescriptor_t pxNewBuffer;
    pxNewBuffer.pucEthernetBuffer = udp_buffer;
    pxNewBuffer.xDataLength = uxBufferLength;

    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t );

    DNSMessage_t * dns_header;

    dns_header = ( DNSMessage_t * ) pucUDPPayloadBuffer;

    dns_header->usQuestions = FreeRTOS_htons( 6 );
    dns_header->usAnswers = FreeRTOS_htons( 0 );
    dns_header->usFlags = dnsDNS_PORT;

    /* First 5 queries have maximum length. */

    /* DNS name field format requirements:
     * - First two bits must be zero to indicate real length
     * - Maximum length of a single label is 63 bytes (due to first two bits requirement)
     * - Total DNS name is set to 254 bytes to match ipconfigDNS_CACHE_NAME_LENGTH
     *
     * Format breakdown:
     * [label1].[label2].[label3].[label4][\0]
     * where:
     * - label1, label2, label3: 63 bytes each
     * - label4: 61 bytes
     * - Total: 63 + 63 + 63 + 61 + 4 (length) + 1 (null terminator) = 255 bytes
     */
    for( i = 0; i < 5; i++ )
    {
        pucUDPPayloadBuffer[ beg ] = 63;
        beg++;
        strcpy( pucUDPPayloadBuffer + beg,
                "FreeRTOSFreeRTOSFree" /* 20 */
                "FreeRTOSFreeRTOSFree" /* 40 */
                "FreeRTOSFreeRTOSFree" /* 60 */
                "Fre" );               /* 63 */
        beg += 63;
        pucUDPPayloadBuffer[ beg ] = 63;
        beg++;
        strcpy( pucUDPPayloadBuffer + beg,
                "FreeRTOSFreeRTOSFree" /* 20 */
                "FreeRTOSFreeRTOSFree" /* 40 */
                "FreeRTOSFreeRTOSFree" /* 60 */
                "Fre" );               /* 63 */
        beg += 63;
        pucUDPPayloadBuffer[ beg ] = 63;
        beg++;
        strcpy( pucUDPPayloadBuffer + beg,
                "FreeRTOSFreeRTOSFree" /* 20 */
                "FreeRTOSFreeRTOSFree" /* 40 */
                "FreeRTOSFreeRTOSFree" /* 60 */
                "Fre" );               /* 63 */
        beg += 63;
        pucUDPPayloadBuffer[ beg ] = 61;
        beg++;
        strcpy( pucUDPPayloadBuffer + beg,
                "FreeRTOSFreeRTOSFree" /* 20 */
                "FreeRTOSFreeRTOSFree" /* 40 */
                "FreeRTOSFreeRTOSFree" /* 60 */
                "F" );                 /* 61 */
        beg += 61;
        pucUDPPayloadBuffer[ beg++ ] = '\0';

        /* Skip query's type and class. */
        beg += sizeof( uint32_t );
    }

    /* Memory layout of DNS message till here:
     * - Header:        12 bytes
     * - Query section: (255 + 4) * 5 bytes = 1295 bytes
     * - Total used:    1307 bytes
     *
     * Available space in UDP payload:
     * - Total UDP payload: 1472 bytes
     * - Used space:        1307 bytes
     * - Remaining space:   165 bytes
     */

    /* Last query to fill the remaining 165 bytes. Reserve 4 bytes for type and class fields.
     *
     * Format breakdown:
     * [label1].[label2].[label3][\0]
     * where:
     * - label1, label2: 63 bytes each
     * - label3: 31 bytes
     * - Total: 63 + 63 + 31 + 3 (length) + 1 (null terminator) = 161 bytes */
    pucUDPPayloadBuffer[ beg ] = 63;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg,
            "FreeRTOSFreeRTOSFree" /* 20 */
            "FreeRTOSFreeRTOSFree" /* 40 */
            "FreeRTOSFreeRTOSFree" /* 60 */
            "Fre" );               /* 63 */
    beg += 63;
    pucUDPPayloadBuffer[ beg ] = 63;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg,
            "FreeRTOSFreeRTOSFree" /* 20 */
            "FreeRTOSFreeRTOSFree" /* 40 */
            "FreeRTOSFreeRTOSFree" /* 60 */
            "Fre" );               /* 63 */
    beg += 63;
    pucUDPPayloadBuffer[ beg ] = 31;
    beg++;
    strcpy( pucUDPPayloadBuffer + beg,
            "FreeRTOSFreeRTOSFree" /* 20 */
            "FreeRTOSFre" );       /* 31 */
    beg += 31;
    pucUDPPayloadBuffer[ beg++ ] = '\0';

    /* Skip query's type and class. */
    beg += sizeof( uint32_t );

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_AAAA_HOST ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );       /* usClass */
    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_AAAA_HOST ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );       /* usClass */
    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_AAAA_HOST ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );       /* usClass */
    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_AAAA_HOST ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );       /* usClass */
    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_AAAA_HOST ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );       /* usClass */
    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_AAAA_HOST ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsCLASS_IN );       /* usClass */
    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );
    hook_return = pdTRUE;
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &pxNetworkBuffer );

    ret = DNS_ParseDNSReply( pucUDPPayloadBuffer,
                             uxBufferLength,
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
    ASSERT_DNS_QUERY_HOOK_CALLED();
}

/**
 * @brief ensures that when usAnswers exceeds what the remaining buffer can
 *        physically contain (malformed ANCOUNT), parseDNSAnswer returns 0
 *        without processing any records.
 */
void test_parseDNSAnswer_malformed_ancount_exceeds_buffer( void )
{
    uint32_t ret;
    DNSMessage_t pxDNSMessageHeader;
    uint8_t pucByte[ 30 ];
    size_t uxBytesRead = 0;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo = NULL;

    memset( pucByte, 0x00, sizeof( pucByte ) );

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;

    /* Set remaining bytes to a small value so the sanity check triggers.
     * sizeof(DNSAnswerRecord_t) + 1 + 2 = 13, so 10 / 13 = 0.
     * usAnswers = 2 > 0 triggers the early exit. */
    xSet.uxSourceBytesRemaining = 10;
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.usAnswers = 2;

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    TEST_ASSERT_EQUAL( 0U, ret );
    TEST_ASSERT_EQUAL( 0, uxBytesRead );
}

/**
 * @brief An A record owned by another name is skipped, not reported or cached,
 *        and the rest of the response is still parsed.
 */
void test_parseDNSAnswer_answer_name_mismatch_record_skipped( void )
{
    uint32_t ret;
    DNSMessage_t pxDNSMessageHeader;
    uint8_t pucByte[ 64 ];
    size_t uxBytesRead = 0;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo = NULL;
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    const uint32_t ulAttackerAddress = 0x0100007FU;

    memset( pucByte, 0x00, sizeof( pucByte ) );

    ( void ) strcpy( xSet.pcName, "aaa" );

    /* Craft an inline (uncompressed) answer name of a single label "bbb",
     * terminated by a zero length octet: 0x03 'b' 'b' 'b' 0x00. This decodes
     * to "bbb", which does not match the queried "aaa". */
    pucByte[ 0 ] = 0x03;
    pucByte[ 1 ] = 'b';
    pucByte[ 2 ] = 'b';
    pucByte[ 3 ] = 'b';
    pucByte[ 4 ] = 0x00;

    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 5 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    memcpy( ( ( uint8_t * ) pxDNSAnswerRecord ) + sizeof( DNSAnswerRecord_t ),
            &ulAttackerAddress,
            sizeof( ulAttackerAddress ) );

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.pucUDPPayloadBuffer = pucByte;
    xSet.uxBufferLength = sizeof( pucByte );
    xSet.uxSourceBytesRemaining = sizeof( pucByte );
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.usAnswers = 1;

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */

    /* No storage expectations are registered, so CMock fails if it is stored. */
    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    TEST_ASSERT_EQUAL( 0U, ret );
    TEST_ASSERT_NULL( pxAddressInfo );
}

/**
 * @brief A CNAME-chained reply resolves: the A record after the CNAME is owned
 *        by the alias target, not the queried name, and is still accepted.
 */
void test_parseDNSAnswer_cname_chain_accepted( void )
{
    uint32_t ret;
    DNSMessage_t pxDNSMessageHeader;
    uint8_t pucByte[ 128 ];
    size_t uxBytesRead = 0;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo = NULL, * pxAddressInfo_2 = NULL;
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    IPv46_Address_t xIPAddress;
    const uint32_t ulTestAddress = 0x0A0A0A0AU;
    size_t uxIndex = 0U;

    xIPAddress.xIPAddress.ulIP_IPv4 = ulTestAddress;
    xIPAddress.xIs_IPv6 = pdFALSE;

    memset( pucByte, 0x00, sizeof( pucByte ) );

    ( void ) strcpy( xSet.pcName, "aaa" );

    /* Record 1: "aaa" CNAME "bbb". */
    pucByte[ uxIndex++ ] = 0x03;
    pucByte[ uxIndex++ ] = 'a';
    pucByte[ uxIndex++ ] = 'a';
    pucByte[ uxIndex++ ] = 'a';
    pucByte[ uxIndex++ ] = 0x00;

    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + uxIndex );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( 5 );
    uxIndex += sizeof( DNSAnswerRecord_t );

    pucByte[ uxIndex++ ] = 0x03;
    pucByte[ uxIndex++ ] = 'b';
    pucByte[ uxIndex++ ] = 'b';
    pucByte[ uxIndex++ ] = 'b';
    pucByte[ uxIndex++ ] = 0x00;

    /* Record 2: "bbb" A 10.10.10.10 - owned by the alias target. */
    pucByte[ uxIndex++ ] = 0x03;
    pucByte[ uxIndex++ ] = 'b';
    pucByte[ uxIndex++ ] = 'b';
    pucByte[ uxIndex++ ] = 'b';
    pucByte[ uxIndex++ ] = 0x00;

    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + uxIndex );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    memcpy( ( ( uint8_t * ) pxDNSAnswerRecord ) + sizeof( DNSAnswerRecord_t ),
            &ulTestAddress,
            sizeof( ulTestAddress ) );

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.pucUDPPayloadBuffer = pucByte;
    xSet.uxBufferLength = sizeof( pucByte );
    xSet.uxSourceBytesRemaining = sizeof( pucByte );
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.ppxLastAddress = &pxAddressInfo_2;
    xSet.usAnswers = 2;

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_CNAME_HOST ); /* record 1 usType */
    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST );     /* record 2 usType */
    pxNew_AddrInfo_ExpectAnyArgsAndReturn( NULL );
    xDNSDoCallback_ExpectAnyArgsAndReturn( NULL );
    FreeRTOS_dns_update_ExpectAnyArgsAndReturn( pdTRUE );
    FreeRTOS_dns_update_ReturnThruPtr_pxIP( &xIPAddress );
    FreeRTOS_inet_ntop_ExpectAnyArgsAndReturn( NULL );

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    TEST_ASSERT_EQUAL( ulTestAddress, ret );
}

/**
 * @brief An answer name that points at another compression pointer decodes to
 *        nothing, and must not be treated as matching the queried name.
 */
void test_parseDNSAnswer_answer_name_pointer_to_pointer_skipped( void )
{
    uint32_t ret;
    DNSMessage_t pxDNSMessageHeader;
    uint8_t pucByte[ 64 ];
    size_t uxBytesRead = 0;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo = NULL;
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    const uint32_t ulAttackerAddress = 0x0100007FU;

    memset( pucByte, 0x00, sizeof( pucByte ) );

    ( void ) strcpy( xSet.pcName, "aaa" );

    /* A pointer to offset 32, where another pointer sits. */
    pucByte[ 0 ] = dnsNAME_IS_OFFSET;
    pucByte[ 1 ] = 32;
    pucByte[ 32 ] = dnsNAME_IS_OFFSET;
    pucByte[ 33 ] = 32;

    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 2 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    memcpy( ( ( uint8_t * ) pxDNSAnswerRecord ) + sizeof( DNSAnswerRecord_t ),
            &ulAttackerAddress,
            sizeof( ulAttackerAddress ) );

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.pucUDPPayloadBuffer = pucByte;
    xSet.uxBufferLength = sizeof( pucByte );
    xSet.uxSourceBytesRemaining = sizeof( pucByte );
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.usAnswers = 1;

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */

    /* No storage expectations are registered, so CMock fails if it is stored. */
    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    TEST_ASSERT_EQUAL( 0U, ret );
    TEST_ASSERT_NULL( pxAddressInfo );
}

/**
 * @brief An owner name encoded as a label followed by a compression pointer is
 *        decoded and accepted.
 */
void test_parseDNSAnswer_answer_name_label_then_pointer_match( void )
{
    uint32_t ret;
    DNSMessage_t pxDNSMessageHeader;
    uint8_t pucByte[ 64 ];
    size_t uxBytesRead = 0;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo = NULL, * pxAddressInfo_2 = NULL;
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    IPv46_Address_t xIPAddress;
    const uint32_t ulTestAddress = 0x0A0A0A0AU;

    xIPAddress.xIPAddress.ulIP_IPv4 = ulTestAddress;
    xIPAddress.xIs_IPv6 = pdFALSE;

    memset( pucByte, 0x00, sizeof( pucByte ) );

    ( void ) strcpy( xSet.pcName, "www.aaa" );

    /* Label "www" plus a pointer to "aaa" at offset 40 decodes to "www.aaa". */
    pucByte[ 0 ] = 0x03;
    pucByte[ 1 ] = 'w';
    pucByte[ 2 ] = 'w';
    pucByte[ 3 ] = 'w';
    pucByte[ 4 ] = dnsNAME_IS_OFFSET;
    pucByte[ 5 ] = 40;

    pucByte[ 40 ] = 0x03;
    pucByte[ 41 ] = 'a';
    pucByte[ 42 ] = 'a';
    pucByte[ 43 ] = 'a';
    pucByte[ 44 ] = 0x00;

    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 6 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    memcpy( ( ( uint8_t * ) pxDNSAnswerRecord ) + sizeof( DNSAnswerRecord_t ),
            &ulTestAddress,
            sizeof( ulTestAddress ) );

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.pucUDPPayloadBuffer = pucByte;
    xSet.uxBufferLength = sizeof( pucByte );
    xSet.uxSourceBytesRemaining = sizeof( pucByte );
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.ppxLastAddress = &pxAddressInfo_2;
    xSet.usAnswers = 1;

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */
    pxNew_AddrInfo_ExpectAnyArgsAndReturn( NULL );
    xDNSDoCallback_ExpectAnyArgsAndReturn( NULL );
    FreeRTOS_dns_update_ExpectAnyArgsAndReturn( pdTRUE );
    FreeRTOS_dns_update_ReturnThruPtr_pxIP( &xIPAddress );
    FreeRTOS_inet_ntop_ExpectAnyArgsAndReturn( NULL );

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    TEST_ASSERT_EQUAL( ulTestAddress, ret );
}

/**
 * @brief A reply whose answer-record owner name matches the queried name
 *        passes the answer-name validation (it is not rejected on name
 *        grounds). The record type is left unset so no address is stored;
 *        the point is that name validation does not reject a matching name.
 */
void test_parseDNSAnswer_answer_name_match_not_rejected_on_name( void )
{
    uint32_t ret;
    DNSMessage_t pxDNSMessageHeader;
    uint8_t pucByte[ 64 ];
    size_t uxBytesRead = 0;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo = NULL;

    memset( pucByte, 0x00, sizeof( pucByte ) );

    /* The device asked for "bbb", and the answer names "bbb" too. */
    ( void ) strcpy( xSet.pcName, "bbb" );
    pucByte[ 0 ] = 0x03;
    pucByte[ 1 ] = 'b';
    pucByte[ 2 ] = 'b';
    pucByte[ 3 ] = 'b';
    pucByte[ 4 ] = 0x00;

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.pucUDPPayloadBuffer = pucByte;
    xSet.uxBufferLength = sizeof( pucByte );
    xSet.uxSourceBytesRemaining = sizeof( pucByte );
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.usAnswers = 1;

    /* Name matches, so the record is processed: the type field is read via
     * usChar2u16. Return an unrecognised type so no address is stored. */
    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_ANY_HOST ); /* usType */

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    /* The name matched, so the record was processed (not rejected as a name
     * mismatch); with an unrecognised type no address is stored and bytes are
     * consumed past the name + record header. */
    TEST_ASSERT_NOT_EQUAL( 0, uxBytesRead );
}

/**
 * @brief An answer record whose owner name is a DNS compression pointer
 *        (RFC 1035 s4.1.4) back to the queried name is resolved by
 *        prvReadAnswerName and validated successfully. Exercises the
 *        compression-pointer branch of prvReadAnswerName.
 */
void test_parseDNSAnswer_answer_name_compression_pointer_match( void )
{
    uint32_t ret;
    DNSMessage_t pxDNSMessageHeader;
    uint8_t pucByte[ 64 ];
    size_t uxBytesRead = 0;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo = NULL;

    memset( pucByte, 0x00, sizeof( pucByte ) );

    ( void ) strcpy( xSet.pcName, "aaa" );

    /* At offset 20, store the inline name the pointer resolves to:
     * 0x03 'a' 'a' 'a' 0x00 -> "aaa". */
    pucByte[ 20 ] = 0x03;
    pucByte[ 21 ] = 'a';
    pucByte[ 22 ] = 'a';
    pucByte[ 23 ] = 'a';
    pucByte[ 24 ] = 0x00;

    /* The answer record's owner name is a compression pointer to offset 20:
     * high byte 0xC0 (dnsNAME_IS_OFFSET) with the 14-bit offset = 20. */
    pucByte[ 0 ] = 0xC0;
    pucByte[ 1 ] = 20;

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.pucUDPPayloadBuffer = pucByte;
    xSet.uxBufferLength = sizeof( pucByte );
    xSet.uxSourceBytesRemaining = sizeof( pucByte );
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.usAnswers = 1;

    /* Name matches via the compression pointer, so the record is processed:
     * the type field is read via usChar2u16. Return an unrecognised type so
     * no address is stored. */
    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_ANY_HOST ); /* usType */

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    /* The compressed name resolved to the queried name and validated, so the
     * record was not rejected on name grounds and bytes were consumed. */
    TEST_ASSERT_NOT_EQUAL( 0, uxBytesRead );
}

/**
 * @brief An answer record whose owner name is a compression pointer to an
 *        offset outside the message cannot be decoded, so the record is skipped.
 */
void test_parseDNSAnswer_answer_name_compression_pointer_out_of_bounds( void )
{
    uint32_t ret;
    DNSMessage_t pxDNSMessageHeader;
    uint8_t pucByte[ 64 ];
    size_t uxBytesRead = 0;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo = NULL;

    memset( pucByte, 0x00, sizeof( pucByte ) );

    ( void ) strcpy( xSet.pcName, "aaa" );

    /* Compression pointer to offset 200, which is >= the 64-byte buffer. */
    pucByte[ 0 ] = 0xC0;
    pucByte[ 1 ] = 200;

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.pucUDPPayloadBuffer = pucByte;
    xSet.uxBufferLength = sizeof( pucByte );
    xSet.uxSourceBytesRemaining = sizeof( pucByte );
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.usAnswers = 1;

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    /* No address was accepted, but the rest of the reply was still parsed. */
    TEST_ASSERT_EQUAL( 0, ret );
    TEST_ASSERT_NULL( pxAddressInfo );
}

/**
 * @brief An answer record whose owner name points at a malformed name - a label
 *        longer than the bytes that remain - cannot be decoded, so it is skipped.
 */
void test_parseDNSAnswer_answer_name_compression_pointer_bad_target( void )
{
    uint32_t ret;
    DNSMessage_t pxDNSMessageHeader;
    uint8_t pucByte[ 64 ];
    size_t uxBytesRead = 0;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo = NULL;

    memset( pucByte, 0x00, sizeof( pucByte ) );

    ( void ) strcpy( xSet.pcName, "aaa" );

    /* At offset 62 (near the end of the 64-byte buffer), a label claiming 40
     * bytes - far more than the 2 bytes that remain - so DNS_ReadNameField
     * fails to decode it. */
    pucByte[ 62 ] = 40;
    pucByte[ 63 ] = 'a';

    /* Compression pointer to offset 62. */
    pucByte[ 0 ] = 0xC0;
    pucByte[ 1 ] = 62;

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.pucUDPPayloadBuffer = pucByte;
    xSet.uxBufferLength = sizeof( pucByte );
    xSet.uxSourceBytesRemaining = sizeof( pucByte );
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.usAnswers = 1;

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    /* No address was accepted, but the rest of the reply was still parsed. */
    TEST_ASSERT_EQUAL( 0, ret );
    TEST_ASSERT_NULL( pxAddressInfo );
}

/**
 * @brief An answer record with an inline owner name that is malformed (a label
 *        longer than the remaining bytes). prvReadAnswerName's inline decode
 *        fails and the record is rejected. Exercises the inline-decode-failure
 *        branch.
 */
void test_parseDNSAnswer_answer_name_inline_malformed( void )
{
    uint32_t ret;
    DNSMessage_t pxDNSMessageHeader;
    uint8_t pucByte[ 8 ];
    size_t uxBytesRead = 0;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo = NULL;

    memset( pucByte, 0x00, sizeof( pucByte ) );

    ( void ) strcpy( xSet.pcName, "aaa" );

    /* Inline name claiming a 40-byte label with only a few bytes available. */
    pucByte[ 0 ] = 40;
    pucByte[ 1 ] = 'a';

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.pucUDPPayloadBuffer = pucByte;
    xSet.uxBufferLength = sizeof( pucByte );
    xSet.uxSourceBytesRemaining = sizeof( pucByte );
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.usAnswers = 1;

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    /* Malformed inline name -> rejected. */
    TEST_ASSERT_EQUAL( 0, ret );
    TEST_ASSERT_EQUAL( 0, uxBytesRead );
}

/**
 * @brief A matching answer name is processed with a NULL uxBytesRead pointer;
 *        the byte count is simply not accumulated. Exercises the
 *        uxBytesRead == NULL branch.
 */
void test_parseDNSAnswer_matching_name_null_bytesread( void )
{
    uint32_t ret;
    DNSMessage_t pxDNSMessageHeader;
    uint8_t pucByte[ 64 ];
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo = NULL;

    memset( pucByte, 0x00, sizeof( pucByte ) );

    ( void ) strcpy( xSet.pcName, "bbb" );
    pucByte[ 0 ] = 0x03;
    pucByte[ 1 ] = 'b';
    pucByte[ 2 ] = 'b';
    pucByte[ 3 ] = 'b';
    pucByte[ 4 ] = 0x00;

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.pucUDPPayloadBuffer = pucByte;
    xSet.uxBufferLength = sizeof( pucByte );
    xSet.uxSourceBytesRemaining = sizeof( pucByte );
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.usAnswers = 1;

    /* Unrecognised type so no address is stored; NULL uxBytesRead pointer. */
    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_ANY_HOST ); /* usType */

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, NULL );

    /* Processed without storing; the NULL byte-count pointer is tolerated. */
    TEST_ASSERT_EQUAL( 0, ret );
}

/**
 * @brief ensures that when the number of answers is zero no packet is sent over
 *        the network
 */
void test_parseDNSAnswer_no_answers( void )
{
    BaseType_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 300;
    size_t uxBytesRead = 0;
    char pcName[ 300 ];
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo;

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.xDoStore = pdFALSE;
    memset( pucByte, 0x00, uxsourceBytesRemaining );

    pxDNSMessageHeader.usAnswers = 0;

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );
    TEST_ASSERT_FALSE( ret );
    TEST_ASSERT_EQUAL( 0, uxBytesRead );
}

/**
 * @brief ensures that when the total bytes is zero no packet is sent over
 *        the network
 */
void test_parseDNSAnswer_null_bytes( void )
{
    BaseType_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 300;
    size_t uxBytesRead = 0;
    char pcName[ 300 ];
    ParseSet_t xSet = { 0 };
    IPv46_Address_t ip_address;

    ip_address.xIPAddress.ulIP_IPv4 = 1234;
    ip_address.xIs_IPv6 = pdFALSE;
    struct freertos_addrinfo * pxAddressInfo, * pxAddressInfo_2;

    DNSAnswerRecord_t * pxDNSAnswerRecord;

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.ppxLastAddress = &pxAddressInfo_2;
    memset( pucByte, 0x00, uxsourceBytesRemaining );

    pucByte[ 0 ] = 38;
    strcpy( pucByte + 1, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );

    /* xSet.pcName is left empty, so the answer's owner name does not match the
     * queried name and the record is skipped rather than stored. */
    usChar2u16_IgnoreAndReturn( dnsTYPE_A_HOST );

    pxDNSMessageHeader.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;
    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 40 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    pxDNSAnswerRecord->usType = ( dnsTYPE_A_HOST );
    pxDNSMessageHeader.usAnswers = 1;

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, NULL );
    TEST_ASSERT_FALSE( ret );
    TEST_ASSERT_EQUAL( 0, uxBytesRead );
}

/**
 * @brief ensures that when more records are stored than allowed by
 * ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY true is returned
 */
void test_parseDNSAnswer_recordstored_gt_count( void )
{
    BaseType_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 300;
    size_t uxBytesRead = 0;
    char pcName[ 300 ];
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    IPv46_Address_t ip_address;
    const uint32_t ulTestAddress = 0xABCD1234;

    ip_address.xIPAddress.ulIP_IPv4 = 1234;
    ip_address.xIs_IPv6 = pdFALSE;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo = NULL, * pxAddressInfo_2;

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.ppxLastAddress = &pxAddressInfo_2;
    xSet.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;
    memset( pucByte, 0x00, uxsourceBytesRemaining );


    pucByte[ 0 ] = 38;
    strcpy( pucByte + 1, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    strcpy( xSet.pcName, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );

    pxDNSMessageHeader.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;
    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 40 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    pxDNSAnswerRecord->usType = ( dnsTYPE_A_HOST );

    memcpy( ( ( uint8_t * ) pxDNSAnswerRecord ) + sizeof( DNSAnswerRecord_t ), &ulTestAddress, sizeof( ulTestAddress ) );

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */
    pxNew_AddrInfo_ExpectAnyArgsAndReturn( pxAddressInfo );
    xDNSDoCallback_ExpectAnyArgsAndReturn( NULL );
    FreeRTOS_dns_update_ExpectAnyArgsAndReturn( pdTRUE );
    FreeRTOS_dns_update_ReturnThruPtr_pxIP( &ip_address );
    FreeRTOS_inet_ntop_ExpectAnyArgsAndReturn( ( const char * ) &( xSet.ulIPAddress ) );

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    TEST_ASSERT_EQUAL( 0, ret );
    TEST_ASSERT_EQUAL( 40, uxBytesRead );
}

/**
 * @brief ensures that when more records are stored than allowed by
 * ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY true is returned : usType: dnsTYPE_AAAA_HOST
 */
void test_parseDNSAnswer_recordstored_gt_count_diffUsType( void )
{
    BaseType_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 300;
    size_t uxBytesRead = 0;
    char pcName[ 300 ];
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    uint32_t ip_address = 1234;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo, * pxAddressInfo_2;

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.ppxLastAddress = &pxAddressInfo_2;
    xSet.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;

    memset( pucByte, 0x00, uxsourceBytesRemaining );


    pucByte[ 0 ] = 38;
    strcpy( pucByte + 1, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    strcpy( xSet.pcName, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );

    pxDNSMessageHeader.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;
    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 40 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    pxDNSAnswerRecord->usType = ( dnsTYPE_AAAA_HOST );

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_AAAA_HOST ); /* usType */

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    TEST_ASSERT_EQUAL( 0, ret );
    TEST_ASSERT_EQUAL( 40, uxBytesRead );
}

/**
 * @brief ensures that when more records are stored than allowed by
 * ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY true is returned : usType: dnsTYPE_AAAA_HOST
 * uxSourceBytesRemaining is lesser than size of the DNS message
 */
void test_parseDNSAnswer_recordNOTstored_gt_count_diffUsType( void )
{
    BaseType_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 30;
    size_t uxBytesRead = 0;
    char pcName[ 300 ];
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    uint32_t ip_address = 1234;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo, * pxAddressInfo_2;

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.ppxLastAddress = &pxAddressInfo_2;
    xSet.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;

    memset( pucByte, 0x00, uxsourceBytesRemaining );


    pucByte[ 0 ] = 38;
    strcpy( pucByte + 1, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );

    pxDNSMessageHeader.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;
    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 40 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    pxDNSAnswerRecord->usType = ( dnsTYPE_AAAA_HOST );

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    TEST_ASSERT_EQUAL( 0, ret );
    TEST_ASSERT_EQUAL( 0, uxBytesRead );
}

/**
 * @brief ensures that when more records are stored than allowed by
 * ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY true is returned when address is of type IPv6,
 *  usType is NOT dnsTYPE_AAAA_HOST
 */
void test_parseDNSAnswer_recordstored_gt_count_IPv6_fail1( void )
{
    BaseType_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 300;
    size_t uxBytesRead = 0;
    char pcName[ 300 ];
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    uint32_t ip_address = 1234;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo, * pxAddressInfo_2;

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.ppxLastAddress = &pxAddressInfo_2;
    xSet.uxAddressLength = ipSIZE_OF_IPv6_ADDRESS;
    xSet.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;

    memset( pucByte, 0x00, uxsourceBytesRemaining );


    pucByte[ 0 ] = 38;
    strcpy( pucByte + 1, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    strcpy( xSet.pcName, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );

    pxDNSMessageHeader.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;
    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 40 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv6_ADDRESS );
    pxDNSAnswerRecord->usType = ( dnsTYPE_ANY_HOST );

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_ANY_HOST ); /* usType */

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    TEST_ASSERT_EQUAL( 0, ret );
    TEST_ASSERT_EQUAL( 40, uxBytesRead );
}

/**
 * @brief ensures that when more records are stored than allowed by
 * ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY true is returned when address is of type IPv6,
 *  usType is NOT dnsTYPE_AAAA_HOST
 */
void test_parseDNSAnswer_recordstored_gt_count_IPv6_fail2( void )
{
    BaseType_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 300;
    size_t uxBytesRead = 0;
    char pcName[ 300 ];
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    uint32_t ip_address = 1234;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo, * pxAddressInfo_2;

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.uxAddressLength = ipSIZE_OF_IPv6_ADDRESS;
    xSet.ppxLastAddress = &pxAddressInfo_2;
    xSet.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;

    memset( pucByte, 0x00, uxsourceBytesRemaining );


    pucByte[ 0 ] = 38;
    strcpy( pucByte + 1, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    strcpy( xSet.pcName, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );

    pxDNSMessageHeader.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;
    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 40 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv6_ADDRESS );
    pxDNSAnswerRecord->usType = ( dnsTYPE_A_HOST );

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    TEST_ASSERT_EQUAL( 0, ret );
    TEST_ASSERT_EQUAL( 40, uxBytesRead );
}

/**
 * @brief ensures that when more records are stored than allowed by
 * ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY true is returned when address is of type IPv6,
 *  usType is dnsTYPE_AAAA_HOST
 */
void test_parseDNSAnswer_recordstored_gt_count_IPv6_success( void )
{
    BaseType_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 300;
    size_t uxBytesRead = 0;
    char pcName[ 300 ];
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    IPv46_Address_t ip_address;

    memset( &( ip_address.xIPAddress.xIP_IPv6 ), 1, ipSIZE_OF_IPv6_ADDRESS );
    ip_address.xIs_IPv6 = pdTRUE;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo xAddressInfo = { 0 }, * pxAddressInfo, * pxAddressInfo_2;

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.ppxLastAddress = &pxAddressInfo_2;
    xSet.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;

    memset( pucByte, 0x00, uxsourceBytesRemaining );


    pucByte[ 0 ] = 38;
    strcpy( pucByte + 1, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    strcpy( xSet.pcName, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );

    pxDNSMessageHeader.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;
    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 40 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv6_ADDRESS );
    pxDNSAnswerRecord->usType = ( dnsTYPE_AAAA_HOST );

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_AAAA_HOST ); /* usType */
    pxNew_AddrInfo_ExpectAnyArgsAndReturn( &xAddressInfo );
    xDNSDoCallback_ExpectAnyArgsAndReturn( NULL );
    FreeRTOS_dns_update_ExpectAnyArgsAndReturn( pdTRUE );
    FreeRTOS_dns_update_ReturnThruPtr_pxIP( &ip_address );
    FreeRTOS_inet_ntop_ExpectAnyArgsAndReturn( ( const char * ) &( xSet.ulIPAddress ) );

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    TEST_ASSERT_EQUAL( 0, ret );
    TEST_ASSERT_EQUAL( 40, uxBytesRead );
}

/**
 * @brief ensures that when more records are stored than allowed by
 * ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY true is returned when address is of type IPv6,
 *  usType is dnsTYPE_AAAA_HOST
 */
void test_parseDNSAnswer_recordstored_gt_count_IPv6_success2( void )
{
    BaseType_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 300;
    size_t uxBytesRead = 0;
    char pcName[ 300 ];
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    IPv46_Address_t ip_address;

    memset( &( ip_address.xIPAddress.xIP_IPv6 ), 1, ipSIZE_OF_IPv6_ADDRESS );
    ip_address.xIs_IPv6 = pdTRUE;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo, * pxAddressInfo_2;

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.ppxLastAddress = &pxAddressInfo_2;
    xSet.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;

    memset( pucByte, 0x00, uxsourceBytesRemaining );


    pucByte[ 0 ] = 38;
    strcpy( pucByte + 1, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    strcpy( xSet.pcName, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );

    pxDNSMessageHeader.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;
    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 40 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv6_ADDRESS );
    pxDNSAnswerRecord->usType = ( dnsTYPE_AAAA_HOST );

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_AAAA_HOST ); /* usType */
    xDNSDoCallback_ExpectAnyArgsAndReturn( NULL );
    FreeRTOS_dns_update_ExpectAnyArgsAndReturn( pdTRUE );
    FreeRTOS_dns_update_ReturnThruPtr_pxIP( &ip_address );
    FreeRTOS_inet_ntop_ExpectAnyArgsAndReturn( ( const char * ) &( xSet.ulIPAddress ) );

    ret = parseDNSAnswer( &xSet, NULL, &uxBytesRead );

    TEST_ASSERT_EQUAL( 0, ret );
    TEST_ASSERT_EQUAL( 40, uxBytesRead );
}

/**
 * @brief ensures that when more records are stored than allowed by
 * ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY true is returned when address is of type IPv6,
 *  usType is dnsTYPE_AAAA_HOST
 *  xDoAccept = FALSE
 */
void test_parseDNSAnswer_recordstored_gt_count_IPv6_success3( void )
{
    BaseType_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 56;
    size_t uxBytesRead = 0;
    char pcName[ 300 ];
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    IPv46_Address_t ip_address;

    memset( &( ip_address.xIPAddress.xIP_IPv6 ), 1, ipSIZE_OF_IPv6_ADDRESS );
    ip_address.xIs_IPv6 = pdTRUE;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo, * pxAddressInfo_2;

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.ppxLastAddress = &pxAddressInfo_2;
    xSet.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;

    memset( pucByte, 0x00, uxsourceBytesRemaining );


    pucByte[ 0 ] = 38;
    strcpy( pucByte + 1, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    strcpy( xSet.pcName, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );

    pxDNSMessageHeader.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;
    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 40 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv6_ADDRESS );
    pxDNSAnswerRecord->usType = ( dnsTYPE_AAAA_HOST );

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_AAAA_HOST ); /* usType */

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    TEST_ASSERT_EQUAL( 0, ret );
    TEST_ASSERT_EQUAL( 40, uxBytesRead );
}


/**
 * @brief ensures that when more records are stored than allowed by
 * ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY true is returned when address is of type IPv6,
 *  usType is dnsTYPE_AAAA_HOST
 */
void test_parseDNSAnswer_recordstored_gt_count_IPv6_fail_nullLinkedListForDNSAns( void )
{
    BaseType_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 300;
    size_t uxBytesRead = 0;
    char pcName[ 300 ];
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    IPv46_Address_t ip_address;
    const uint32_t ulTestAddress = 0xABCD1234;

    memset( &( ip_address.xIPAddress.xIP_IPv6 ), 1, ipSIZE_OF_IPv6_ADDRESS );
    ip_address.xIs_IPv6 = pdTRUE;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo, * pxAddressInfo_2;

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.ppxLastAddress = &pxAddressInfo_2;
    xSet.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;

    memset( pucByte, 0x00, uxsourceBytesRemaining );


    pucByte[ 0 ] = 38;
    strcpy( pucByte + 1, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    strcpy( xSet.pcName, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );

    pxDNSMessageHeader.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY;
    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 40 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    pxDNSAnswerRecord->usType = ( dnsTYPE_A_HOST );

    memcpy( ( ( uint8_t * ) pxDNSAnswerRecord ) + sizeof( DNSAnswerRecord_t ), &ulTestAddress, sizeof( ulTestAddress ) );

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */
    xDNSDoCallback_ExpectAnyArgsAndReturn( NULL );
    FreeRTOS_dns_update_ExpectAnyArgsAndReturn( pdTRUE );
    FreeRTOS_dns_update_ReturnThruPtr_pxIP( &ip_address );
    FreeRTOS_inet_ntop_ExpectAnyArgsAndReturn( ( const char * ) &( xSet.ulIPAddress ) );

    ret = parseDNSAnswer( &xSet, NULL, &uxBytesRead );

    TEST_ASSERT_EQUAL( 0, ret );
    TEST_ASSERT_EQUAL( 40, uxBytesRead );
}

/**
 * @brief ensures that when more records are stored than allowed by
 * ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY true is returned
 */
void test_parseDNSAnswer_recordstored_gt_count2( void )
{
    BaseType_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 300;
    size_t uxBytesRead = 0;
    char * pcName = "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    BaseType_t xDoStore = pdTRUE;
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    DNSAnswerRecord_t * pxDNSAnswerRecord2;
    uint32_t ip_address = 1234;
    uint32_t ip_address2 = 2345;
    int index = 0;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo = NULL;

    memset( pucByte, 0x00, uxsourceBytesRemaining );

    pucByte[ index ] = 38;
    index += 1;
    strcpy( pucByte + index, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    index += 39; /* String + \0 */
    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + index );
    index += sizeof( DNSAnswerRecord_t );
    memcpy( pucByte + index, &ip_address, 4 );
    index += 4;

    pucByte[ index ] = 38;
    index += 1;
    strcpy( pucByte + index, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    index += 39; /* String + \0 */
    pxDNSAnswerRecord2 = ( DNSAnswerRecord_t * ) ( pucByte + index );
    index += sizeof( DNSAnswerRecord_t );
    memcpy( pucByte + index, &ip_address2, 4 );
    index += 4;
    pucByte[ index ] = 0;

    pxDNSMessageHeader.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY + 1;

    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    pxDNSAnswerRecord->usType = ( dnsTYPE_A_HOST );
    pxDNSAnswerRecord->ulTTL = 23;
    pxDNSAnswerRecord->usClass = 45;

    pxDNSAnswerRecord2->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    pxDNSAnswerRecord2->usType = ( dnsTYPE_A_HOST );
    pxDNSAnswerRecord2->ulTTL = 67;
    pxDNSAnswerRecord2->usClass = 89;

    xSet.pucByte = pucByte;
    xSet.usNumARecordsStored = 0;
    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY + 1;

    strcpy( xSet.pcName, pcName );
    xSet.xDoStore = xDoStore;

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */
    pxNew_AddrInfo_ExpectAnyArgsAndReturn( pxAddressInfo );
    xDNSDoCallback_ExpectAnyArgsAndReturn( NULL );
    FreeRTOS_dns_update_ExpectAnyArgsAndReturn( pdTRUE );
    FreeRTOS_inet_ntop_ExpectAnyArgsAndReturn( ( const char * ) &( xSet.ulIPAddress ) );

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */
    pxNew_AddrInfo_ExpectAnyArgsAndReturn( pxAddressInfo );
    xDNSDoCallback_ExpectAnyArgsAndReturn( NULL );
    FreeRTOS_dns_update_ExpectAnyArgsAndReturn( pdTRUE );
    FreeRTOS_inet_ntop_ExpectAnyArgsAndReturn( ( const char * ) &( xSet.ulIPAddress ) );


    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    TEST_ASSERT_EQUAL( 1234, ret );
    TEST_ASSERT_EQUAL( 80, uxBytesRead );
}

/**
 * @brief Two A records are stored into the address list and an outstanding
 *        asynchronous request matches (xDNSDoCallback returns a callback).
 *        Exercises: appending a second address to the list, the callback being
 *        recorded and later invoked, and xDoStore being forced true.
 */
void test_parseDNSAnswer_two_records_stored_with_callback( void )
{
    uint32_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 300;
    size_t uxBytesRead = 0;
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    DNSAnswerRecord_t * pxDNSAnswerRecord2;
    uint32_t ip_address = 1234;
    uint32_t ip_address2 = 2345;
    int index = 0;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo xAddr1 = { 0 }, xAddr2 = { 0 };
    struct freertos_addrinfo * pxAddressInfo = NULL;

    memset( pucByte, 0x00, uxsourceBytesRemaining );

    pucByte[ index ] = 38;
    index += 1;
    strcpy( pucByte + index, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    index += 39; /* String + \0 */
    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + index );
    index += sizeof( DNSAnswerRecord_t );
    memcpy( pucByte + index, &ip_address, 4 );
    index += 4;

    pucByte[ index ] = 38;
    index += 1;
    strcpy( pucByte + index, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    index += 39; /* String + \0 */
    pxDNSAnswerRecord2 = ( DNSAnswerRecord_t * ) ( pucByte + index );
    index += sizeof( DNSAnswerRecord_t );
    memcpy( pucByte + index, &ip_address2, 4 );
    index += 4;
    pucByte[ index ] = 0;

    pxDNSMessageHeader.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY + 1;

    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    pxDNSAnswerRecord->usType = ( dnsTYPE_A_HOST );
    pxDNSAnswerRecord->ulTTL = 23;
    pxDNSAnswerRecord->usClass = 45;

    pxDNSAnswerRecord2->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    pxDNSAnswerRecord2->usType = ( dnsTYPE_A_HOST );
    pxDNSAnswerRecord2->ulTTL = 67;
    pxDNSAnswerRecord2->usClass = 89;

    xSet.pucByte = pucByte;
    xSet.usNumARecordsStored = 0;
    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY + 1;
    xSet.xDoStore = pdTRUE;

    strcpy( xSet.pcName, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );

    /* Record 1: stored as the first address; an outstanding request matches so
     * xDNSDoCallback returns a (non-NULL) callback function. */
    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */
    pxNew_AddrInfo_ExpectAnyArgsAndReturn( &xAddr1 );
    xDNSDoCallback_ExpectAnyArgsAndReturn( dns_callback );
    FreeRTOS_dns_update_ExpectAnyArgsAndReturn( pdTRUE );
    FreeRTOS_inet_ntop_ExpectAnyArgsAndReturn( ( const char * ) &( xSet.ulIPAddress ) );

    /* Record 2: appended after the first. No second xDNSDoCallback()
    * expectation, so CMock fails if the request is claimed twice. */
    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */
    pxNew_AddrInfo_ExpectAnyArgsAndReturn( &xAddr2 );
    FreeRTOS_dns_update_ExpectAnyArgsAndReturn( pdTRUE );
    FreeRTOS_inet_ntop_ExpectAnyArgsAndReturn( ( const char * ) &( xSet.ulIPAddress ) );

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    /* Both records parsed; first stored address returned to the caller. */
    TEST_ASSERT_EQUAL_PTR( &xAddr1, pxAddressInfo );
    TEST_ASSERT_EQUAL_PTR( &xAddr2, xAddr1.ai_next );
}

/**
 * @brief A reply holding two addresses must claim one pending request, not one
 *        per record: a second claim frees another request and reports its
 *        search ID to this call-back.
 */
void test_parseDNSAnswer_two_records_claim_one_request( void )
{
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 300;
    size_t uxBytesRead = 0;
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    DNSAnswerRecord_t * pxDNSAnswerRecord2;
    uint32_t ip_address = 1234;
    uint32_t ip_address2 = 2345;
    int index = 0;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo xAddr1 = { 0 }, xAddr2 = { 0 };
    struct freertos_addrinfo * pxAddressInfo = NULL;

    memset( pucByte, 0x00, uxsourceBytesRemaining );

    pucByte[ index ] = 38;
    index += 1;
    strcpy( pucByte + index, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    index += 39; /* String + \0 */
    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + index );
    index += sizeof( DNSAnswerRecord_t );
    memcpy( pucByte + index, &ip_address, 4 );
    index += 4;

    pucByte[ index ] = 38;
    index += 1;
    strcpy( pucByte + index, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    index += 39; /* String + \0 */
    pxDNSAnswerRecord2 = ( DNSAnswerRecord_t * ) ( pucByte + index );
    index += sizeof( DNSAnswerRecord_t );
    memcpy( pucByte + index, &ip_address2, 4 );
    index += 4;
    pucByte[ index ] = 0;

    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    pxDNSAnswerRecord->usType = ( dnsTYPE_A_HOST );
    pxDNSAnswerRecord2->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    pxDNSAnswerRecord2->usType = ( dnsTYPE_A_HOST );

    xSet.pucByte = pucByte;
    xSet.usNumARecordsStored = 0;
    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY + 1;
    xSet.xDoStore = pdTRUE;

    strcpy( xSet.pcName, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );

    /* The stub hands out 0x1111 on its first call and 0x2222 on any later one,
     * standing in for two pending requests for the same name. */
    xDNSDoCallback_Stub( xStubDNSDoCallback );

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* record 1 usType */
    pxNew_AddrInfo_ExpectAnyArgsAndReturn( &xAddr1 );
    FreeRTOS_dns_update_ExpectAnyArgsAndReturn( pdTRUE );
    FreeRTOS_inet_ntop_ExpectAnyArgsAndReturn( ( const char * ) &( xSet.ulIPAddress ) );

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* record 2 usType */
    pxNew_AddrInfo_ExpectAnyArgsAndReturn( &xAddr2 );
    FreeRTOS_dns_update_ExpectAnyArgsAndReturn( pdTRUE );
    FreeRTOS_inet_ntop_ExpectAnyArgsAndReturn( ( const char * ) &( xSet.ulIPAddress ) );

    ( void ) parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    /* The call-back ran once, with the search ID of the request that was
     * claimed, not one belonging to a second request. */
    TEST_ASSERT_EQUAL( 1, callback_called );
    TEST_ASSERT_EQUAL_PTR( ( void * ) 0x1111, pvCallbackSearchID );
}

/**
 * @brief A matching record with an outstanding callback but a NULL
 *        ppxAddressInfo out-parameter. The callback still fires after the
 *        loop, with a NULL address-info argument. Exercises the
 *        ppxAddressInfo == NULL side of the callback invocation.
 */
void test_parseDNSAnswer_callback_null_address_info( void )
{
    uint32_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 300;
    size_t uxBytesRead = 0;
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    uint32_t ip_address = 1234;
    ParseSet_t xSet = { 0 };

    memset( pucByte, 0x00, uxsourceBytesRemaining );

    pucByte[ 0 ] = 38;
    strcpy( pucByte + 1, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    strcpy( xSet.pcName, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );

    pxDNSMessageHeader.usAnswers = 1;
    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 40 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    pxDNSAnswerRecord->usType = ( dnsTYPE_A_HOST );
    memcpy( ( ( uint8_t * ) pxDNSAnswerRecord ) + sizeof( DNSAnswerRecord_t ), &ip_address, sizeof( ip_address ) );

    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.pucByte = pucByte;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.xDoStore = pdTRUE;
    xSet.usNumARecordsStored = 0;
    xSet.usAnswers = 1;

    /* ppxAddressInfo is NULL, so no address object is created, but an
     * outstanding request matches so the callback is recorded and invoked. */
    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */
    xDNSDoCallback_ExpectAnyArgsAndReturn( dns_callback );
    FreeRTOS_dns_update_ExpectAnyArgsAndReturn( pdTRUE );
    FreeRTOS_inet_ntop_ExpectAnyArgsAndReturn( ( const char * ) &( xSet.ulIPAddress ) );

    ret = parseDNSAnswer( &xSet, NULL, &uxBytesRead );

    /* The record's IP is returned and the callback fired with NULL addr info. */
    TEST_ASSERT_EQUAL( 1234, ret );
}

/**
 * @brief ensures that when the number of entries is larger than the configured
 *        cache address entries, not packet is sent over the network
 */
void test_parseDNSAnswer_dns_nocallback_false( void )
{
    BaseType_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 300;
    size_t uxBytesRead = 0;
    char pcName[ 300 ];
    BaseType_t xDoStore = pdTRUE;
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    IPv46_Address_t ip_address;
    const uint32_t ulTestAddress = 0xABCD1234;

    ip_address.xIPAddress.ulIP_IPv4 = 5678;
    ip_address.xIs_IPv6 = pdFALSE;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo xAddressInfo = { 0 };
    struct freertos_addrinfo ** ppxAddressInfo = ( struct freertos_addrinfo ** ) &pucAddrBuffer;

    *ppxAddressInfo = NULL;

    memset( pucByte, 0x00, uxsourceBytesRemaining );

    pucByte[ 0 ] = 38;
    strcpy( pucByte + 1, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    strcpy( xSet.pcName, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );

    pxDNSMessageHeader.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY + 1;
    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 40 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    pxDNSAnswerRecord->usType = ( dnsTYPE_A_HOST );

    memcpy( ( ( uint8_t * ) pxDNSAnswerRecord ) + sizeof( DNSAnswerRecord_t ), &ulTestAddress, sizeof( ulTestAddress ) );

    xSet.pucByte = pucByte;
    xSet.usNumARecordsStored = 0;
    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.xDoStore = xDoStore;
    xSet.ppxLastAddress = ppxAddressInfo;
    xSet.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY + 1;

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */
    pxNew_AddrInfo_ExpectAnyArgsAndReturn( &xAddressInfo );
    xDNSDoCallback_ExpectAnyArgsAndReturn( NULL );
    FreeRTOS_dns_update_ExpectAnyArgsAndReturn( pdTRUE );
    FreeRTOS_dns_update_ReturnThruPtr_pxIP( &ip_address );
    FreeRTOS_inet_ntop_ExpectAnyArgsAndReturn( "ignored" );

    ret = parseDNSAnswer( &xSet, ppxAddressInfo, &uxBytesRead );

    TEST_ASSERT_EQUAL( 0, ret );
    TEST_ASSERT_EQUAL( 40, uxBytesRead );
}

/**
 * @brief ensures that when the number of entries is larger than the configured
 *        cache address entries, not packet is sent over the network
 */
void test_parseDNSAnswer_do_store_false( void )
{
    BaseType_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 300;
    size_t uxBytesRead = 0;
    char pcName[ 300 ];
    BaseType_t xDoStore = pdFALSE;
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo;
    struct freertos_addrinfo ** ppxAddressInfo = ( struct freertos_addrinfo ** ) &pucAddrBuffer;
    const uint32_t ulTestAddress = 0xABCD1234;

    memset( pucByte, 0x00, 300 );
    memset( pcName, 0x00, 300 );
    pucByte[ 0 ] = 38;
    strcpy( pucByte + 1, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    strcpy( xSet.pcName, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );

    memset( &pxDNSMessageHeader, 0x00, sizeof( DNSMessage_t ) );
    pxDNSMessageHeader.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY + 1;

    xSet.pucByte = pucByte;
    xSet.usNumARecordsStored = 0;
    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.xDoStore = xDoStore;
    xSet.ppxLastAddress = ppxAddressInfo;
    xSet.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY + 1;

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */
    pxNew_AddrInfo_ExpectAnyArgsAndReturn( NULL );
    xDNSDoCallback_ExpectAnyArgsAndReturn( NULL );
    FreeRTOS_inet_ntop_ExpectAnyArgsAndReturn( "ignored" );

    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 40 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    pxDNSAnswerRecord->usType = ( dnsTYPE_A_HOST );

    memcpy( ( ( uint8_t * ) pxDNSAnswerRecord ) + sizeof( DNSAnswerRecord_t ), &ulTestAddress, sizeof( ulTestAddress ) );

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
    TEST_ASSERT_EQUAL( 40, uxBytesRead );
}

/**
 * @brief ensures that when the number of entries is larger than the configured
 *        cache address entries, not packet is sent over the network
 *
 */
void test_parseDNSAnswer_dnsanswerrecord_datalength_ne_addresslength( void )
{
    BaseType_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 300;
    size_t uxBytesRead = 0;
    char pcName[ 300 ];
    BaseType_t xDoStore = pdTRUE;
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo;

    memset( pucByte, 0x00, uxsourceBytesRemaining );
    pucByte[ 0 ] = 38;
    strcpy( pucByte + 1, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    strcpy( xSet.pcName, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );

    pxDNSMessageHeader.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY + 1;

    xSet.pucByte = pucByte;
    xSet.usNumARecordsStored = 0;
    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.xDoStore = xDoStore;
    xSet.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY + 1;

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */

    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 40 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS + 2 );
    pxDNSAnswerRecord->usType = ( dnsTYPE_A_HOST );

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
    TEST_ASSERT_EQUAL( 40, uxBytesRead );
}

/**
 * @brief ensures that when the number of entries is larger than the configured
 *        cache address entries, not packet is sent over the network
 *
 */
void test_parseDNSAnswer_remaining_gt_datalength( void )
{
    BaseType_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 40 + sizeof( DNSAnswerRecord_t ) + 2;
    size_t uxBytesRead = 0;
    char pcName[ 300 ];
    BaseType_t xDoStore = pdTRUE;
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo;

    memset( pucByte, 0x00, 300 );

    pucByte[ 0 ] = 38;
    strcpy( pucByte + 1, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    strcpy( xSet.pcName, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );

    pxDNSMessageHeader.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY + 1;

    xSet.pucByte = pucByte;
    xSet.usNumARecordsStored = 0;
    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.xDoStore = xDoStore;
    xSet.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY + 1;

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST ); /* usType */

    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 40 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    pxDNSAnswerRecord->usType = ( dnsTYPE_A_HOST );

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
    TEST_ASSERT_EQUAL( 40, uxBytesRead );
}

/**
 * @brief ensures that when source bytes remaining int pucByte are
 *        less than 16bytes processing is stopped and false is returned
 */
void test_parseDNSAnswer_remaining_lt_uint16( void )
{
    BaseType_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = 40 + 1;
    size_t uxBytesRead = 0;
    char pcName[ 300 ];
    BaseType_t xDoStore = pdTRUE;
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo;

    memset( pucByte, 0x00, 300 );
    pucByte[ 0 ] = 38;
    strcpy( pucByte + 1, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    strcpy( xSet.pcName, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );

    pxDNSMessageHeader.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY + 1;

    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 40 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    pxDNSAnswerRecord->usType = ( dnsTYPE_A_HOST );

    xSet.pucByte = pucByte;
    xSet.usNumARecordsStored = 0;
    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.xDoStore = xDoStore;
    xSet.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY + 1;

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
    TEST_ASSERT_EQUAL( 40, uxBytesRead );
}

/**
 * @brief ensures that when the number of entries is larger than the configured
 *        cache address entries, not packet is sent over the network
 *
 */
void test_parseDNSAnswer_remaining_lt_dnsanswerrecord( void )
{
    BaseType_t ret;
    DNSMessage_t pxDNSMessageHeader;
    char pucByte[ 300 ];
    size_t uxsourceBytesRemaining = sizeof( DNSAnswerRecord_t ) + 38;
    size_t uxBytesRead = 0;
    char pcName[ 300 ];
    BaseType_t xDoStore = pdTRUE;
    DNSAnswerRecord_t * pxDNSAnswerRecord;
    ParseSet_t xSet = { 0 };
    struct freertos_addrinfo * pxAddressInfo;

    memset( pucByte, 0x00, 300 );
    pucByte[ 0 ] = 38;
    strcpy( pucByte + 1, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    strcpy( xSet.pcName, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );

    pxDNSMessageHeader.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY + 1;

    pxDNSAnswerRecord = ( DNSAnswerRecord_t * ) ( pucByte + 40 );
    pxDNSAnswerRecord->usDataLength = FreeRTOS_htons( ipSIZE_OF_IPv4_ADDRESS );
    pxDNSAnswerRecord->usType = ( dnsTYPE_A_HOST + 1 );

    xSet.pucByte = pucByte;
    xSet.usNumARecordsStored = 0;
    xSet.pxDNSMessageHeader = &pxDNSMessageHeader;
    xSet.uxSourceBytesRemaining = uxsourceBytesRemaining;
    xSet.xDoStore = xDoStore;
    xSet.usAnswers = ipconfigDNS_CACHE_ADDRESSES_PER_ENTRY + 1;

    usChar2u16_ExpectAnyArgsAndReturn( dnsTYPE_A_HOST + 1 );

    ret = parseDNSAnswer( &xSet, &pxAddressInfo, &uxBytesRead );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
    TEST_ASSERT_EQUAL( 40, uxBytesRead );
}

BaseType_t xApplicationDNSQueryHook_Multi( struct xNetworkEndPoint * pxEndPoint,
                                           const char * pcName )
{
    hook_called = pdTRUE;
    return hook_return;
}

void test_prepareReplyDNSMessage_null_pointer( void )
{
    NetworkBufferDescriptor_t pxNetworkBuffer = { 0 };
    uint8_t ether_buffer[ 300 ] = { 0 };
    size_t uxDataLength;
    BaseType_t lNetLength = 54;
    NetworkEndPoint_t xEndPoint = { 0 };

    pxNetworkBuffer.pucEthernetBuffer = ether_buffer;
    pxNetworkBuffer.xDataLength = 300;
    /* This will cause an assert(). */
    pxNetworkBuffer.pxEndPoint = NULL;

    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );
    catch_assert( prepareReplyDNSMessage( &pxNetworkBuffer, lNetLength ) );
}

void test_DNS_ParseDNSReply_mdns_request( void )
{
    uint32_t ret;
    uint8_t pucPacketBuffer[ 312 ];
    size_t uxBufferLength = 250;
    char dns[ 64 ];
    struct freertos_addrinfo * pxAddressInfo;
    uint16_t usPort = ipMDNS_PORT;
    uint8_t * pucPayloadBuffer = pucPacketBuffer + sizeof( UDPPacket_t ); /* Skip 42 bytes. */

    memset( dns, 'a', 64 );
    memset( pucPacketBuffer, 0x00, sizeof pucPacketBuffer );
    dns[ 63 ] = 0;
    BaseType_t xExpected = pdFALSE;
    size_t beg = sizeof( DNSMessage_t ); /* 8 x 2 = 16 bytes */
    NetworkEndPoint_t xEndPoint = { 0 };

    DNSMessage_t * dns_header;

    NetworkBufferDescriptor_t xNetworkBuffer = { 0 };

    xNetworkBuffer.pucEthernetBuffer = pucPacketBuffer;
    xNetworkBuffer.pxEndPoint = &xEndPoint;
    xEndPoint.ipv4_settings.ulIPAddress = 0xC0A8020B;

    dns_header = ( DNSMessage_t * ) pucPayloadBuffer; /* pucPayloadBuffer without '&' */

    dns_header->usQuestions = FreeRTOS_htons( 1 );
    dns_header->usAnswers = FreeRTOS_htons( 2 );
    dns_header->usFlags = 0; /* dnsEXPECTED_RX_FLAGS; */

    /* Question-1: */
    pucPayloadBuffer[ beg ] = 38; /* Length of name. */
    beg++;                        /* Skip the length byte. */
    strcpy( pucPayloadBuffer + beg, "FreeRTOSbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" );
    beg += 38 + 1 + 4;            /* Skip name, nul-byte, and Type/Class. */

    /* xApplicationDNSQueryHook_Multi() must be called. */
    hook_return = pdTRUE;
    /* it hasn't been called yet. */
    hook_called = pdFALSE;

    usChar2u16_ExpectAnyArgsAndReturn( 0x0001 ); /* usType */
    usChar2u16_ExpectAnyArgsAndReturn( 0x0001 ); /* usClass */
    pxUDPPayloadBuffer_to_NetworkBuffer_ExpectAnyArgsAndReturn( &xNetworkBuffer );
    uxIPHeaderSizePacket_IgnoreAndReturn( ipSIZE_OF_IPv4_HEADER );

    pxDuplicateNetworkBufferWithDescriptor_ExpectAnyArgsAndReturn( &xNetworkBuffer );

    usGenerateChecksum_ExpectAnyArgsAndReturn( 555 );
    usGenerateProtocolChecksum_ExpectAnyArgsAndReturn( 444 );

    vReturnEthernetFrame_Expect( &xNetworkBuffer, pdFALSE );
    vReleaseNetworkBufferAndDescriptor_Expect( &xNetworkBuffer );

    ret = DNS_ParseDNSReply( pucPayloadBuffer,
                             beg, /* uxBufferLength, */
                             &pxAddressInfo,
                             xExpected,
                             usPort,
                             NULL );

    TEST_ASSERT_EQUAL( pdFALSE, ret );
    ASSERT_DNS_QUERY_HOOK_CALLED();
}
