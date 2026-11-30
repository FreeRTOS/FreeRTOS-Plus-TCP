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

/**
 * @file FreeRTOS_DNS_Records.c
 * @brief Answers LLMNR and mDNS queries from a table of application defined
 *        DNS records ( A, AAAA, PTR, SRV and TXT ).
 */

/* Standard includes. */
#include <string.h>

/* FreeRTOS includes. */
#include "FreeRTOS.h"

/* FreeRTOS+TCP includes. */
#include "FreeRTOS_IP.h"
#include "FreeRTOS_IP_Private.h"
#include "FreeRTOS_Routing.h"
#include "FreeRTOS_DNS_Globals.h"
#include "FreeRTOS_DNS_Parser.h"
#include "FreeRTOS_DNS_Records.h"
#include "NetworkBufferManagement.h"

#if ( ipconfigUSE_DNS != 0 ) && ( ipconfigUSE_DNS_RECORDS != 0 )

/* RFC 1035 section 2.3.4: a label is at most 63 bytes. */
    #define dnsRECORDS_MAX_LABEL_LENGTH            63U

/* The length of a TXT string is stored in a single byte. */
    #define dnsRECORDS_MAX_TXT_LENGTH              255U

/* A question name is followed by a 2-byte QTYPE and a 2-byte QCLASS. */
    #define dnsRECORDS_QUESTION_TYPE_CLASS_SIZE    4U

/* In mDNS the top bit of QCLASS requests a unicast response ( RFC 6762
 * section 5.4 ), the class is in the other bits. */
    #define dnsRECORDS_QCLASS_MASK                 0x7FFFU

/* QCLASS value asking for any class ( RFC 1035 section 3.2.5 ). */
    #define dnsRECORDS_QCLASS_ANY                  0x00FFU

/* A dot-separated name takes strlen() + 2 bytes when written as DNS labels:
 * every dot becomes a length byte, plus a leading length byte and the
 * terminating zero-length label. */
    #define dnsRECORDS_NAME_SIZE( pcName )    ( strlen( pcName ) + 2U )

/*-----------------------------------------------------------*/

    static size_t prvWriteName( uint8_t * pucOutput,
                                const char * pcDotName );

    static BaseType_t prvIsServable( const DNSRecord_t * pxRecord,
                                     const NetworkEndPoint_t * pxEndPoint );

    static BaseType_t prvMatchQuestions( const uint8_t * pucMessage,
                                         size_t uxMessageLength,
                                         DNSRecord_t * pxRecords,
                                         UBaseType_t uxRecordCount,
                                         const NetworkEndPoint_t * pxEndPoint,
                                         size_t * puxQuestionsEndOut );

    static size_t prvRecordSize( const DNSRecord_t * pxRecord );

    static uint8_t * prvWriteRecord( uint8_t * pucWriteHead,
                                     const DNSRecord_t * pxRecord,
                                     const NetworkEndPoint_t * pxEndPoint );

    static uint8_t * prvWriteRecords( uint8_t * pucWriteHead,
                                      const DNSRecord_t * pxRecords,
                                      UBaseType_t uxRecordCount,
                                      UBaseType_t uxServeRecord,
                                      const NetworkEndPoint_t * pxEndPoint,
                                      uint16_t * pusWritten );

/*-----------------------------------------------------------*/

/**
 * @brief Write a dot-separated string as a sequence of DNS labels.
 *
 * @param[out] pucOutput Where to write the labels, at least
 *                       dnsRECORDS_NAME_SIZE( pcDotName ) bytes.
 * @param[in] pcDotName The dot-separated string.
 *
 * @return The number of bytes written, dnsRECORDS_NAME_SIZE( pcDotName ), or
 *         zero when pcDotName has an empty label or a label that is too long.
 */
    static size_t prvWriteName( uint8_t * pucOutput,
                                const char * pcDotName )
    {
        const char * pcLabel = pcDotName;
        size_t uxWritten = 0U;
        BaseType_t xValid = pdTRUE;
        BaseType_t xDone = pdFALSE;

        while( ( xValid == pdTRUE ) && ( xDone == pdFALSE ) )
        {
            size_t uxLabelLength = 0U;

            /* Walk up until the next separator */
            while( ( pcLabel[ uxLabelLength ] != '.' ) && ( pcLabel[ uxLabelLength ] != '\0' ) )
            {
                uxLabelLength++;
            }

            if( ( uxLabelLength == 0U ) || ( uxLabelLength > dnsRECORDS_MAX_LABEL_LENGTH ) )
            {
                xValid = pdFALSE;
            }
            else
            {
                /* Write the segment, as a length byte followed by the label characters */
                pucOutput[ uxWritten ] = ( uint8_t ) uxLabelLength;
                ( void ) memcpy( &( pucOutput[ uxWritten + 1U ] ), pcLabel, uxLabelLength );
                uxWritten += uxLabelLength + 1U;

                if( pcLabel[ uxLabelLength ] == '\0' )
                {
                    pucOutput[ uxWritten ] = 0U;
                    uxWritten++;
                    xDone = pdTRUE;
                }
                else
                {
                    pcLabel = &( pcLabel[ uxLabelLength + 1U ] );
                }
            }
        }

        if( xValid == pdFALSE )
        {
            uxWritten = 0U;
        }

        return uxWritten;
    }
/*-----------------------------------------------------------*/

/**
 * @brief Check whether a record can be served from the given end-point.
 *
 * @param[in] pxRecord The record.
 * @param[in] pxEndPoint The end-point on which the question was received.
 *
 * @return pdTRUE when the record type is supported, and, for A and AAAA
 *         records, the end-point has an address of that type.
 */
    static BaseType_t prvIsServable( const DNSRecord_t * pxRecord,
                                     const NetworkEndPoint_t * pxEndPoint )
    {
        BaseType_t xResult = pdFALSE;

        switch( pxRecord->usRecordType )
        {
        /* A and AAAA records are only responded to by matching endpoints. */
        #if ( ipconfigUSE_IPv4 != 0 )
                case dnsTYPE_A_HOST:

                    /* During the early stages of boot or after a DHCP lease
                     * expires, an IPv4 end-point may have an IP address of
                     * 0.0.0.0. Do not answer with that address. */
                    /* The NULL check in ENDPOINT_IS_IPv4() can not fail, the caller checks pxEndPoint. */
                    if( ENDPOINT_IS_IPv4( pxEndPoint ) && ( pxEndPoint->ipv4_settings.ulIPAddress != 0U ) ) /* LCOV_EXCL_BR_LINE */
                    {
                        xResult = pdTRUE;
                    }
                    break;
        #endif /* ( ipconfigUSE_IPv4 != 0 ) */

        #if ( ipconfigUSE_IPv6 != 0 )
                case dnsTYPE_AAAA_HOST:

                    /* The NULL check in ENDPOINT_IS_IPv6() can not fail, the caller checks pxEndPoint. */
                    if( ENDPOINT_IS_IPv6( pxEndPoint ) ) /* LCOV_EXCL_BR_LINE */
                    {
                        xResult = pdTRUE;
                    }
                    break;
        #endif /* ( ipconfigUSE_IPv6 != 0 ) */

            case dnsTYPE_PTR:
            case dnsTYPE_SRV:
            case dnsTYPE_TXT:
                xResult = pdTRUE;
                break;

            default:
                /* Unsupported record type. */
                break;
        }

        return xResult;
    }
/*-----------------------------------------------------------*/

/**
 * @brief Match all questions in a DNS query against the records. Every record
 *        that matches a question is marked with dnsRECORD_SERVE_ANSWER.
 *
 * @param[in] pucMessage The DNS message.
 * @param[in] uxMessageLength The length of the DNS message.
 * @param[in,out] pxRecords The records of the application.
 * @param[in] uxRecordCount The number of records.
 * @param[in] pxEndPoint The end-point on which the question was received.
 * @param[out] puxQuestionsEndOut The offset of the first byte after the
 *                             questions section.
 *
 * @return pdTRUE when the questions are well-formed and at least one record
 *         matched, otherwise pdFALSE.
 */
    static BaseType_t prvMatchQuestions( const uint8_t * pucMessage,
                                         size_t uxMessageLength,
                                         DNSRecord_t * pxRecords,
                                         UBaseType_t uxRecordCount,
                                         const NetworkEndPoint_t * pxEndPoint,
                                         size_t * puxQuestionsEndOut )
    {
        /* MISRA Ref 11.3.1 [Misaligned access] */
        /* More details at: https://github.com/FreeRTOS/FreeRTOS-Plus-TCP/blob/main/MISRA.md#rule-113 */
        /* coverity[misra_c_2012_rule_11_3_violation] */
        const DNSMessage_t * pxHeader = ( const DNSMessage_t * ) pucMessage;
        const uint16_t usQuestions = FreeRTOS_ntohs( pxHeader->usQuestions );

        size_t uxOffset = sizeof( DNSMessage_t );
        BaseType_t xValid = pdTRUE;
        BaseType_t xMatched = pdFALSE;
        uint16_t usQuestion;
        char cName[ ipconfigDNS_CACHE_NAME_LENGTH ];

        for( usQuestion = 0U; ( usQuestion < usQuestions ) && ( xValid == pdTRUE ); usQuestion++ )
        {
            const uint8_t * pucName = &( pucMessage[ uxOffset ] );
            const size_t uxNameLength = DNS_SkipNameField( pucName, uxMessageLength - uxOffset );

            /* The name must be followed by the type and class. */
            if( ( uxNameLength == 0U ) || ( ( uxMessageLength - uxOffset - uxNameLength ) < dnsRECORDS_QUESTION_TYPE_CLASS_SIZE ) )
            {
                xValid = pdFALSE;
            }
            else
            {
                /* A name that can not be decoded, or does not fit in cName,
                 * matches none of the records. */
                if( DNS_DecodeName( pucMessage, uxMessageLength, pucName, uxNameLength, cName, sizeof( cName ) ) == pdTRUE )
                {
                    /* usChar2u16 returns value in host endianness. */
                    const uint16_t usType = usChar2u16( &( pucName[ uxNameLength ] ) );
                    const uint16_t usClass = usChar2u16( &( pucName[ uxNameLength + 2U ] ) ) & dnsRECORDS_QCLASS_MASK;
                    UBaseType_t uxIndex;

                    /* All records are served in class IN. */
                    if( ( usClass == dnsCLASS_IN ) || ( usClass == dnsRECORDS_QCLASS_ANY ) )
                    {
                        for( uxIndex = 0U; uxIndex < uxRecordCount; uxIndex++ )
                        {
                            DNSRecord_t * const pxRecord = &( pxRecords[ uxIndex ] );

                            if( ( ( pxRecord->usRecordType == usType ) || ( usType == dnsTYPE_ANY_HOST ) ) &&
                                ( prvIsServable( pxRecord, pxEndPoint ) == pdTRUE ) &&
                                ( strcasecmp( cName, pxRecord->pcName ) == 0 ) )
                            {
                                pxRecord->uxServeRecord = dnsRECORD_SERVE_ANSWER;
                                xMatched = pdTRUE;
                            }
                        }
                    }
                }

                uxOffset += uxNameLength + dnsRECORDS_QUESTION_TYPE_CLASS_SIZE;
            }
        }

        *puxQuestionsEndOut = uxOffset;

        if( xValid == pdFALSE )
        {
            xMatched = pdFALSE;
        }

        return xMatched;
    }
/*-----------------------------------------------------------*/

/**
 * @brief Calculate the number of bytes needed to write a record.
 *
 * @param[in] pxRecord The record.
 *
 * @return The number of bytes, an upper bound when the record is invalid.
 */
    static size_t prvRecordSize( const DNSRecord_t * pxRecord )
    {
        size_t uxSize = dnsRECORDS_NAME_SIZE( pxRecord->pcName ) + sizeof( DNSRecordFixedFields_t );
        UBaseType_t uxIndex;

        switch( pxRecord->usRecordType ) /* LCOV_EXCL_BR_LINE - unsupported records are not served. */
        {
            case dnsTYPE_A_HOST:
                uxSize += ipSIZE_OF_IPv4_ADDRESS;
                break;

            case dnsTYPE_AAAA_HOST:
                uxSize += ipSIZE_OF_IPv6_ADDRESS;
                break;

            case dnsTYPE_PTR:
                uxSize += dnsRECORDS_NAME_SIZE( pxRecord->xData.pcPtrRecord );
                break;

            case dnsTYPE_SRV:
                uxSize += sizeof( DNSRecordSRVData_t ) + dnsRECORDS_NAME_SIZE( pxRecord->xData.xSrvRecord.pcTarget );
                break;

            case dnsTYPE_TXT:

                /* Each string is preceded by a length byte, and has no terminator. */
                for( uxIndex = 0U; uxIndex < pxRecord->xData.xTxtRecord.uxStringCount; uxIndex++ )
                {
                    uxSize += strlen( pxRecord->xData.xTxtRecord.ppcStrings[ uxIndex ] ) + 1U;
                }

                break;

            default:   /* LCOV_EXCL_LINE - unsupported records are not served. */
                /* MISRA 16.4 Compliance */
                break; /* LCOV_EXCL_LINE */
        }

        return uxSize;
    }
/*-----------------------------------------------------------*/

/**
 * @brief Write a resource record.
 *
 * @param[in] pucWriteHead Where to write the record, with at least
 *                         prvRecordSize( pxRecord ) bytes of space.
 * @param[in] pxRecord The record.
 * @param[in] pxEndPoint The end-point which provides the A or AAAA address.
 *
 * @return The first byte after the record, or NULL when the record is invalid.
 */
    static uint8_t * prvWriteRecord( uint8_t * pucWriteHead,
                                     const DNSRecord_t * pxRecord,
                                     const NetworkEndPoint_t * pxEndPoint )
    {
        uint8_t * pucResult = NULL;
        size_t const uxNameLength = prvWriteName( pucWriteHead, pxRecord->pcName );

        if( uxNameLength != 0U )
        {
            uint8_t * const pucFixedFields = &( pucWriteHead[ uxNameLength ] );
            uint8_t * const pucData = &( pucFixedFields[ sizeof( DNSRecordFixedFields_t ) ] );
            size_t uxDataLength = 0U;
            size_t uxLength;
            UBaseType_t uxIndex;
            BaseType_t xValid = pdTRUE;

            switch( pxRecord->usRecordType ) /* LCOV_EXCL_BR_LINE - unsupported records are not served. */
            {
            #if ( ipconfigUSE_IPv4 != 0 )
                    case dnsTYPE_A_HOST:
                        /* ulIPAddress is in network byte order already. */
                        ( void ) memcpy( pucData, &( pxEndPoint->ipv4_settings.ulIPAddress ), ipSIZE_OF_IPv4_ADDRESS );
                        uxDataLength = ipSIZE_OF_IPv4_ADDRESS;
                        break;
            #endif /* ( ipconfigUSE_IPv4 != 0 ) */

            #if ( ipconfigUSE_IPv6 != 0 )
                    case dnsTYPE_AAAA_HOST:
                        ( void ) memcpy( pucData, pxEndPoint->ipv6_settings.xIPAddress.ucBytes, ipSIZE_OF_IPv6_ADDRESS );
                        uxDataLength = ipSIZE_OF_IPv6_ADDRESS;
                        break;
            #endif /* ( ipconfigUSE_IPv6 != 0 ) */

                case dnsTYPE_PTR:
                    uxDataLength = prvWriteName( pucData, pxRecord->xData.pcPtrRecord );

                    if( uxDataLength == 0U )
                    {
                        xValid = pdFALSE;
                    }

                    break;

                case dnsTYPE_SRV:
                    vSetField16( pucData, DNSRecordSRVData_t, usPriority, 0U );
                    vSetField16( pucData, DNSRecordSRVData_t, usWeight, 0U );
                    vSetField16( pucData, DNSRecordSRVData_t, usPort, pxRecord->xData.xSrvRecord.usPort );
                    uxLength = prvWriteName( &( pucData[ sizeof( DNSRecordSRVData_t ) ] ), pxRecord->xData.xSrvRecord.pcTarget );

                    if( uxLength == 0U )
                    {
                        xValid = pdFALSE;
                    }

                    uxDataLength = sizeof( DNSRecordSRVData_t ) + uxLength;
                    break;

                case dnsTYPE_TXT:

                    for( uxIndex = 0U; uxIndex < pxRecord->xData.xTxtRecord.uxStringCount; uxIndex++ )
                    {
                        const char * pcString = pxRecord->xData.xTxtRecord.ppcStrings[ uxIndex ];

                        uxLength = strlen( pcString );

                        if( uxLength > dnsRECORDS_MAX_TXT_LENGTH )
                        {
                            xValid = pdFALSE;
                            break;
                        }

                        pucData[ uxDataLength ] = ( uint8_t ) uxLength;
                        ( void ) memcpy( &( pucData[ uxDataLength + 1U ] ), pcString, uxLength );
                        uxDataLength += uxLength + 1U;
                    }

                    break;

                default:              /* LCOV_EXCL_LINE - unsupported records are not served. */
                    /* MISRA 16.4 Compliance */
                    xValid = pdFALSE; /* LCOV_EXCL_LINE */
                    break;            /* LCOV_EXCL_LINE */
            }

            /* uxDataLength fits in 16 bits, the whole reply was checked
             * against the MTU in vDNSRecords_HandleQuery(). */
            if( ( xValid == pdTRUE ) && ( uxDataLength <= 0xFFFFU ) ) /* LCOV_EXCL_BR_LINE */
            {
                vSetField16( pucFixedFields, DNSRecordFixedFields_t, usType, pxRecord->usRecordType );
                vSetField16( pucFixedFields, DNSRecordFixedFields_t, usClass, dnsCLASS_IN );
                vSetField32( pucFixedFields, DNSRecordFixedFields_t, ulTTL, dnsLLMNR_TTL_VALUE );
                vSetField16( pucFixedFields, DNSRecordFixedFields_t, usDataLength, ( uint16_t ) uxDataLength );
                pucResult = &( pucData[ uxDataLength ] );
            }
        }

        if( pucResult == NULL )
        {
            FreeRTOS_printf( ( "DNS_Records: invalid record '%s' type %u not served\n",
                               pxRecord->pcName,
                               ( unsigned ) pxRecord->usRecordType ) );
        }

        return pucResult;
    }
/*-----------------------------------------------------------*/

/**
 * @brief Write all records that are marked with the given serve value.
 *        Invalid records are skipped.
 *
 * @param[in] pucWriteHead Where to write the records.
 * @param[in] pxRecords The records.
 * @param[in] uxRecordCount The number of records.
 * @param[in] uxServeRecord dnsRECORD_SERVE_ANSWER or dnsRECORD_SERVE_ADDITIONAL.
 * @param[in] pxEndPoint The end-point which provides the A or AAAA address.
 * @param[in,out] pusWritten Incremented for every record written.
 *
 * @return The first byte after the records written.
 */
    static uint8_t * prvWriteRecords( uint8_t * pucWriteHead,
                                      const DNSRecord_t * pxRecords,
                                      UBaseType_t uxRecordCount,
                                      UBaseType_t uxServeRecord,
                                      const NetworkEndPoint_t * pxEndPoint,
                                      uint16_t * pusWritten )
    {
        uint8_t * pucHead = pucWriteHead;
        UBaseType_t uxIndex;

        for( uxIndex = 0U; uxIndex < uxRecordCount; uxIndex++ )
        {
            const DNSRecord_t * pxRecord = &( pxRecords[ uxIndex ] );

            if( ( pxRecord->uxServeRecord == uxServeRecord ) &&
                ( prvIsServable( pxRecord, pxEndPoint ) == pdTRUE ) )
            {
                uint8_t * pucNext = prvWriteRecord( pucHead, pxRecord, pxEndPoint );

                if( pucNext != NULL )
                {
                    pucHead = pucNext;
                    ( *pusWritten )++;
                }
            }
        }

        return pucHead;
    }
/*-----------------------------------------------------------*/

/**
 * @brief Answer an LLMNR or mDNS query from the application's record table.
 *        The questions section must have been validated by the caller.
 *
 * @param[in] pucUDPPayloadBuffer The DNS query received as a UDP payload.
 * @param[in] uxBufferLength The length of the UDP payload.
 * @param[in] usPort ipLLMNR_PORT or ipMDNS_PORT, other ports are ignored.
 */
    void vDNSRecords_HandleQuery( uint8_t * pucUDPPayloadBuffer,
                                  size_t uxBufferLength,
                                  uint16_t usPort )
    {
        /* The buffer the reply is built in and sent from. It starts as the
         * buffer holding the received query. When network buffers are
         * allocated dynamically it is switched to pxNewBuffer, because the
         * received buffer may be too small for the answers. */
        NetworkBufferDescriptor_t * pxNetworkBuffer;

        /* The larger duplicate of the received buffer, only allocated when
         * network buffers are allocated dynamically. It is owned by this
         * function: vReturnEthernetFrame() is told not to release it, so it
         * is released at the end. The received buffer is released by the
         * caller as usual. */
        NetworkBufferDescriptor_t * pxNewBuffer = NULL;
        const NetworkEndPoint_t * pxEndPoint;
        DNSRecord_t * pxRecords;
        UBaseType_t uxRecordCount = 0U;
        UBaseType_t uxIndex;
        size_t uxQuestionsEnd = 0U;
        size_t uxRetainedLength;
        size_t uxDataLength;
        size_t uxExtraLength = 0U;
        uint8_t * pucDNSPayload = pucUDPPayloadBuffer;
        uint8_t * pucWriteHead;
        uint16_t usAnswers = 0U;
        uint16_t usAdditionalRRs = 0U;

        do
        {
            if( ( uxBufferLength < sizeof( DNSMessage_t ) ) ||
                ( ( usPort != ipLLMNR_PORT ) && ( usPort != ipMDNS_PORT ) ) )
            {
                break;
            }

            pxNetworkBuffer = pxUDPPayloadBuffer_to_NetworkBuffer( pucUDPPayloadBuffer );

            if( ( pxNetworkBuffer == NULL ) || ( pxNetworkBuffer->pxEndPoint == NULL ) )
            {
                FreeRTOS_printf( ( "DNS_Records: pucUDPPayloadBuffer was invalid\n" ) );
                break;
            }

            /* The end-point that received the query, it provides the A and
             * AAAA addresses. */
            pxEndPoint = pxNetworkBuffer->pxEndPoint;

            #if ( ipconfigIPv4_BACKWARD_COMPATIBLE == 1 )
                pxRecords = xApplicationDNSRecordQueryHook( &( uxRecordCount ) );
            #else
                pxRecords = xApplicationDNSRecordQueryHook_Multi( pxEndPoint, &( uxRecordCount ) );
            #endif

            if( ( pxRecords == NULL ) || ( uxRecordCount == 0U ) )
            {
                break;
            }

            for( uxIndex = 0U; uxIndex < uxRecordCount; uxIndex++ )
            {
                pxRecords[ uxIndex ].uxServeRecord = dnsRECORD_SERVE_NO;
            }

            if( prvMatchQuestions( pucDNSPayload, uxBufferLength, pxRecords, uxRecordCount, pxEndPoint, &( uxQuestionsEnd ) ) == pdFALSE )
            {
                break;
            }

            xApplicationDNSRecordsMatchedHook();

            /* An LLMNR response repeats the questions section ( RFC 4795
             * section 2.1.1 ), an mDNS response has no questions ( RFC 6762
             * section 6 ). Anything after the retained part is overwritten. */
            if( usPort == ipLLMNR_PORT )
            {
                uxRetainedLength = uxQuestionsEnd;
            }
            else
            {
                uxRetainedLength = sizeof( DNSMessage_t );
                vSetField16( pucDNSPayload, DNSMessage_t, usQuestions, 0U );
            }

            for( uxIndex = 0U; uxIndex < uxRecordCount; uxIndex++ )
            {
                if( ( pxRecords[ uxIndex ].uxServeRecord != dnsRECORD_SERVE_NO ) &&
                    ( prvIsServable( &( pxRecords[ uxIndex ] ), pxEndPoint ) == pdTRUE ) )
                {
                    uxExtraLength += prvRecordSize( &( pxRecords[ uxIndex ] ) );
                }
            }

            uxDataLength = uxRetainedLength +
                           sizeof( UDPHeader_t ) +
                           sizeof( EthernetHeader_t ) +
                           uxIPHeaderSizePacket( pxNetworkBuffer );

            if( ( uxDataLength + uxExtraLength ) > ( ( size_t ) ipconfigNETWORK_MTU + ipSIZE_OF_ETH_HEADER ) )
            {
                /* The answer does not fit in a single frame. The stack does
                 * not fragment, and drivers copy frames into MTU sized
                 * buffers. */
                FreeRTOS_printf( ( "DNS_Records: answer of %u bytes does not fit in a frame\n",
                                   ( unsigned ) ( uxDataLength + uxExtraLength ) ) );
                break;
            }

            if( xBufferAllocFixedSize == pdFALSE )
            {
                /* Network buffers are allocated dynamically. Setting
                 * 'xDataLength' determines the number of bytes copied. */
                pxNetworkBuffer->xDataLength = uxDataLength;
                pxNewBuffer = pxDuplicateNetworkBufferWithDescriptor( pxNetworkBuffer, uxDataLength + uxExtraLength );

                if( pxNewBuffer == NULL )
                {
                    break;
                }

                /* The DNS payload is at the same position in the duplicate as
                 * in the received buffer. */
                pucDNSPayload = &( pxNewBuffer->pucEthernetBuffer[ pucUDPPayloadBuffer - pxNetworkBuffer->pucEthernetBuffer ] );
                pxNetworkBuffer = pxNewBuffer;
            }
            else
            {
                /* Network buffers are allocated statically, answer in the
                 * received buffer. */
            }

            pucWriteHead = &( pucDNSPayload[ uxRetainedLength ] );
            pucWriteHead = prvWriteRecords( pucWriteHead, pxRecords, uxRecordCount, dnsRECORD_SERVE_ANSWER, pxEndPoint, &( usAnswers ) );

            if( usAnswers == 0U )
            {
                /* None of the matched records could be written. */
                break;
            }

            pucWriteHead = prvWriteRecords( pucWriteHead, pxRecords, uxRecordCount, dnsRECORD_SERVE_ADDITIONAL, pxEndPoint, &( usAdditionalRRs ) );

            /* We leave 'usIdentifier' untouched. */
            if( usPort == ipLLMNR_PORT )
            {
                /* Follow RFC4795 to set QR bit (section 2.1.1) */
                vSetField16( pucDNSPayload, DNSMessage_t, usFlags, dnsLLMNR_FLAGS_IS_RESPONSE );
            }
            else
            {
                /* Follow RFC6762 to set QR bit (section 18.2) and authoritative answer (AA) bit (section 18.4). */
                vSetField16( pucDNSPayload, DNSMessage_t, usFlags, dnsMDNS_FLAGS_IS_RESPONSE );
            }

            vSetField16( pucDNSPayload, DNSMessage_t, usAnswers, usAnswers );
            vSetField16( pucDNSPayload, DNSMessage_t, usAuthorityRRs, 0U );
            vSetField16( pucDNSPayload, DNSMessage_t, usAdditionalRRs, usAdditionalRRs );

            prepareReplyDNSMessage( pxNetworkBuffer, ( BaseType_t ) ( pucWriteHead - pucDNSPayload ) );

            /* This function will fill in the eth addresses and send the packet.
             * xReleaseAfterSend = pdFALSE. */
            vReturnEthernetFrame( pxNetworkBuffer, pdFALSE );
        } while( ipFALSE_BOOL );

        if( pxNewBuffer != NULL )
        {
            vReleaseNetworkBufferAndDescriptor( pxNewBuffer );
        }
    }
/*-----------------------------------------------------------*/

#endif /* ( ipconfigUSE_DNS != 0 ) && ( ipconfigUSE_DNS_RECORDS != 0 ) */
