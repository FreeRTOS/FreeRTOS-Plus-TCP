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

#ifndef FREERTOS_DNS_RECORDS_H
#define FREERTOS_DNS_RECORDS_H

#include "FreeRTOS.h"

#include "FreeRTOS_IP.h"
#include "FreeRTOS_DNS_Globals.h"

/* *INDENT-OFF* */
#ifdef __cplusplus
    extern "C" {
#endif
/* *INDENT-ON* */

#if ( ipconfigUSE_DNS != 0 ) && ( ipconfigUSE_DNS_RECORDS != 0 )

/*
 * Serving application defined DNS records over mDNS / LLMNR.
 *
 * When ipconfigUSE_DNS_RECORDS is enabled, the LLMNR and mDNS responders no
 * longer ask xApplicationDNSQueryHook() whether a name belongs to this device.
 * Instead, they ask the application for a table of records, and answer every
 * question that matches one of them.
 *
 * This can be used to implement DNS-SD (RFC 6763). A minimal example:
 *
 *    static const char * const pcTxtStrings[] =
 *    {
 *        "name=FreeRTOS",
 *        "example=DNS-SD",
 *    };
 *
 *    static DNSRecord_t xDNSRecords[] =
 *    {
 *        { .usRecordType = dnsTYPE_PTR,
 *          .pcName = "_services._dns-sd._udp.local",
 *          .xData.pcPtrRecord = "_myservice._udp.local" },
 *
 *        { .usRecordType = dnsTYPE_PTR,
 *          .pcName = "_myservice._udp.local",
 *          .xData.pcPtrRecord = "instance._myservice._udp.local" },
 *
 *        { .usRecordType = dnsTYPE_SRV,
 *          .pcName = "instance._myservice._udp.local",
 *          .xData.xSrvRecord = { .pcTarget = "myhostname.local", .usPort = 123 } },
 *
 *        { .usRecordType = dnsTYPE_TXT,
 *          .pcName = "instance._myservice._udp.local",
 *          .xData.xTxtRecord = { .ppcStrings = pcTxtStrings, .uxStringCount = 2 } },
 *
 *        { .usRecordType = dnsTYPE_A_HOST,
 *          .pcName = "myhostname.local" },
 *    };
 *
 *    DNSRecord_t * xApplicationDNSRecordQueryHook( UBaseType_t * puxRecordCount )
 *    {
 *        *puxRecordCount = sizeof( xDNSRecords ) / sizeof( xDNSRecords[ 0 ] );
 *        return xDNSRecords;
 *    }
 *
 *    void xApplicationDNSRecordsMatchedHook( void )
 *    {
 *        // RFC 6763 section 12: instance enumeration implies the SRV, TXT and A records.
 *        if( xDNSRecords[ 1 ].uxServeRecord == dnsRECORD_SERVE_ANSWER )
 *        {
 *            xDNSRecords[ 2 ].uxServeRecord |= dnsRECORD_SERVE_ADDITIONAL;
 *            xDNSRecords[ 3 ].uxServeRecord |= dnsRECORD_SERVE_ADDITIONAL;
 *            xDNSRecords[ 4 ].uxServeRecord |= dnsRECORD_SERVE_ADDITIONAL;
 *        }
 *
 *        // An SRV record implies the A record of its target.
 *        if( xDNSRecords[ 2 ].uxServeRecord == dnsRECORD_SERVE_ANSWER )
 *        {
 *            xDNSRecords[ 4 ].uxServeRecord |= dnsRECORD_SERVE_ADDITIONAL;
 *        }
 *    }
 *
 * The address in A and AAAA records is taken from the end-point on which the
 * question was received.
 */

/* Record types, in addition to the ones in FreeRTOS_DNS_Globals.h. */
    #define dnsTYPE_PTR    0x000CU                /**< DNS type PTR (Pointer Record). */
    #define dnsTYPE_TXT    0x0010U                /**< DNS type TXT (Text Record). */
    #define dnsTYPE_SRV    0x0021U                /**< DNS type SRV (Service Record). */

/* Values for DNSRecord_t::uxServeRecord. */

/* Do not serve this record. */
    #define dnsRECORD_SERVE_NO            0U

/* Serve this record as an additional RR.
 * Writing `.uxServeRecord |= dnsRECORD_SERVE_ADDITIONAL` will serve the record
 * as an additional RR only if it was not already being served, and leaves
 * answers unchanged. */
    #define dnsRECORD_SERVE_ADDITIONAL    1U

/* Serve this record as an answer. */
    #define dnsRECORD_SERVE_ANSWER        3U

/** @brief A DNS record that is served by this device. */
    typedef struct xDNSRecord
    {
        uint16_t usRecordType;     /**< dnsTYPE_A_HOST, dnsTYPE_AAAA_HOST, dnsTYPE_PTR, dnsTYPE_SRV or dnsTYPE_TXT. */
        UBaseType_t uxServeRecord; /**< Set by the stack, may be changed in xApplicationDNSRecordsMatchedHook(). */
        const char * pcName;       /**< Dot-separated name of the record, e.g. "myhostname.local". */
        union
        {
            const char * pcPtrRecord; /**< PTR: the dot-separated name pointed to. */
            struct
            {
                const char * pcTarget; /**< SRV: dot-separated host name of the target. */
                uint16_t usPort;       /**< SRV: port number of the service. */
            } xSrvRecord;
            struct
            {
                const char * const * ppcStrings; /**< TXT: strings of at most 255 bytes each. */
                UBaseType_t uxStringCount;       /**< TXT: number of strings. */
            } xTxtRecord;
        } xData;                                 /**< Record data. Unused for A and AAAA records. */
    } DNSRecord_t;

/* Fixed fields that follow the name of a resource record. */
    #include "pack_struct_start.h"
    struct xDNSRecordFixedFields
    {
        uint16_t usType;       /**< Type of the Resource record. */
        uint16_t usClass;      /**< Class of the Resource record. */
        uint32_t ulTTL;        /**< Seconds till this entry can be cached. */
        uint16_t usDataLength; /**< Length of the data in this record. */
    }
    #include "pack_struct_end.h"
    typedef struct xDNSRecordFixedFields DNSRecordFixedFields_t;

/* Data of an SRV record, followed by the name of the target. */
    #include "pack_struct_start.h"
    struct xDNSRecordSRVData
    {
        uint16_t usPriority; /**< Priority of the target. */
        uint16_t usWeight;   /**< Weight of the target. */
        uint16_t usPort;     /**< Port of the service. */
    }
    #include "pack_struct_end.h"
    typedef struct xDNSRecordSRVData DNSRecordSRVData_t;

/*
 * The following functions must be provided by the application.
 *
 * xApplicationDNSRecordQueryHook( _Multi ) returns the table of records to
 * serve, and its length in *puxRecordCount. The table must remain valid, the
 * stack writes to the uxServeRecord fields.
 *
 * xApplicationDNSRecordsMatchedHook() is called after the questions have been
 * matched against the table, when at least one record will be answered. It
 * may mark more records with dnsRECORD_SERVE_ADDITIONAL or
 * dnsRECORD_SERVE_ANSWER.
 */
    #if ( ipconfigIPv4_BACKWARD_COMPATIBLE == 1 )
        /* misra_c_2012_rule_8_6_violation */
        extern DNSRecord_t * xApplicationDNSRecordQueryHook( UBaseType_t * puxRecordCount );
    #else
        /* misra_c_2012_rule_8_6_violation */
        extern DNSRecord_t * xApplicationDNSRecordQueryHook_Multi( const struct xNetworkEndPoint * pxEndPoint,
                                                                   UBaseType_t * puxRecordCount );
    #endif

    /* misra_c_2012_rule_8_6_violation */
    extern void xApplicationDNSRecordsMatchedHook( void );

/*
 * Answer an LLMNR or mDNS query from the application's DNS record table.
 * Called by DNS_ParseDNSReply() for every query it received.
 */
    void vDNSRecords_HandleQuery( uint8_t * pucUDPPayloadBuffer,
                                  size_t uxBufferLength,
                                  uint16_t usPort );

#endif /* ( ipconfigUSE_DNS != 0 ) && ( ipconfigUSE_DNS_RECORDS != 0 ) */

/* *INDENT-OFF* */
#ifdef __cplusplus
    } /* extern "C" */
#endif
/* *INDENT-ON* */

#endif /* FREERTOS_DNS_RECORDS_H */
