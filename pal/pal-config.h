// Configuration under which mimalloc is verified with PAL (force-included via --include).
// Release build, no security mitigations, no statistics/tracking/sampling, 64-bit Linux.
#pragma once
#define MI_SECURE     0
#define MI_DEBUG      0
#define MI_STATS      0
#define MI_PADDING    0
#define MI_GUARDED    0
#define MI_PROFILE    0
#define MI_SAMPLE     0
#define MI_TRACK_VALGRIND 0
#define MI_TRACK_ASAN 0
#define MI_TRACK_ETW  0
#define MI_ENCODE_FREELIST 0
#define MI_QSBR       0
#define MI_MTE        0
#define MI_PAC        0
#define NDEBUG        1
