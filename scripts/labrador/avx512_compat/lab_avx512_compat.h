/*
 * AVX-512 compatibility shim for building Lemur+'s LaBRADOR backend
 * (labrador/*.c at Lemur+ commit 8b9b1be) on an x86-64 CPU with AVX2 + AES-NI
 * but no AVX-512, e.g. Rosetta 2 on Apple silicon or a Zen 3 host.
 *
 * Force-included before every C source (-include). The AVX2 assembly
 * (ntt.S, invntt.S) is untouched and runs natively. AVX-512 intrinsics come
 * from SIMDe v0.8.2 (native aliases); the 13 that SIMDe 0.8.2 lacks are
 * implemented below lane by lane from Intel's documented semantics.
 *
 * Correctness gate: the shape benchmark proves and then verifies every
 * statement, and the four published Lemur+ one-hop proof sizes must be
 * reproduced exactly. Timings from such a build are emulation timings.
 */
#ifndef LAB_AVX512_COMPAT_H
#define LAB_AVX512_COMPAT_H
#ifndef __ASSEMBLER__  /* the .S files are preprocessed with the same flags */

#include <immintrin.h>
#include <stdint.h>
#include <string.h>

#define SIMDE_ENABLE_NATIVE_ALIASES
#include "simde/x86/avx512.h"

#define LAB_INL static inline __attribute__((always_inline, unused))

/* ---- per-128-bit-lane AES (VAES) via AES-NI ---- */
LAB_INL __m512i lab_mm512_aesenc_epi128(__m512i a, __m512i k) {
  __m128i x[4], y[4];
  memcpy(x, &a, 64); memcpy(y, &k, 64);
  for (int i = 0; i < 4; i++) x[i] = _mm_aesenc_si128(x[i], y[i]);
  memcpy(&a, x, 64); return a;
}
LAB_INL __m512i lab_mm512_aesenclast_epi128(__m512i a, __m512i k) {
  __m128i x[4], y[4];
  memcpy(x, &a, 64); memcpy(y, &k, 64);
  for (int i = 0; i < 4; i++) x[i] = _mm_aesenclast_si128(x[i], y[i]);
  memcpy(&a, x, 64); return a;
}

/* ---- per-128-bit-lane byte align: (a_lane:b_lane) >> 8*imm ---- */
LAB_INL __m512i lab_mm512_alignr_epi8(__m512i a, __m512i b, int imm) {
  uint8_t x[64], y[64], r[64];
  memcpy(x, &a, 64); memcpy(y, &b, 64);
  for (int l = 0; l < 4; l++)
    for (int j = 0; j < 16; j++) {
      int s = j + imm;
      r[16*l + j] = s < 16 ? y[16*l + s] : (s < 32 ? x[16*l + s - 16] : 0);
    }
  memcpy(&a, r, 64); return a;
}

LAB_INL __m512i lab_mm512_broadcast_i64x2(__m128i a) {
  __m128i x[4] = {a, a, a, a}; __m512i r; memcpy(&r, x, 64); return r;
}

LAB_INL __m512i lab_mm512_cvtepi32_epi64(__m256i a) {
  int32_t x[8]; int64_t r[8]; __m512i o;
  memcpy(x, &a, 32); for (int i = 0; i < 8; i++) r[i] = x[i];
  memcpy(&o, r, 64); return o;
}
LAB_INL __m512i lab_mm512_cvtepu32_epi64(__m256i a) {
  uint32_t x[8]; uint64_t r[8]; __m512i o;
  memcpy(x, &a, 32); for (int i = 0; i < 8; i++) r[i] = x[i];
  memcpy(&o, r, 64); return o;
}
LAB_INL __m512i lab_mm512_cvtepu8_epi32(__m128i a) {
  uint8_t x[16]; uint32_t r[16]; __m512i o;
  memcpy(x, &a, 16); for (int i = 0; i < 16; i++) r[i] = x[i];
  memcpy(&o, r, 64); return o;
}
LAB_INL __m512i lab_mm512_cvtepu8_epi64(__m128i a) {
  uint8_t x[16]; uint64_t r[8]; __m512i o;
  memcpy(x, &a, 16); for (int i = 0; i < 8; i++) r[i] = x[i];
  memcpy(&o, r, 64); return o;
}

LAB_INL __m512i lab_mm512_mask_sub_epi16(__m512i src, __mmask32 k, __m512i a, __m512i b) {
  int16_t s[32], x[32], y[32];
  memcpy(s, &src, 64); memcpy(x, &a, 64); memcpy(y, &b, 64);
  for (int i = 0; i < 32; i++)
    if ((k >> i) & 1) s[i] = (int16_t)(uint16_t)((uint16_t)x[i] - (uint16_t)y[i]);
  memcpy(&src, s, 64); return src;
}

LAB_INL __m512 lab_mm512_moveldup_ps(__m512 a) {
  uint32_t x[16]; __m512 o;
  memcpy(x, &a, 64); for (int i = 0; i < 16; i += 2) x[i + 1] = x[i];
  memcpy(&o, x, 64); return o;
}

LAB_INL __m512i lab_mm512_mulhi_epu16(__m512i a, __m512i b) {
  uint16_t x[32], y[32];
  memcpy(x, &a, 64); memcpy(y, &b, 64);
  for (int i = 0; i < 32; i++) x[i] = (uint16_t)(((uint32_t)x[i] * y[i]) >> 16);
  memcpy(&a, x, 64); return a;
}

LAB_INL __m512i lab_mm512_srai_epi64(__m512i a, unsigned int imm) {
  int64_t x[8];
  memcpy(x, &a, 64);
  unsigned int s = imm > 63 ? 63 : imm;
  for (int i = 0; i < 8; i++) x[i] = x[i] >> s;  /* GCC: arithmetic shift */
  memcpy(&a, x, 64); return a;
}

LAB_INL __m128i lab_mm256_extracti64x2_epi64(__m256i a, int imm) {
  __m128i x[2]; memcpy(x, &a, 32); return x[imm & 1];
}

LAB_INL __mmask32 lab_cvtu32_mask32(uint32_t a) { return (__mmask32)a; }
LAB_INL uint32_t lab_cvtmask32_u32(__mmask32 a) { return (uint32_t)a; }

#undef _mm512_aesenc_epi128
#undef _mm512_aesenclast_epi128
#undef _mm512_alignr_epi8
#undef _mm512_broadcast_i64x2
#undef _mm512_cvtepi32_epi64
#undef _mm512_cvtepu32_epi64
#undef _mm512_cvtepu8_epi32
#undef _mm512_cvtepu8_epi64
#undef _mm512_mask_sub_epi16
#undef _mm512_moveldup_ps
#undef _mm512_mulhi_epu16
#undef _mm512_srai_epi64
#undef _mm256_extracti64x2_epi64
#define _mm512_aesenc_epi128(a, k) lab_mm512_aesenc_epi128((a), (k))
#define _mm512_aesenclast_epi128(a, k) lab_mm512_aesenclast_epi128((a), (k))
#define _mm512_alignr_epi8(a, b, i) lab_mm512_alignr_epi8((a), (b), (i))
#define _mm512_broadcast_i64x2(a) lab_mm512_broadcast_i64x2((a))
#define _mm512_cvtepi32_epi64(a) lab_mm512_cvtepi32_epi64((a))
#define _mm512_cvtepu32_epi64(a) lab_mm512_cvtepu32_epi64((a))
#define _mm512_cvtepu8_epi32(a) lab_mm512_cvtepu8_epi32((a))
#define _mm512_cvtepu8_epi64(a) lab_mm512_cvtepu8_epi64((a))
#define _mm512_mask_sub_epi16(s, k, a, b) lab_mm512_mask_sub_epi16((s), (k), (a), (b))
#define _mm512_moveldup_ps(a) lab_mm512_moveldup_ps((a))
#define _mm512_mulhi_epu16(a, b) lab_mm512_mulhi_epu16((a), (b))
#define _mm512_srai_epi64(a, i) lab_mm512_srai_epi64((a), (i))
#define _mm256_extracti64x2_epi64(a, i) lab_mm256_extracti64x2_epi64((a), (i))
#undef _cvtu32_mask32
#undef _cvtmask32_u32
#define _cvtu32_mask32(a) lab_cvtu32_mask32((a))
#define _cvtmask32_u32(a) lab_cvtmask32_u32((a))

#endif /* __ASSEMBLER__ */
#endif
