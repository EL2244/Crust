import Isa.A64.Decode
import Isa.Sem
/-! # One word of each shape of instruction that the notes use: the decoder reads it, and the model gives it a meaning -/
namespace Isa.A64

def samples : List Nat := [
  0x4ea0bbff,  -- abs v31.4s, v31.4s
  0x9a0c03ec,  -- adc x12, xzr, x12
  0x9a1e039c,  -- adc x28, x28, x30
  0x9a1f03de,  -- adc x30, x30, xzr
  0x9a1f03fe,  -- adc x30, xzr, xzr
  0xba1f03d7,  -- adcs x23, x30, xzr
  0xba1e039c,  -- adcs x28, x28, x30
  0xba1f01ff,  -- adcs xzr, x15, xzr
  0x914037ff,  -- add sp, sp, #0xd, lsl #12
  0x913e03ff,  -- add sp, sp, #0xf80
  0x4e7f87f4,  -- add v20.8h, v31.8h, v31.8h
  0x0ebd879c,  -- add v28.2s, v28.2s, v29.2s
  0x4e3f847d,  -- add v29.16b, v3.16b, v31.16b
  0x0e3387be,  -- add v30.8b, v29.8b, v19.8b
  0x4eff87ff,  -- add v31.2d, v31.2d, v31.2d
  0x4ebf87ff,  -- add v31.4s, v31.4s, v31.4s
  0x113ffc00,  -- add w0, w0, #0xfff
  0x11600042,  -- add w2, w2, #0x800, lsl #12
  0x0b1b0185,  -- add w5, w12, w27
  0x913ffc00,  -- add x0, x0, #0xfff
  0x8b5e1a61,  -- add x1, x19, x30, lsr #6
  0x913fc3ea,  -- add x10, sp, #0xff0
  0x8b1107f3,  -- add x19, xzr, x17, lsl #1
  0x8b254cd5,  -- add x21, x6, w5, uxtw #3
  0x91402bfc,  -- add x28, sp, #0xa, lsl #12
  0x8b1e779c,  -- add x28, x28, x30, lsl #29
  0x8b1e03de,  -- add x30, x30, x30
  0x8b9eeaa5,  -- add x5, x21, x30, asr #58
  0x914c54c7,  -- add x7, x6, #0x315, lsl #12
  0x8b1603e9,  -- add x9, xzr, x22
  0x04c00bd1,  -- add z17.d, p2/m, z17.d, z30.d
  0x04ff03e8,  -- add z8.d, z31.d, z31.d
  0x0e67439b,  -- addhn v27.4h, v28.4s, v7.4s
  0x4e3fbf55,  -- addp v21.16b, v26.16b, v31.16b
  0x4efabf55,  -- addp v21.2d, v26.2d, v26.2d
  0xab1e06d6,  -- adds x22, x22, x30, lsl #1
  0xab1f03f7,  -- adds x23, xzr, xzr
  0xab1e039e,  -- adds x30, x28, x30
  0xb1000587,  -- adds x7, x12, #0x1
  0x30efbe34,  -- adr x20, 0xfffffffffffe6905
  0x04ffaf32,  -- adr z18.d, [z25.d, z31.d, lsl #3]
  0x9000001c,  -- adrp x28, 0x0
  0x4e284bd3,  -- aese v19.16b, v30.16b
  0x4e286b7b,  -- aesmc v27.16b, v27.16b
  0x927bea3f,  -- and sp, x17, #0xffffffffffffffe0
  0x4e3f1fca,  -- and v10.16b, v30.16b, v31.16b
  0x0e3d1f9c,  -- and v28.8b, v28.8b, v29.8b
  0x0a1a0021,  -- and w1, w1, w26
  0x12007590,  -- and w16, w12, #0x3fffffff
  0x927ff9f1,  -- and x17, x15, #0xfffffffffffffffe
  0x8a1e017b,  -- and x27, x11, x30
  0x058205ff,  -- and z31.d, z31.d, #0xffffffffffff
  0x937fff75,  -- asr x21, x27, #63
  0xd50323bf,  -- autiasp
  0x17fffffc,  -- b 0x694
  0x54fff640,  -- b.eq 0x464
  0x54fffeaa,  -- b.ge 0xe90
  0x54fffe2c,  -- b.gt 0x82dc
  0x54ffff88,  -- b.hi 0x10
  0x54001d62,  -- b.hs 0xad24
  0x54ffffa3,  -- b.lo 0x2c68
  0x540031c9,  -- b.ls 0x1aaa4
  0x5400024b,  -- b.lt 0x8328
  0x54000204,  -- b.mi 0xd28
  0x54ffffc1,  -- b.ne 0x2c
  0xce3f40bf,  -- bcax v31.16b, v5.16b, v31.16b, v16.16b
  0xb3607ed7,  -- bfi x23, x22, #32, #32
  0x25024011,  -- bic p1.b, p0/z, p0.b, p2.b
  0x2f06741c,  -- bic v28.2s, #0xc0, lsl #24
  0x6f07b61d,  -- bic v29.8h, #0xf0, lsl #8
  0x6f0777e3,  -- bic v3.4s, #0xff, lsl #24
  0x4e7f1f89,  -- bic v9.16b, v28.16b, v31.16b
  0x8a3e0154,  -- bic x20, x10, x30
  0x8afef108,  -- bic x8, x8, x30, ror #60
  0x6efc1de6,  -- bif v6.16b, v15.16b, v28.16b
  0x6ebf1fc1,  -- bit v1.16b, v30.16b, v31.16b
  0x97ffffc6,  -- bl 0x24ec
  0xd63f0120,  -- blr x9
  0xd503245f,  -- bti c
  0x45c0dfbd,  -- cadd z29.d, z29.d, z29.d, #270
  0x35ffec49,  -- cbnz w9, 0xa80
  0xb5ffffc1,  -- cbnz x1, 0xefec
  0xb4fff943,  -- cbz x3, 0x590
  0xfa401b40,  -- ccmp x26, #0x0, #0x0, ne
  0xfa4038a4,  -- ccmp x5, #0x0, #0x4, lo
  0xfa4820e2,  -- ccmp x7, x8, #0x2, hs
  0xfa4c1104,  -- ccmp x8, x12, #0x4, ne
  0x9a840484,  -- cinc x4, x4, ne
  0x9a8784e7,  -- cinc x7, x7, ls
  0xda8f11ef,  -- cinv x15, x15, eq
  0xda903211,  -- cinv x17, x16, hs
  0xda910231,  -- cinv x17, x17, ne
  0xda98a317,  -- cinv x23, x24, lt
  0xda9a535a,  -- cinv x26, x26, mi
  0xda9e23de,  -- cinv x30, x30, lo
  0xdac01210,  -- clz x16, x16
  0x4ea09a56,  -- cmeq v22.4s, v18.4s, #0
  0x6e378ebb,  -- cmeq v27.16b, v21.16b, v23.16b
  0x4ebf3f9a,  -- cmge v26.4s, v28.4s, v31.4s
  0x6e7d3411,  -- cmhi v17.8h, v0.8h, v29.8h
  0x6e3d349e,  -- cmhi v30.16b, v4.16b, v29.16b
  0x6ebf369f,  -- cmhi v31.4s, v20.4s, v31.4s
  0x6e623fbd,  -- cmhs v29.8h, v29.8h, v2.8h
  0xb10007df,  -- cmn x30, #0x1
  0x6b05005f,  -- cmp w2, w5
  0x710058bf,  -- cmp w5, #0x16
  0xeb1c01df,  -- cmp x14, x28
  0xf13f835f,  -- cmp x26, #0xfe0
  0xeb1f039f,  -- cmp x28, xzr
  0xeb1f03ff,  -- cmp xzr, xzr
  0x4ef98f30,  -- cmtst v16.2d, v25.2d, v25.2d
  0x4e3f8eb5,  -- cmtst v21.16b, v21.16b, v31.16b
  0x4e7d8fff,  -- cmtst v31.8h, v31.8h, v29.8h
  0xda98d716,  -- cneg x22, x24, gt
  0xda9e27de,  -- cneg x30, x30, lo
  0xda8504a5,  -- cneg x5, x5, ne
  0x0e205b37,  -- cnt v23.8b, v25.8b
  0x4e205bfa,  -- cnt v26.16b, v31.16b
  0x9a9f0300,  -- csel x0, x24, xzr, eq
  0x9a9f120f,  -- csel x15, x16, xzr, ne
  0x9a9013f0,  -- csel x16, xzr, x16, ne
  0x9a9f13f1,  -- csel x17, xzr, xzr, ne
  0x9a98a295,  -- csel x21, x20, x24, ge
  0x9a98d1d6,  -- csel x22, x14, x24, le
  0x9a9c037c,  -- csel x28, x27, x28, eq
  0x9a9c139c,  -- csel x28, x28, x28, ne
  0x9a9e03fe,  -- csel x30, xzr, x30, eq
  0x9a8d5184,  -- csel x4, x12, x13, pl
  0x9a9e3286,  -- csel x6, x20, x30, lo
  0x9a8880e8,  -- csel x8, x7, x8, hi
  0x9a912108,  -- csel x8, x8, x17, hs
  0x1a9f37ee,  -- cset w14, hs
  0x1a9f87ef,  -- cset w15, ls
  0x1a9f07f3,  -- cset w19, ne
  0x1a9f17f8,  -- cset w24, eq
  0x1a9f27f8,  -- cset w24, lo
  0x1a9f97e8,  -- cset w8, hi
  0x9a9f07ee,  -- cset x14, ne
  0x9a9f37fe,  -- cset x30, hs
  0x9a9f27fe,  -- cset x30, lo
  0x5a9f33fe,  -- csetm w30, hs
  0x5a9f23fe,  -- csetm w30, lo
  0xda9f13f6,  -- csetm x22, eq
  0xda9f33fc,  -- csetm x28, hs
  0xda9f23fe,  -- csetm x30, lo
  0x9a98a6ad,  -- csinc x13, x21, x24, ge
  0xda9051ad,  -- csinv x13, x13, x16, pl
  0xd503379f,  -- dsb nsh
  0x4e040f80,  -- dup v0.4s, w28
  0x4e010db0,  -- dup v16.16b, w13
  0x4e1e0611,  -- dup v17.8h, v16.h[7]
  0x4e0407d2,  -- dup v18.4s, v30.s[0]
  0x0e040dbb,  -- dup v27.2s, w13
  0x4e080fbd,  -- dup v29.2d, x29
  0x0e1405fe,  -- dup v30.2s, v15.s[2]
  0x4e1807ff,  -- dup v31.2d, v31.d[1]
  0x4e020da6,  -- dup v6.8h, w13
  0xcafbcb5a,  -- eon x26, x26, x27, ror #50
  0xca300108,  -- eon x8, x8, x16
  0x2e301fe3,  -- eor v3.8b, v31.8b, v16.8b
  0x6e3f1fff,  -- eor v31.16b, v31.16b, v31.16b
  0x5200f1ce,  -- eor w14, w14, #0x55555555
  0x4a050084,  -- eor w4, w4, w5
  0xca0e388e,  -- eor x14, x4, x14, lsl #14
  0xca9afdaf,  -- eor x15, x13, x26, asr #63
  0xd27f0273,  -- eor x19, x19, #0x2
  0xcadefdbe,  -- eor x30, x13, x30, ror #63
  0xca1e03be,  -- eor x30, x29, x30
  0xca5a6349,  -- eor x9, x26, x26, lsr #24
  0xce1d3174,  -- eor3 v20.16b, v11.16b, v29.16b, v12.16b
  0x6e1f6349,  -- ext v9.16b, v26.16b, v31.16b, #0xc
  0x93deeb6e,  -- extr x14, x27, x30, #0x3a
  0x93dea3e6,  -- extr x6, xzr, x30, #0x28
  0x9e6700a2,  -- fmov d2, x5
  0x9e66036c,  -- fmov x12, d27
  0xd5033fdf,  -- isb
  0x4cdf2021,  -- ld1 { v1.16b, v2.16b, v3.16b, v4.16b }, [x1], #64
  0x4cdf2c30,  -- ld1 { v16.2d, v17.2d, v18.2d, v19.2d }, [x1], #64
  0x4cdf6033,  -- ld1 { v19.16b, v20.16b, v21.16b }, [x1], #48
  0x4c40ac34,  -- ld1 { v20.2d, v21.2d }, [x1]
  0x4cdfac54,  -- ld1 { v20.2d, v21.2d }, [x2], #32
  0x0c407494,  -- ld1 { v20.4h }, [x4]
  0x4c40a025,  -- ld1 { v5.16b, v6.16b }, [x1]
  0x4d408427,  -- ld1 { v7.d }[1], [x1]
  0x4d40c17a,  -- ld1r { v26.16b }, [x11]
  0x4d40cc88,  -- ld1r { v8.2d }, [x4]
  0x4cdf8436,  -- ld2 { v22.8h, v23.8h }, [x1], #32
  0x4cdf4022,  -- ld3 { v2.16b, v3.16b, v4.16b }, [x1], #48
  0x6d7f3fae,  -- ldp d14, d15, [x29, #-0x10]
  0x6d407854,  -- ldp d20, d30, [x2]
  0x6d5b67f8,  -- ldp d24, d25, [sp, #0x1b0]
  0x6d4027e8,  -- ldp d8, d9, [sp]
  0x6cc427e8,  -- ldp d8, d9, [sp], #0x40
  0xad7f0460,  -- ldp q0, q1, [x3, #-0x20]
  0xad407fef,  -- ldp q15, q31, [sp]
  0xad407e35,  -- ldp q21, q31, [x17]
  0xacc16538,  -- ldp q24, q25, [x9], #0x20
  0xad5fffe5,  -- ldp q5, q31, [sp, #0x3f0]
  0x297c6413,  -- ldp w19, w25, [x0, #-0x20]
  0xa97f3c0e,  -- ldp x14, x15, [x0, #-0x10]
  0xa8c1414f,  -- ldp x15, x16, [x10], #0x10
  0xa8ca53f3,  -- ldp x19, x20, [sp], #0xa0
  0xa95fdff9,  -- ldp x25, x23, [sp, #0x1f8]
  0xa94078b9,  -- ldp x25, x30, [x5]
  0xa9407bfd,  -- ldp x29, x30, [sp]
  0x697f7953,  -- ldpsw x19, x30, [x10, #-0x8]
  0x69406d43,  -- ldpsw x3, x27, [x10]
  0x3c40245f,  -- ldr b31, [x2], #0x2
  0xfd459391,  -- ldr d17, [x28, #0xb20]
  0xfd400273,  -- ldr d19, [x19]
  0xfd47f7f4,  -- ldr d20, [sp, #0xfe8]
  0xfc6f7898,  -- ldr d24, [x4, x15, lsl #3]
  0xfd4003fe,  -- ldr d30, [sp]
  0x3dea804e,  -- ldr q14, [x2, #0xaa00]
  0x3cf178b0,  -- ldr q16, [x5, x17, lsl #4]
  0x3dca23f2,  -- ldr q18, [sp, #0x2880]
  0x3cef68b3,  -- ldr q19, [x5, x15]
  0x3dc0039e,  -- ldr q30, [x28]
  0x3dc003ff,  -- ldr q31, [sp]
  0x3cc105a7,  -- ldr q7, [x13], #0x10
  0xbd407035,  -- ldr s21, [x1, #0x70]
  0xbd40007e,  -- ldr s30, [x3]
  0xbc6e683f,  -- ldr s31, [x1, x14]
  0xb87b7b41,  -- ldr w1, [x26, x27, lsl #2]
  0xb840342d,  -- ldr w13, [x1], #0x3
  0xb94001ce,  -- ldr w14, [x14]
  0xb9407f82,  -- ldr w2, [x28, #0x7c]
  0xb944dbf9,  -- ldr w25, [sp, #0x4d8]
  0xf8616be1,  -- ldr x1, [sp, x1]
  0xf94613ed,  -- ldr x13, [sp, #0xc20]
  0xf8616802,  -- ldr x2, [x0, x1]
  0xf97fcc57,  -- ldr x23, [x2, #0x7f98]
  0xf85f8e7a,  -- ldr x26, [x19, #-0x8]!
  0xf940039b,  -- ldr x27, [x28]
  0xf87b7b43,  -- ldr x3, [x26, x27, lsl #3]
  0xf94003fe,  -- ldr x30, [sp]
  0xf84507fe,  -- ldr x30, [sp], #0x50
  0xf8408765,  -- ldr x5, [x27], #0x8
  0x3940a3e3,  -- ldrb w3, [sp, #0x28]
  0x387b6b43,  -- ldrb w3, [x26, x27]
  0x39688405,  -- ldrb w5, [x0, #0xa21]
  0x38401429,  -- ldrb w9, [x1], #0x1
  0x394002a9,  -- ldrb w9, [x21]
  0x79444f80,  -- ldrh w0, [x28, #0x226]
  0x787b7b41,  -- ldrh w1, [x26, x27, lsl #1]
  0x7940013b,  -- ldrh w27, [x9]
  0xb9829815,  -- ldrsw x21, [x0, #0x298]
  0xb980015c,  -- ldrsw x28, [x10]
  0xb9869fe5,  -- ldrsw x5, [sp, #0x69c]
  0xfc4843fe,  -- ldur d30, [sp, #0x84]
  0xfc40c027,  -- ldur d7, [x1, #0xc]
  0x3ccf83f2,  -- ldur q18, [sp, #0xf8]
  0x3cc00056,  -- ldur q22, [x2]
  0x3cdfc0fe,  -- ldur q30, [x7, #-0x4]
  0xf85f80ae,  -- ldur x14, [x5, #-0x8]
  0xf8400237,  -- ldur x23, [x17]
  0xf85f83fd,  -- ldur x29, [sp, #-0x8]
  0x785f812a,  -- ldurh w10, [x9, #-0x8]
  0x1ada22e1,  -- lsl w1, w23, w26
  0x531f7802,  -- lsl w2, w0, #1
  0x9adb2340,  -- lsl x0, x26, x27
  0xd37ffbde,  -- lsl x30, x30, #1
  0x04f39fff,  -- lsl z31.d, z31.d, #0x33
  0x531f7c00,  -- lsr w0, w0, #31
  0x1ad62421,  -- lsr w1, w1, w22
  0x9adb2743,  -- lsr x3, x26, x27
  0xd37fffde,  -- lsr x30, x30, #63
  0x1b184ec5,  -- madd w5, w22, w24, w19
  0x9b1e6534,  -- madd x20, x9, x30, x25
  0x2fbd000b,  -- mla v11.2s, v0.2s, v29.s[1]
  0x4e7e9630,  -- mla v16.8h, v17.8h, v30.8h
  0x6f7f083f,  -- mla v31.8h, v1.8h, v15.h[7]
  0x4ebf97a5,  -- mla v5.4s, v29.4s, v31.4s
  0x04df43fd,  -- mla z29.d, p0/m, z31.d, z31.d
  0x2fbf41ac,  -- mls v12.2s, v13.2s, v31.s[1]
  0x6f4843f4,  -- mls v20.8h, v31.8h, v8.h[0]
  0x6ea097f7,  -- mls v23.4s, v31.4s, v0.4s
  0x6f8343fe,  -- mls v30.4s, v31.4s, v3.s[0]
  0x5e180740,  -- mov d0, v26.d[1]
  0x910003bf,  -- mov sp, x29
  0x4e181fef,  -- mov v15.d[1], xzr
  0x6e1847b4,  -- mov v20.d[1], v29.d[1]
  0x6e1f7694,  -- mov v20.b[15], v20.b[14]
  0x4e181f98,  -- mov v24.d[1], x28
  0x4e1c1eda,  -- mov v26.s[3], w22
  0x4ebf1ffe,  -- mov v30.16b, v31.16b
  0x2a0c03ed,  -- mov w13, w12
  0x529fffee,  -- mov w14, #0xffff
  0x0e143c2e,  -- mov w14, v1.s[2]
  0xaa1e03ef,  -- mov x15, x30
  0xaa1f03fb,  -- mov x27, xzr
  0x910003fd,  -- mov x29, sp
  0x4e183e9e,  -- mov x30, v20.d[1]
  0xd2f00006,  -- mov x6, #-0x8000000000000000
  0x047f33ef,  -- mov z15.d, z31.d
  0x052823f5,  -- mov z21.d, d31
  0x053823f9,  -- mov z25.d, z31.d[1]
  0x05ffcbbf,  -- mov z31.d, p2/m, z29.d
  0x0f000450,  -- movi v16.2s, #0x2
  0x4f00c5f0,  -- movi v16.4s, #0xf, msl #8
  0x0f00e590,  -- movi v16.8b, #0xc
  0x4f07e7f1,  -- movi v17.16b, #0xff
  0x6f07e7fc,  -- movi v28.2d, #0xffffffffffffffff
  0x0f01641d,  -- movi v29.2s, #0x20, lsl #24
  0x4f00661f,  -- movi v31.4s, #0x10, lsl #24
  0x4f0187e5,  -- movi v5.8h, #0x3f
  0x72ab02c9,  -- movk w9, #0x5816, lsl #16
  0xf2ffffed,  -- movk x13, #0xffff, lsl #48
  0x0420bff4,  -- movprfx z20, z31
  0xd53b42ab,  -- mrs x11, DIT
  0xd503415f,  -- msr DIT, #0x1
  0xd51b42be,  -- msr DIT, x30
  0xd51b443f,  -- msr FPSR, xzr
  0x9b19ceda,  -- msub x26, x22, x25, x19
  0x4e7f9f8b,  -- mul v11.8h, v28.8h, v31.8h
  0x4f6d8153,  -- mul v19.8h, v10.8h, v13.h[2]
  0x4f9f8a35,  -- mul v21.4s, v17.4s, v31.s[2]
  0x0ebf9fd9,  -- mul v25.2s, v30.2s, v31.2s
  0x4ebf9fde,  -- mul v30.4s, v30.4s, v31.4s
  0x0f9f83c4,  -- mul v4.2s, v30.2s, v31.s[0]
  0x1b1a7c41,  -- mul w1, w2, w26
  0x9b1e7fdc,  -- mul x28, x30, x30
  0x9b107ffc,  -- mul x28, xzr, x16
  0x04ff6330,  -- mul z16.d, z25.d, z31.d
  0x6e205b7b,  -- mvn v27.16b, v27.16b
  0xaa3a03f0,  -- mvn x16, x26
  0x6ee0bbeb,  -- neg v11.2d, v31.2d
  0x6e60bbfa,  -- neg v26.8h, v31.8h
  0x6ea0bbff,  -- neg v31.4s, v31.4s
  0xcb090bf0,  -- neg x16, x9, lsl #2
  0xcb1e03fc,  -- neg x28, x30
  0x04d7a3ff,  -- neg z31.d, p0/m, z31.d
  0xeb0c03ee,  -- negs x14, x12
  0xda1f03fe,  -- ngc x30, xzr
  0xfa1f03ff,  -- ngcs xzr, xzr
  0xd503201f,  -- nop
  0xaafc5364,  -- orn x4, x27, x28, ror #20
  0xaa350009,  -- orn x9, x0, x21
  0x4ebf1f48,  -- orr v8.16b, v26.16b, v31.16b
  0x2a190318,  -- orr w24, w24, w25
  0xaa55614a,  -- orr x10, x10, x21, lsr #24
  0xb27f07f3,  -- orr x19, xzr, #0x6
  0xaa1e0203,  -- orr x3, x16, x30
  0xaa1efec3,  -- orr x3, x22, x30, lsl #63
  0xb27f0129,  -- orr x9, x9, #0x2
  0xaa8a8129,  -- orr x9, x9, x10, asr #32
  0xd503233f,  -- paciasp
  0x2518e402,  -- pfalse p2.b
  0xf9bff202,  -- prfm pldl2keep, [x16, #0x7fe0]
  0xf9800202,  -- prfm pldl2keep, [x16]
  0x25d8e040,  -- ptrue p0.d, vl2
  0x25d8e022,  -- ptrue p2.d, vl1
  0xce7f8f61,  -- rax1 v1.2d, v27.2d, v31.2d
  0xdac0016b,  -- rbit x11, x11
  0x04bf5029,  -- rdvl x9, #0x1
  0xd65f03c0,  -- ret
  0xdac00e31,  -- rev x17, x17
  0x4ea00bff,  -- rev64 v31.4s, v31.4s
  0x93deb7d8,  -- ror x24, x30, #0x2d
  0x0f2a8fea,  -- rshrn v10.2s, v31.2d, #0x16
  0x4f2a8f52,  -- rshrn2 v18.4s, v26.2d, #0x16
  0x0ebf13b3,  -- saddw v19.2d, v29.2d, v31.2s
  0x0e7f10f8,  -- saddw v24.4s, v7.4s, v31.4h
  0x0e3a10be,  -- saddw v30.8h, v5.8h, v26.8b
  0x4e3a10ae,  -- saddw2 v14.8h, v5.8h, v26.16b
  0x4e7f10fb,  -- saddw2 v27.4s, v7.4s, v31.8h
  0x4ebf13df,  -- saddw2 v31.2d, v30.2d, v31.4s
  0xd50330ff,  -- sb
  0xda1e039e,  -- sbc x30, x28, x30
  0xda1f03de,  -- sbc x30, x30, xzr
  0xfa1e039c,  -- sbcs x28, x28, x30
  0xfa1f03de,  -- sbcs x30, x30, xzr
  0xfa09021f,  -- sbcs xzr, x16, x9
  0xfa1f033f,  -- sbcs xzr, x25, xzr
  0x13000129,  -- sbfx w9, w9, #0, #1
  0x935de7d9,  -- sbfx x25, x30, #29, #29
  0x934517e9,  -- sbfx x9, xzr, #5, #1
  0x4fb7ebef,  -- sdot v15.4s, v31.16b, v23.4b[3]
  0x05ffcb2d,  -- sel z13.d, p2, z25.d, z31.d
  0x5f60571a,  -- shl d26, d24, #0x20
  0x4f7f57f8,  -- shl v24.2d, v31.2d, #0x3f
  0x4f0e573b,  -- shl v27.16b, v25.16b, #0x6
  0x4f1857de,  -- shl v30.8h, v30.8h, #0x8
  0x0f2457ff,  -- shl v31.2s, v31.2s, #0x4
  0x4f3354a7,  -- shl v7.4s, v5.4s, #0x13
  0x0f2487eb,  -- shrn v11.2s, v31.2d, #0x1c
  0x4f28864e,  -- shrn2 v14.4s, v18.2d, #0x18
  0x6f2d57da,  -- sli v26.4s, v30.4s, #0xd
  0x6f7c579d,  -- sli v29.2d, v28.2d, #0x3c
  0x6f1c57fd,  -- sli v29.8h, v31.8h, #0xc
  0x6f0c57e5,  -- sli v5.16b, v31.16b, #0x4
  0x9b3e72fc,  -- smaddl x28, w23, w30, x28
  0x0f4023f0,  -- smlal v16.4s, v31.4h, v0.h[0]
  0x0fbf2bd7,  -- smlal v23.2d, v30.2s, v31.s[3]
  0x0e7f83d7,  -- smlal v23.4s, v30.4h, v31.4h
  0x0ebf83fe,  -- smlal v30.2d, v31.2s, v31.2s
  0x4fbf2bd0,  -- smlal2 v16.2d, v30.4s, v31.s[3]
  0x4ebf83f0,  -- smlal2 v16.2d, v31.4s, v31.4s
  0x4e7f83d4,  -- smlal2 v20.4s, v30.8h, v31.8h
  0x4f4023fd,  -- smlal2 v29.4s, v31.8h, v0.h[0]
  0x0fbf6a6b,  -- smlsl v11.2d, v19.2s, v31.s[3]
  0x0ebfa3fa,  -- smlsl v26.2d, v31.2s, v31.2s
  0x4fbf6833,  -- smlsl2 v19.2d, v1.4s, v31.s[3]
  0x9b34fc98,  -- smnegl x24, w4, w20
  0x9b3ef21c,  -- smsubl x28, w16, w30, x28
  0x9b5e7f9e,  -- smulh x30, x28, x30
  0x04ff6b1c,  -- smulh z28.d, z24.d, z31.d
  0x0e7fc34d,  -- smull v13.4s, v26.4h, v31.4h
  0x0fa5a99a,  -- smull v26.2d, v12.2s, v5.s[3]
  0x0ebfc3fa,  -- smull v26.2d, v31.2s, v31.2s
  0x9b3e7f87,  -- smull x7, w28, w30
  0x4ebfc3ef,  -- smull2 v15.2d, v31.4s, v31.4s
  0x4fa1a1b4,  -- smull2 v20.2d, v13.4s, v1.s[1]
  0x4e7fc35d,  -- smull2 v29.4s, v26.8h, v31.8h
  0x4ea7b7f6,  -- sqdmulh v22.4s, v31.4s, v7.4s
  0x4f67c3d9,  -- sqdmulh v25.8h, v30.8h, v7.h[2]
  0x44df738e,  -- sqrdmlah z14.d, z28.d, z31.d
  0x4fbfda30,  -- sqrdmulh v16.4s, v17.4s, v31.s[3]
  0x6e7fb754,  -- sqrdmulh v20.8h, v26.8h, v31.8h
  0x4f7dd155,  -- sqrdmulh v21.8h, v10.8h, v13.h[3]
  0x6ebfb71f,  -- sqrdmulh v31.4s, v24.4s, v31.4s
  0x04ff77be,  -- sqrdmulh z30.d, z29.d, z31.d
  0x6f7e47fa,  -- sri v26.2d, v31.2d, #0x2
  0x4eff47c1,  -- sshl v1.2d, v30.2d, v31.2d
  0x4ebf47de,  -- sshl v30.4s, v30.4s, v31.4s
  0x0f10a7e1,  -- sshll v1.4s, v31.4h, #0x0
  0x0f08a7f5,  -- sshll v21.8h, v31.8b, #0x0
  0x0f20a7ff,  -- sshll v31.2d, v31.2s, #0x0
  0x4f10a7f3,  -- sshll2 v19.4s, v31.8h, #0x0
  0x4f08a7f7,  -- sshll2 v23.8h, v31.16b, #0x0
  0x4f20a7ff,  -- sshll2 v31.2d, v31.4s, #0x0
  0x5f500727,  -- sshr d7, d25, #0x30
  0x4f7806ca,  -- sshr v10.2d, v22.2d, #0x8
  0x4f3807de,  -- sshr v30.4s, v30.4s, #0x8
  0x0f3d0508,  -- sshr v8.2s, v8.2s, #0x3
  0x4f2417d6,  -- ssra v22.4s, v30.4s, #0x1c
  0x4f7f17fa,  -- ssra v26.2d, v31.2d, #0x1
  0x4f1517fa,  -- ssra v26.8h, v31.8h, #0xb
  0x45d0e3fb,  -- ssra z27.d, z31.d, #0x10
  0x0e212002,  -- ssubl v2.8h, v0.8b, v1.8b
  0x4e212001,  -- ssubl2 v1.8h, v0.16b, v1.16b
  0x0e7f32b5,  -- ssubw v21.4s, v21.4s, v31.4h
  0x0ebf339c,  -- ssubw v28.2d, v28.2d, v31.2s
  0x4ebf3294,  -- ssubw2 v20.2d, v20.2d, v31.4s
  0x4e7f32d6,  -- ssubw2 v22.4s, v22.4s, v31.8h
  0x4c00ac10,  -- st1 { v16.2d, v17.2d }, [x0]
  0x4d9f84f1,  -- st1 { v17.d }[1], [x7], #8
  0x4d008405,  -- st1 { v5.d }[1], [x0]
  0x4c9f88dd,  -- st2 { v29.4s, v30.4s }, [x6], #32
  0x6d163fee,  -- stp d14, d15, [sp, #0x160]
  0x6d3f3fae,  -- stp d14, d15, [x29, #-0x10]
  0x6d00785f,  -- stp d31, d30, [x2]
  0x6dbd27e8,  -- stp d8, d9, [sp, #-0x30]!
  0x6d0027e8,  -- stp d8, d9, [sp]
  0xadbf03e0,  -- stp q0, q0, [sp, #-0x20]!
  0xac820000,  -- stp q0, q0, [x0], #0x40
  0xad3f0460,  -- stp q0, q1, [x3, #-0x20]
  0xad1fc7f0,  -- stp q16, q17, [sp, #0x3f0]
  0xad007cdb,  -- stp q27, q31, [x6]
  0xad007ffe,  -- stp q30, q31, [sp]
  0x29005e6a,  -- stp w10, w23, [x19]
  0x288132d0,  -- stp w16, w12, [x22], #0x8
  0x29104ff4,  -- stp w20, w19, [sp, #0x80]
  0x290047e4,  -- stp w4, w17, [sp]
  0x290844e4,  -- stp w4, w17, [x7, #0x40]
  0xa9007b81,  -- stp x1, x30, [x28]
  0xa9007feb,  -- stp x11, xzr, [sp]
  0xa88135cc,  -- stp x12, x13, [x14], #0x10
  0xa91fbfee,  -- stp x14, x15, [sp, #0x1f8]
  0xa9007cf3,  -- stp x19, xzr, [x7]
  0xa9bf7bfd,  -- stp x29, x30, [sp, #-0x10]!
  0xa9007bfd,  -- stp x29, x30, [sp]
  0xa91f7d5e,  -- stp x30, xzr, [x10, #0x1f0]
  0xa93f2b89,  -- stp x9, x10, [x28, #-0x10]
  0xa91f7fe9,  -- stp x9, xzr, [sp, #0x1f0]
  0xa90857ff,  -- stp xzr, x21, [sp, #0x80]
  0xa91e715f,  -- stp xzr, x28, [x10, #0x1e0]
  0xa91f7fff,  -- stp xzr, xzr, [sp, #0x1f0]
  0xa91c7e7f,  -- stp xzr, xzr, [x19, #0x1c0]
  0xa9007f3f,  -- stp xzr, xzr, [x25]
  0xfc0084f2,  -- str d18, [x7], #0x8
  0xfd000133,  -- str d19, [x9]
  0xfd3fc006,  -- str d6, [x0, #0x7f80]
  0xfd168fe9,  -- str d9, [sp, #0x2d18]
  0x3c9f0fe0,  -- str q0, [sp, #-0x10]!
  0x3c8106a0,  -- str q0, [x21], #0x10
  0x3d9c4bf0,  -- str q16, [sp, #0x7120]
  0x3cb168fa,  -- str q26, [x7, x17]
  0x3d8003ff,  -- str q31, [sp]
  0x3d80037f,  -- str q31, [x27]
  0x3daa8008,  -- str q8, [x0, #0xaa00]
  0xbc004419,  -- str s25, [x0], #0x4
  0xbd00001f,  -- str s31, [x0]
  0xb90000e2,  -- str w2, [x7]
  0xb901b956,  -- str w22, [x10, #0x1b8]
  0xb905bff9,  -- str w25, [sp, #0x5bc]
  0xb83b7b46,  -- str w6, [x26, x27, lsl #2]
  0xf93fc60c,  -- str x12, [x16, #0x7f88]
  0xf800840d,  -- str x13, [x0], #0x8
  0xf90737fa,  -- str x26, [sp, #0xe68]
  0xf83b7b5b,  -- str x27, [x26, x27, lsl #3]
  0xf900039b,  -- str x27, [x28]
  0xf81f0ffe,  -- str x30, [sp, #-0x10]!
  0xf90003fe,  -- str x30, [sp]
  0xf90623ff,  -- str xzr, [sp, #0xc40]
  0xf90003ff,  -- str xzr, [sp]
  0xf902001f,  -- str xzr, [x0, #0x400]
  0xf900007f,  -- str xzr, [x3]
  0x3900018a,  -- strb w10, [x12]
  0x39188062,  -- strb w2, [x3, #0x620]
  0x383b6b5b,  -- strb w27, [x26, x27]
  0x390303e9,  -- strb w9, [sp, #0xc0]
  0x783b7b5b,  -- strh w27, [x26, x27, lsl #1]
  0x790000c3,  -- strh w3, [x6]
  0x3c8f83f2,  -- stur q18, [sp, #0xf8]
  0x3c9f0153,  -- stur q19, [x10, #-0x10]
  0x3c800019,  -- stur q25, [x0]
  0xf81f83fd,  -- stur x29, [sp, #-0x8]
  0xf803a009,  -- stur x9, [x0, #0x3a]
  0x7ee28421,  -- sub d1, d1, d2
  0xd1402bff,  -- sub sp, sp, #0xa, lsl #12
  0xd13e03ff,  -- sub sp, sp, #0xf80
  0xd10243bf,  -- sub sp, x29, #0x90
  0x6e3f8771,  -- sub v17.16b, v27.16b, v31.16b
  0x6e7f86fd,  -- sub v29.8h, v23.8h, v31.8h
  0x6eff87de,  -- sub v30.2d, v30.2d, v31.2d
  0x6ebf87de,  -- sub v30.4s, v30.4s, v31.4s
  0x2ebf867f,  -- sub v31.2s, v19.2s, v31.2s
  0x4b1a0063,  -- sub w3, w3, w26
  0x51340508,  -- sub w8, w8, #0xd01
  0xd11703f1,  -- sub x17, sp, #0x5c0
  0xd14023f1,  -- sub x17, sp, #0x8, lsl #12
  0xcb1ef342,  -- sub x2, x26, x30, lsl #60
  0xd145e79c,  -- sub x28, x28, #0x179, lsl #12
  0xcb1e039e,  -- sub x30, x28, x30
  0xd13fc389,  -- sub x9, x28, #0xff0
  0x04c10bfc,  -- sub z28.d, p2/m, z28.d, z31.d
  0x04ff07de,  -- sub z30.d, z30.d, z31.d
  0xf1010021,  -- subs x1, x1, #0x40
  0xeb1e039e,  -- subs x30, x28, x30
  0x93407ed7,  -- sxtw x23, w22
  0x4e1f0271,  -- tbl v17.16b, { v19.16b }, v31.16b
  0x4e1f2297,  -- tbl v23.16b, { v20.16b, v21.16b }, v31.16b
  0x0e1c23b7,  -- tbl v23.8b, { v29.16b, v30.16b }, v28.8b
  0x4e13639b,  -- tbl v27.16b, { v28.16b, v29.16b, v30.16b, v31.16b }, v19.16b
  0x4e1e411e,  -- tbl v30.16b, { v8.16b, v9.16b, v10.16b }, v30.16b
  0x053f329f,  -- tbl z31.b, { z20.b }, z31.b
  0x378800e9,  -- tbnz w9, #0x11, 0x870
  0x053f2f94,  -- tbx z20.b, z28.b, z31.b
  0x3667ec84,  -- tbz w4, #0xc, 0xa80
  0xb6080214,  -- tbz x20, #0x21, 0x520
  0x4e182ad4,  -- trn1 v20.16b, v22.16b, v24.16b
  0x4edf2bd6,  -- trn1 v22.2d, v30.2d, v31.2d
  0x4e5f2bde,  -- trn1 v30.8h, v30.8h, v31.8h
  0x4e9f2bff,  -- trn1 v31.4s, v31.4s, v31.4s
  0x05bf7357,  -- trn1 z23.s, z26.s, z31.s
  0x05ff73a5,  -- trn1 z5.d, z29.d, z31.d
  0x4edf6bd7,  -- trn2 v23.2d, v30.2d, v31.2d
  0x4e186ad8,  -- trn2 v24.16b, v22.16b, v24.16b
  0x4e5d6a3e,  -- trn2 v30.8h, v17.8h, v29.8h
  0x4e9f6bff,  -- trn2 v31.4s, v31.4s, v31.4s
  0x05ff77bf,  -- trn2 z31.d, z29.d, z31.d
  0x721f013f,  -- tst w9, #0x2
  0xf27f031f,  -- tst x24, #0x2
  0x2e3d0031,  -- uaddl v17.8h, v1.8b, v29.8b
  0x6e3d0023,  -- uaddl2 v3.8h, v1.16b, v29.16b
  0x6e30381e,  -- uaddlv h30, v0.16b
  0x2ebf13ac,  -- uaddw v12.2d, v29.2d, v31.2s
  0x6ebb135a,  -- uaddw2 v26.2d, v26.2d, v27.4s
  0xd37de66b,  -- ubfiz x11, x19, #3, #58
  0xd378f5ae,  -- ubfx x14, x13, #56, #6
  0x9adb0884,  -- udiv x4, x4, x27
  0x6e220765,  -- uhadd v5.16b, v27.16b, v2.16b
  0x6e3f64a1,  -- umax v1.16b, v5.16b, v31.16b
  0x6e7d6621,  -- umax v1.8h, v17.8h, v29.8h
  0x6eba661c,  -- umax v28.4s, v16.4s, v26.4s
  0x6e70abbf,  -- umaxv h31, v29.8h
  0x6eb0aa7e,  -- umaxv s30, v19.4s
  0x6ebf6eb5,  -- umin v21.4s, v21.4s, v31.4s
  0x6e376ed6,  -- umin v22.16b, v22.16b, v23.16b
  0x6e7f6dff,  -- umin v31.8h, v15.8h, v31.8h
  0x2fbf2bbc,  -- umlal v28.2d, v29.2s, v31.s[3]
  0x6fbf2ba9,  -- umlal2 v9.2d, v29.4s, v31.s[3]
  0x2e60a3d8,  -- umlsl v24.4s, v30.4h, v0.4h
  0x2fbf6319,  -- umlsl v25.2d, v24.2s, v31.s[1]
  0x6e60a3d7,  -- umlsl2 v23.4s, v30.8h, v0.8h
  0x6fbf6304,  -- umlsl2 v4.2d, v24.4s, v31.s[1]
  0x0e023fe0,  -- umov w0, v31.h[0]
  0x0e013fe5,  -- umov w5, v31.b[0]
  0x9bde7fdc,  -- umulh x28, x30, x30
  0x9bd07ffe,  -- umulh x30, xzr, x16
  0x6eff47cf,  -- ushl v15.2d, v30.2d, v31.2d
  0x6e3045d8,  -- ushl v24.16b, v14.16b, v16.16b
  0x6e7c4724,  -- ushl v4.8h, v25.8h, v28.8h
  0x6ebf4529,  -- ushl v9.4s, v9.4s, v31.4s
  0x2f11a422,  -- ushll v2.4s, v1.4h, #0x1
  0x2f08a7f9,  -- ushll v25.8h, v31.8b, #0x0
  0x2f28a7fa,  -- ushll v26.2d, v31.2s, #0x8
  0x6f08a7fb,  -- ushll2 v27.8h, v31.16b, #0x0
  0x6f11a423,  -- ushll2 v3.4s, v1.8h, #0x1
  0x6f28a7ff,  -- ushll2 v31.2d, v31.4s, #0x8
  0x2f1f0694,  -- ushr v20.4h, v20.4h, #0x1
  0x6f0e0739,  -- ushr v25.16b, v25.16b, #0x2
  0x6f7d0739,  -- ushr v25.2d, v25.2d, #0x3
  0x6f3c07f9,  -- ushr v25.4s, v31.4s, #0x4
  0x6f1e07c3,  -- ushr v3.8h, v30.8h, #0x2
  0x2f2807ff,  -- ushr v31.2s, v31.2s, #0x18
  0x6f7c17cf,  -- usra v15.2d, v30.2d, #0x4
  0x6f3417f8,  -- usra v24.4s, v31.4s, #0xc
  0x6f1c17ff,  -- usra v31.8h, v31.8h, #0x4
  0x6f0c17e7,  -- usra v7.16b, v31.16b, #0x4
  0x2e3130a1,  -- usubw v1.8h, v5.8h, v17.8b
  0x2e7e33a5,  -- usubw v5.4s, v29.4s, v30.4h
  0x6e31301d,  -- usubw2 v29.8h, v0.8h, v17.16b
  0x6e7e30df,  -- usubw2 v31.4s, v6.4s, v30.8h
  0x53001f63,  -- uxtb w3, w27
  0x53003c63,  -- uxth w3, w3
  0x4e1f1bdc,  -- uzp1 v28.16b, v30.16b, v31.16b
  0x4edf1bdd,  -- uzp1 v29.2d, v30.2d, v31.2d
  0x4e5f1bde,  -- uzp1 v30.8h, v30.8h, v31.8h
  0x4e9f1bff,  -- uzp1 v31.4s, v31.4s, v31.4s
  0x4e1f5af7,  -- uzp2 v23.16b, v23.16b, v31.16b
  0x4e9f5a7a,  -- uzp2 v26.4s, v19.4s, v31.4s
  0x4e5f5bdd,  -- uzp2 v29.8h, v30.8h, v31.8h
  0x4edf5bde,  -- uzp2 v30.2d, v30.2d, v31.2d
  0xce9feadd,  -- xar v29.2d, v22.2d, v31.2d, #0x3a
  0x0ea12bf6,  -- xtn v22.2s, v31.2d
  0x4e5f3851,  -- zip1 v17.8h, v2.8h, v31.8h
  0x4edf3bf5,  -- zip1 v21.2d, v31.2d, v31.2d
  0x4e1f3b19,  -- zip1 v25.16b, v24.16b, v31.16b
  0x4e9f3bdd,  -- zip1 v29.4s, v30.4s, v31.4s
  0x4e1f7b14,  -- zip2 v20.16b, v24.16b, v31.16b
  0x4e9f7bde,  -- zip2 v30.4s, v30.4s, v31.4s
  0x4edf7bff,  -- zip2 v31.2d, v31.2d, v31.2d
  0x4e5f7847  -- zip2 v7.8h, v2.8h, v31.8h
  ]

theorem samples_read : samples.all (fun w => ((decode (BitVec.ofNat 32 w)).bind Core.sem).isSome) = true := by decide +kernel

end Isa.A64
