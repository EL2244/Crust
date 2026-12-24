import Theorems.Sec1.Parameters

/-! Parameters that meet the conditions of 3.1.1.1 and of 3.1.2.1 exist. -/
namespace Standards.Sec1.Witness
open Sp800186

private theorem n : Nat.Prime 0x7ffffffffffffffffffffffe961c5e57104737aa3acf98d7 :=
  ecpp_sound (r := 32) (by decide +kernel) (l := [
    (0x7ffffffffffffffffffffffe961c5e57104737aa37bb3534,
     0x36eff461e1050e7d292ed1bdfe23f88b021926a5122f47c9,
     0x4f2929d8b3b2afca6884a588aa15c2d5fbdf850b336f794d,
     0xfb18856506ddaba5c3300fadd599899212bde6b4e4ef),
    (0xdb7a9731438bb94bfb87d6939594cc896daf87795013,
     0xaa72f95e74787bdcd679c832fc03e705f498eb3d135a,
     0x725a09012d274d328bb383fc4bff5721124d9ed24cf5,
     0x4423fcf1a3acf6b9f742d15ad8ee7d552ea0fdff),
    (0x0,
     0xb3d56c953b151cc36a2b4a58f954d0eed84cdd0,
     0x4144d64063a925acf98d047400d98e845323b1ae,
     0xfaa06d1c9ffb93792fdab68c3e37e00b),
    (0x0,
     0x6b1a37ead43e95ad2bbb229ba0994c5a,
     0x3011b4e7b5ec53625b6788ff2cae2760,
     0x2d97584b73edf861d3fb6db997),
    (0x0, 0x2c7ddec568fab5bb6f67125613, 0x2d3ffc1335d641f895ede0d553, 0x92aa6934aeeb3103),
    (0x883804a696a4b534, 0x38aeb2ad8636886d, 0x517b7cad1cf6eb06, 0x192c17633),
    (0xcde84692, 0x883397e4, 0xab8950cc, 0x2b8d9),
    (0x11b5c, 0x21339, 0x13e87, 0x427)])

private theorem r1 : Nat.Prime 0x141414141414141414141413db4fbe7c16a1c2750e3eae9 :=
  ecpp_sound (r := 199) (by decide +kernel) (l := [
    (0x943458e11abd8da57a4f832fc89eb178e1dd33c12f67e3,
     0xabd3547ee5e5becdf4d55bb11875ac14f2230a15aa234d,
     0x12545cff449311cc2bc6122c6f5f345d2169b6dc496950a,
     0x1ce078ebfa5c2861e91a001fa7b7310fb265f09413015),
    (0x0,
     0x47e6bd6847a923db26bb8a210714f091e0221be618c4,
     0x18cac3c1f1cdc8064cc40de44e96104288178a2d9e231,
     0xfcf3dbe94566f298cd7cd06d6300f600a0b9),
    (0x0,
     0xc5a8937571f687fa50afecf770a73c9f737d,
     0xe04cf1ad0a0f47d5555c4648837fbcbc3e1e,
     0x44c1b2e1c87d283cf844d5d66f3d732d),
    (0x0, 0x10e3e61d62a69578dcd2af3bd6940c7d, 0x29c38769d6dc8f8e12d095403bd5c7cf, 0x22d46c69985fa789eb6d),
    (0x0, 0x1de46360cfe4a3931c6d, 0x1b2a9356749d6e3b84ba, 0x1d549130806f760b01d),
    (0x0, 0x1b807245239615b48a7, 0x5aef0eef681e7fd801, 0x7850ee758415b5),
    (0x387192a8cbfbf4, 0x70d4d346b2bf1c, 0x1d8a56789d877c, 0x170e1fdb),
    (0x10df48de, 0xc429d0f, 0x5475db1, 0x9b6f)])

private theorem r2 : Nat.Prime 0x333333333333333333333332a271bf560682e310e45309f :=
  ecpp_sound (r := 37) (by decide +kernel) (l := [
    (0x333333333333333333333332a271bf560682e310b30ccfc,
     0x16f89e27cd7d9c16e8dd136527dc2f012261f2bd83d05bb,
     0x14819564d5c0a66c55cdcce4e1071667cf7d4ff518fc1b9,
     0x73cc5ff1e0c3399f89cee86d5856cff1db1),
    (0x73cc5ff1e0c3399f89cee86d58569eaba0e,
     0x21e3153f16d20cc35e447020b805eab69ea,
     0x49498e9d3f325a951abcdf174b7891442b4,
     0xff76d7ef0b2369bb2a89a6cd5e73),
    (0x0, 0x22636bca29632d8d39b8396a820d, 0x5a2a0b6205c5bb9389a1f1cecef1, 0x116c6378234d8d10f),
    (0x0, 0xc357693a1b5c2b7e, 0x64416c6561994cb0, 0x780b2fef7),
    (0x106aad7c4, 0x5c91accfd, 0x1b32acc72, 0x6c81b),
    (0x42795, 0x4037f, 0x19c0b, 0x565)])

private theorem n2 : Nat.Prime 0x666666666666666666665bb310ee91266c5fcefd :=
  ecpp_sound (r := 29) (by decide +kernel) (l := [
    (0x0,
     0x1973df767b582cc8b3fbd33ad2458b443ddfc06d,
     0x384ce8c3f794bb2ca216ce973b67180742a0dda6,
     0x6a2194a006a2194a0069ef27722ed5cb3e74c1),
    (0x0,
     0x538ca75b47e956aecc6f06645ce8e52349399b,
     0x3fcff33af7ed4892a1723d2012cb47914861d0,
     0x2fb822fe83c0c43479a2a5fd746627b),
    (0x0,
     0x113786f1ebbfc377c11206f5c34ffd4,
     0xc96ecb33b8a2b9a52ea967c25917e9,
     0x398c85682e7f4712abf80542f),
    (0x398c85682e7f4712abc6bf08c, 0x130a05e8d0f550527b93cb181, 0x17f6a768f659d548d70474191, 0x20d7fa4fbc3faedbb3),
    (0x0, 0x5f2ea85b2c3d09eec, 0x172dc4bc8f83a12b3f, 0x358dd2da16def26f),
    (0x23968e916fa93886, 0xbb4f7e156be0aa6, 0x32e911c1ae3332d3, 0x108b4b08f),
    (0x18e698dc, 0x43d9ccb1, 0xcd25d17, 0x2b26b),
    (0xdbac, 0x1614b, 0x2285, 0x35b)])

private theorem s1 : Nat.Prime 0x138138138138138138137f2e4c5e34075198583 :=
  ecpp_sound (r := 133) (by decide +kernel) (l := [
    (0x0,
     0x79a259c63eb27388eaba5839e0b0371f6895d5,
     0x45f7d61b396a92d9415adf77e0eb91a8036456,
     0xc068e616ec8b89c061f380bd66321),
    (0x0, 0x1974f8eff86c378bd171ad386074e, 0xc1cd59df87489321b3922bee905b, 0x4df18e0a32083fba79),
    (0x0, 0x2f52372f2158d9d190, 0x3df51b16ab1df1346b, 0x456715312f603),
    (0x3d968413a87b9, 0xb96748a428d0, 0x291ff8344ae9, 0x4a0c819),
    (0x1d518ef, 0x3156594, 0x3287752, 0x45af)])

private theorem s2 : Nat.Prime 0xa3d70a3d70a3d70a3d7092b81b174ea3e0994b3 :=
  ecpp_sound (r := 113) (by decide +kernel) (l := [
    (0xa3d70a3d70a3d70a3d7092b81b174ea3510b4b3,
     0x2ee847de3bed8a2bd1188543aefd2b00ba0c9b8,
     0x4cb3738fe9e6b2c5b5f17142b8285a3dff907b1,
     0x49489d8b2b41fcb2cc95ab85e75fc799),
    (0x0,
     0x6f9e2b6592da04e155072f6df4237f,
     0x2a1ab8a9510fdf708627c8018675a550,
     0x4636d206ae7b4ae2ca67dcd220d),
    (0x0,
     0x2146e4869cae5b5971e766ac7c2,
     0x40b1532e3283623f464bf76937b,
     0xab66313f76a4cd1e62760b),
    (0x0, 0x4856fe52dec115a2735925, 0x802f3bbe058d3d8a294be4, 0xb287ba963d29),
    (0x69ce1fffd581, 0xa79ec6c685a8, 0x69c11627f79d, 0x2450813),
    (0x199f967, 0x1234ee7, 0x2116696, 0x327b)])

private def p : ℕ := 0x800000000000000000000000000000000000000000166bbf
private instance : NeZero p := ⟨by decide⟩
private def T : Domain (.prime p) where
  a := 0
  b := 5
  G := (0x6cfa728440014ceaaabdb0423665f7007ce30a4ad97d1e11, 0x1a3b6f7e3baa195f42a7c098ebb29586ce6a66e7a75181dc)
  n := 0x7ffffffffffffffffffffffe961c5e57104737aa3acf98d7
  h := 1
private instance : GF.OddPrime p :=
  ⟨ecppStep_sound (a := 0) (x := T.G.1.val) (y := T.G.2.val) (by decide +kernel) n, by decide⟩
private instance : T.Valid := valid_of_twist _ n 3 3 0x3a6dccb06a307c41dce723ff53f076952af913852d7c76dd (by decide +kernel)

theorem generatedPrime : ∃ (p : ℕ) (_ : NeZero p) (T : Domain (.prime p)) (r₁ r₂ : ℕ),
    generatedPrime prime ⟨80, by decide⟩ T T.card r₁ r₂ := by
  have card : T.card = T.h * T.n := T.card_eq.symm.trans Domain.Valid.card
  refine ⟨p, _, T, _, _, decide_eq_true ⟨⟨decide_eq_true GF.OddPrime.prime, by decide +kernel⟩,
    ⟨Domain.Valid.onCurve, decide_eq_true n, mul_base T, card⟩, by decide +kernel, card ▸ by decide +kernel,
    by decide +kernel, by decide +kernel, decide_eq_true ⟨decide_eq_true r1, by decide +kernel⟩,
    decide_eq_true ⟨decide_eq_true r2, by decide +kernel⟩⟩⟩

private def T' : Domain F163 where
  a := 0
  b := 0x796ef30c48f4d27c5958d9d879db300f8e74fcd1b#163
  G := (0x208c8bdfff35124bfa1ae14c578b0dacb724b0d24#163, 0x2570d07c3ef83c7115b25ea4242134a9c392f240c#163)
  n := 0x666666666666666666665bb310ee91266c5fcefd
  h := 20
private instance : T'.Valid := valid_of_binary_twist _ n2
  (0x7e6aaa3038326f703d6d55184940485e16aeee14#163, 0x4b93902c7858bc8c23c9a05ce78a1b34ec5747456#163) (by decide +kernel)

theorem generatedBinary : ∃ (T : Domain F163) (r₁ r₂ : ℕ), generatedBinary prime ⟨80, by decide⟩ T T.card r₁ r₂ := by
  have card : T'.card = T'.h * T'.n := T'.card_eq.symm.trans Domain.Valid.card
  refine ⟨T', _, _, decide_eq_true ⟨by decide, by decide +kernel,
    ⟨Domain.Valid.onCurve, decide_eq_true n2, mul_base T', card⟩, by decide +kernel, card ▸ by decide +kernel,
    two_pow_ne_one (by decide +kernel), by decide +kernel, decide_eq_true ⟨decide_eq_true s1, by decide +kernel⟩,
    decide_eq_true ⟨decide_eq_true s2, by decide +kernel⟩⟩⟩

end Standards.Sec1.Witness
