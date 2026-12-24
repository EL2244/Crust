import Theorems.Rfc9861.TurboSHAKE

/-! RFC 9861, section 5: vectors checked by the kernel, through the twin of the sponge of FIPS 202. -/
namespace Standards.Rfc9861
open Fips202 Fips202.Fast

private theorem vector (r : ℕ) [NeZero (8 * r)] (M D L hr) (hD : IsSeparator D) (out : Vector Byte L)
    (h : let N := bitsOfBytesLsb M ++ suffix D
      sponge (permute 12) Lanes.add Lanes.out (8 * r) zero (N ++ pad10s1 (8 * r) N.length) (8 * L) =
        bitsOfBytesLsb out) : TurboSHAKE r M D L hr = out := by
  rw [← Vector.toList_inj]
  apply bitsOfBytesLsb_injective
  rw [TurboSHAKE_eq_SPONGE _ _ _ _ _ hD, bitsOfBytesLsb_bytesOfBitsLsb, ← h]
  exact (sponge_eq _ Lanes.string (string_permute 12)
    (fun s X => by ext i hi; simp [getElem_add, Vector.getElem_append]; split <;> simp_all)
    (fun s k hk => out_eq s k (by omega)) string_zero pad10s1 _ _).symm

theorem vector_TurboSHAKE128 : TurboSHAKE128 [] (L := 32) =
    bytesBE 0x1E415F1C5983AFF2169217277D17BB538CD945A397DDEC541F1CE41AF2C1B74C :=
  vector 168 _ _ _ _ (by decide) _ (by decide +kernel)

/-- Three blocks are absorbed. -/
theorem vector_TurboSHAKE256 : TurboSHAKE256 (ptn (17 ^ 2)) (L := 64) = bytesBE
    0x66B810DB8E90780424C0847372FDC95710882FDE31C6DF75BEB9D4CD9305CFCAE35E7B83E8B7E6EB4B78605880116316FE2C078A09B94AD7B8213C0A738B65C0 :=
  vector 136 _ _ _ _ (by decide) _ (by decide +kernel)

theorem vector_KT128 : KT128 [0xFF] (ptn 41) 32 =
    bytesBE 0xD848C5068CED736F4462159B9867FD4C20B808ACC3D5BC48E0B06BA0A3762EC4 := by
  have : merge [0xFF] (ptn 41) = [0xFF] ++ (ptn 41).toList ++ [41, 1] := by
    decide +kernel
  rw [KT128, KT_eq]
  simp only [this]
  rw [ite_eq_left (by simp)]
  exact vector 168 _ _ _ _ (by decide) _ (by decide +kernel)

/-- With the default `C`. -/
theorem vector_KT256 : KT256 (ptn 17) (L := 64) = bytesBE
    0x1BA3C02B1FC514474F06C8979978A9056C8483F4A1B63D0DCCEFE3A28A2F323E1CDCCA40EBF006AC76EF0397152346837B1277D3E7FAA9C9653B19075098527B := by
  have : merge (ptn 17) [] = (ptn 17).toList ++ [0] := by decide +kernel
  rw [KT256, KT_eq]
  simp only [this]
  rw [ite_eq_left (by simp)]
  exact vector 136 _ _ _ _ (by decide) _ (by decide +kernel)

end Standards.Rfc9861
