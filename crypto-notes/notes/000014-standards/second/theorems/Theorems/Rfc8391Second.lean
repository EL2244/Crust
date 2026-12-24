import Standards.Rfc8391Second.Agree

/-! The numbers that RFC 8391 prints follow from the definitions of the second text. -/
namespace Standards.Rfc8391Second

section
variable [Functions] {h d : Nat} [Layers h d]

theorem trees_bottom : trees h d 0 = 2 ^ (h - h / d) := by
  rw [trees, Nat.one_shiftLeft, Nat.sub_zero, Nat.sub_mul, Nat.mul_div_cancel' Layers.dvd, Nat.one_mul]

omit [Functions] [Layers h d] in
theorem trees_top : trees h d (d - 1) = 1 := by simp [trees]

theorem length_SignatureMT (Sig : SignatureMT h d) : Sig.toList.length = ceilDiv h 8 + n + (h + d * len) * n := by
  rw [Vector.length_toList, ← Nat.mul_assoc, Nat.mul_add, Nat.mul_div_cancel' Layers.dvd, Nat.add_comm h]

end

theorem table_len : WOTSP.registry.map (fun (_, f) => letI := f.winternitz; (n, w, len)) =
    [(32, 16, 67), (64, 16, 131), (32, 16, 67), (64, 16, 131)] := by decide

theorem XMSS.registry_height : ∀ r ∈ XMSS.registry, Height r.2.2 :=
  fun r hr => ⟨by revert r; decide⟩

theorem XMSSMT.registry_layers : ∀ r ∈ XMSSMT.registry, @Layers r.2.1.winternitz r.2.2.1 r.2.2.2 :=
  fun r hr => by refine @Layers.mk r.2.1.winternitz _ _ ?_ ?_ ?_ ?_ ?_ <;> revert r <;> decide

theorem table3 : XMSS.registry.map (fun (_, f, h) => letI := f.winternitz; 4 + n + (len + h) * n) =
    [2500, 2692, 2820, 9092, 9476, 9732, 2500, 2692, 2820, 9092, 9476, 9732] := by decide

theorem table5 :
    XMSSMT.registry.map (fun (_, f, h, d) => letI := f.winternitz; ceilDiv h 8 + n + d * ((len + h / d) * n)) =
    let l := [4963, 9251, 5605, 9893, 18469, 8392, 14824, 27688,
      18115, 34883, 19397, 36165, 69701, 29064, 54216, 104520]
    l ++ l := by decide

/-- The bytes of the index, the strings in a reduced signature and the number of reduced signatures. -/
theorem appendixC2 : XMSSMT.registry.map (fun (_, f, h, d) => letI := f.winternitz; (ceilDiv h 8, len + h / d, d)) =
    let l := [(3, 77, 2), (3, 72, 4), (5, 87, 2), (5, 77, 4), (5, 72, 8), (8, 87, 3), (8, 77, 6), (8, 72, 12),
      (3, 141, 2), (3, 136, 4), (5, 151, 2), (5, 141, 4), (5, 136, 8), (8, 151, 3), (8, 141, 6), (8, 136, 12)]
    l ++ l := by decide

end Standards.Rfc8391Second
