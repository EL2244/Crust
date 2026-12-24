import EarlyWarning.Background.Parameters

/-! # At most one polynomial fits the entries -/

noncomputable section
namespace EarlyWarning
open Matrix Polynomial

/-- The evaluation points `i J + j` are distinct modulo `M`. -/
theorem evaluationPoint_injective : Function.Injective fun x : Fin J × Fin J => ((x.1 * J + x.2 : ℕ) : ZMod M) := by
  rintro ⟨⟨i, hi⟩, j, hj⟩ ⟨⟨i', hi'⟩, j', hj'⟩ h
  have := congrArg ZMod.val h
  simp only [ZMod.val_natCast] at this
  simp only [Prod.mk.injEq, Fin.mk.injEq]
  clear h
  rw [J_eq] at hi hj hi' hj' this
  rw [M_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- The small field embeds, as a set, in the large one. -/
theorem val_natCast_val (a : ZMod M) : (a.val : 𝔽).val = a.val := ZMod.val_cast_of_lt (a.val_lt.trans (by norm_num [M_eq, q_eq]))

/-- Any `K` values determine the polynomial. -/
theorem eq_of_encode_eq {P P' : Secret} {S : Finset (Fin J × Fin J)} (large : K ≤ S.card)
    (agree : ∀ x ∈ S, encode P x.1 x.2 = encode P' x.1 x.2) : P = P' := by
  have small (P : Secret) : (ofFn K P).degree < S.card := (ofFn_degree_lt P).trans_le (Nat.cast_le.2 large)
  refine injective_ofFn K (eq_of_degrees_lt_of_eval_index_eq S evaluationPoint_injective.injOn (small P) (small P') fun x hx => ?_)
  exact ZMod.val_injective M (by simpa only [encode, val_natCast_val] using congrArg ZMod.val (agree x hx))

theorem Fits.unique {P P' : Secret} {z : Entries} (h : Fits P z) (h' : Fits P' z) : P = P' := by
  unfold Fits at h h'
  generalize Finset.univ.filter (fun x : Fin J × Fin J => (z x.1 x.2).val < M) = kept at h h'
  let wrong (P : Secret) := {x ∈ kept | encode P x.1 x.2 ≠ z x.1 x.2}
  refine eq_of_encode_eq (S := kept \ (wrong P ∪ wrong P')) ?_ fun x hx => ?_
  · have : 2 * (wrong P).card + K ≤ kept.card := h
    have : 2 * (wrong P').card + K ≤ kept.card := h'
    have := Finset.le_card_sdiff (wrong P ∪ wrong P') kept
    have := Finset.card_union_le (wrong P) (wrong P')
    omega
  · simp only [wrong, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, not_or, not_and, not_not] at hx
    rw [hx.2.1 hx.1, hx.2.2 hx.1]

theorem recover_eq_some_iff {s : Vectors} {body : Body} {P : Secret} :
    recover s body = some P ↔ Fits P fun i j => body.2 i j - s i ⬝ᵥ body.1 j := by
  unfold recover
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun fits => congrArg some (h.choose_spec.unique fits)⟩
  · exact ⟨nofun, fun fits => (h ⟨P, fits⟩).elim⟩

end EarlyWarning
