import BlockCiphers.SchemeSecurity.HintProblem.BlocksFromDealer
import BlockCiphers.ShortWitnesses.Summation.AdditiveSharingOnCells
import BlockCiphers.ShortWitnesses.Summation.EncodingsOfDegreeThree
import BlockCiphers.ShortWitnesses.Summation.SharesHideKeys

/-! A grid, an additive sharing and a generator with randomized encodings are assembled into shares and keys
(`Block`) of bounded size (`blockStatement`). If the claimed sum of the bits is right, all keys are hidden.
Otherwise the keys of one word are decoded from the shares, and the others are hidden. -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

section Assembly
variable {lam E s : ℕ} {ε : ℝ} {D : Type} [Fintype D]

/-- Rearranges shares and keys into the format of a block. -/
private noncomputable def reshape {C P B U : Type}
    (p : (C → (P × Idx (Key lam × Key lam)) × B → U → F2) × (P × Idx (Key lam × Key lam) → F2)) :
    (C → P × Idx (Key lam × Key lam) × B → U → F2) × (P → Key lam × Key lam) :=
  (fun c i => p.1 c ((i.1, i.2.1), i.2.2), readKeys p.2)

private theorem isProj_reshape {C P B U : Type} [Finite C] [Finite P] [Finite B] [Finite U] :
    IsProj (reshape (lam := lam) (C := C) (P := P) (B := B) (U := U)) :=
  by unfold reshape; fun_prop

/-- The block built from a grid, a sharing, and a generator with its encodings. -/
private noncomputable def block (g : Grid D) (sh : g.Sharing D)
    (G : Key lam → (g.Lt × F2) × Idx (Key lam × Key lam) → F2)
    (code : ∀ j, Encoding (fun p : F2 × Key lam => p.1 + G p.2 j) E) (h : Pseudorandom s ε G) (small : 1 / 2 ^ lam ≤ ε)
    (long : 3 * lam ≤ Fintype.card g.Lt) : Block lam D s ε :=
  let S : Dealer lam E D := { g, sh, G, code, B := _ }
  { Θ := g.Θ, Lt := g.Lt, En := Idx (Key lam × Key lam) × Fin E, U := g.U, Ω := S.Coins, Fs := g.Fs
    restr := g.restr
    basic := g.basic
    dec q y := ofBits _ id fun k => (code (q, k)).dec fun e => y (k, e)
    pt ω := g.own ω.X
    N ω d c b i := ω.N d c b ((i.1, i.2.1), i.2.2)
    V ω := readKeys (ω.keys (G ω.Λ₀))
    restr_affine := g.restr_affine
    right β := by
      obtain ⟨Ξ, _, _, N', hide⟩ := Dealer.hide_first (S := S) h small long
      have real := S.law_real (∑ j, β j) β
      rw [CharTwo.add_self_eq_zero] at real
      refine ⟨Ξ, ‹_›, ‹_›, fun ξ c i => N' ξ c ((i.1, i.2.1), i.2.2), ?_⟩
      have := (real ▸ hide).map_proj isProj_reshape
      rw [← law_comp (law_pair_unif law_id fun _ => law_readKeys)]
      exact this
    wrong β := by
      obtain ⟨Ξ, _, _, z, N', hide⟩ := Dealer.hide_second (S := S) h
      have real := S.law_real (1 + ∑ j, β j) β
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at real
      refine ⟨Ξ, ‹_›, ‹_›, z, fun ξ c i => N' ξ c ((i.1, i.2.1), i.2.2), ?_⟩
      have := (real ▸ hide).map_proj isProj_reshape
      rw [← law_comp (law_pair_unif law_id fun _ => law_readKeys)]
      rw [law_map, law_map] at this
      convert this using 2
      · rfl
      refine funext fun p => Prod.ext rfl (funext fun q => ?_)
      dsimp only [reshape, readKeys]
      split_ifs <;> rfl }

end Assembly

theorem blockStatement : BlockStatement := by
  refine ⟨30, fun {lam s E ε G} gen m ν hm pos le D _ _ card => ?_⟩
  have large := gen.large
  have low : 3 * lam ≤ 2 ^ m := hm ▸ Nat.le_pow_clog one_lt_two _
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_add_one.2 (hm ▸ Nat.clog_pos one_lt_two (by omega))
  have high : 2 ^ (n + 1) ≤ 6 * lam := by
    have := Nat.pow_pred_clog_lt_self one_lt_two (x := 3 * lam) (by omega)
    rw [← hm, Nat.pred_succ] at this
    omega
  obtain ⟨g, hΘ, hFs, hLt, hU, hbasic⟩ := exists_grid pos D card
  obtain ⟨sh⟩ := g.nonempty_sharing D
  have hLt' : Fintype.card g.Lt ≤ 6 * lam ^ 2 := by
    rw [hLt, sq, ← mul_assoc]
    exact Nat.mul_le_mul high le
  have bits : Fintype.card (Idx (Key lam × Key lam)) = 2 * lam := by simp [card_idx, two_mul]
  obtain ⟨place⟩ : Nonempty ((g.Lt × F2) × Idx (Key lam × Key lam) ↪ Fin (lam ^ 4)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_prod, bits, ZMod.card, Fintype.card_fin]
    calc _ ≤ 6 * lam ^ 2 * 2 * (2 * lam) := by gcongr
      _ = 24 * lam ^ 3 := by ring
      _ ≤ lam * lam ^ 3 := by gcongr
      _ = lam ^ 4 := by ring
  let code (j) := (gen.enc (place j)).nonempty_encoding.some
  have hE := gen.one_le
  have long : 3 * lam ≤ Fintype.card g.Lt := hLt ▸ low.trans (Nat.le_mul_of_pos_right _ pos)
  have one (k : ℕ) : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have key : 24 ≤ lam * E := large.trans (Nat.le_mul_of_pos_right _ hE)
  have hlam : lam ≤ lam * E := Nat.le_mul_of_pos_right _ hE
  refine ⟨block g sh (fun k j => G k (place j)) code (gen.secure.restrict place.injective) gen.small long,
    hΘ.le, by rw [← hFs]; rfl, ?_, ?_, ?_, ?_, fun q => ?_⟩
  · change Fintype.card g.Lt * Fintype.card (Idx (Key lam × Key lam) × Fin E) ≤ _
    rw [Fintype.card_prod, bits, Fintype.card_fin]
    calc _ ≤ 6 * lam ^ 2 * (2 * lam * E) := by gcongr
      _ = _ := by ring
  · calc Fintype.card g.Lt ≤ 6 * lam ^ 2 * 1 * 1 := by simpa using hLt'
      _ ≤ 6 * lam ^ 2 * (2 * lam) * E := by gcongr; omega
      _ = _ := by ring
  · change 2 * (12 * lam ^ 3 * E + 1) * (Fintype.card g.U + 1) * (lam + 1) ≤ _
    have enc : 12 * lam ^ 3 * E + 1 ≤ (lam * E) ^ 4 :=
      calc _ ≤ 12 * (lam * E) ^ 2 * (lam * E) + (lam * E) ^ 3 := by
            rw [pow_succ lam, ← mul_assoc, mul_assoc _ lam]
            gcongr
            exact Nat.one_le_pow _ _ (by omega)
        _ = 13 * (lam * E) ^ 3 := by ring
        _ ≤ lam * E * (lam * E) ^ 3 := by gcongr; omega
        _ = _ := by ring
    calc _ ≤ 2 * (lam * E) ^ 4 * (2 * 2 ^ (20 * ((n + 1) * ν))) * (2 * (lam * E)) := by
          have := one (20 * ((n + 1) * ν))
          gcongr <;> omega
      _ = 2 ^ (20 * ((n + 1) * ν)) * (8 * (lam * E) ^ 5) := by ring
      _ ≤ 2 ^ (30 * ((n + 1) * ν)) * (lam * E * (lam * E) ^ 29) := by gcongr <;> omega
      _ = _ := by ring
  · exact hbasic.mono (mul_assoc 30 _ ν ▸ Nat.le_mul_of_pos_right _ (by positivity))
  · have := (isProj_ofBits (R := Key lam × Key lam) id).comp_circ (HasCirc.pi_const fun k =>
      (code (q, k)).dec_circ.comp_proj (f := fun (y : Idx (Key lam × Key lam) × Fin E → F2) e => y (k, e))
        (by fun_prop))
    refine this.mono ?_
    calc _ = 1 * (2 * (lam * E) ^ 1) := by rw [bits]; ring
      _ ≤ 2 ^ (30 * (n + 1) * ν) * (lam * E * (lam * E) ^ 29) := by gcongr <;> first | exact one _ | omega
      _ = _ := by ring

end Pke.Kdm
