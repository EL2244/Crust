import BlockCiphers.LargeSBoxes.Notions

/-! From hardness in the worst case over the key to one hard distribution of keys, by a greedy cover. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Classical

section
variable {K Ψ X : Type} [Bits K] [Fintype K] [Finite Ψ] [Nonempty Ψ] [Bits X]
/-- The keys that the list misses more often than not. -/
def cv_bad (v : K → Ψ → X) {L : Type} (C : X → L → K) (k : K) : Prop := ((unif Ψ).pr fun ψ => ∃ l, C (v k ψ) l = k) < 1 / 2

theorem cv_frac {Ω : Type} [Fintype Ω] [Nonempty Ω] (κ : Ω → K) (v : K → Ψ → X) {L : Type} (C : X → L → K)
    (h : 5 / 8 < (unif (Ω × Ψ)).pr fun ω => ∃ l, C (v (κ ω.1) ω.2) l = κ ω.1) :
    4 * Fintype.card {ω : Ω // cv_bad v C (κ ω)} ≤ 3 * Fintype.card Ω := by
  rw [pr_unif_prod] at h
  have up : ((unif Ω).ex fun ω => (unif Ψ).pr fun ψ => ∃ l, C (v (κ ω) ψ) l = κ ω) ≤
      (unif Ω).ex fun ω => 1 - 1 / 2 * if cv_bad v C (κ ω) then 1 else 0 := Law.ex_mono _ fun ω => by
    by_cases b : cv_bad v C (κ ω)
    · rw [ite_eq_left b]
      have b' : ((unif Ψ).pr fun ψ => ∃ l, C (v (κ ω) ψ) l = κ ω) < 1 / 2 := b
      linarith
    · rw [ite_eq_right b]
      have := (unif Ψ).pr_le_one fun ψ => ∃ l, C (v (κ ω) ψ) l = κ ω
      linarith
  rw [Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq _ fun ω => cv_bad v C (κ ω), pr_unif] at up
  have pos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have x : ((Finset.univ.filter fun ω => cv_bad v C (κ ω)).card : ℝ) / Fintype.card Ω ≤ 3 / 4 := by
    have := h.trans_le up
    linarith
  rw [div_le_div_iff₀ pos (by norm_num)] at x
  have y : (Finset.univ.filter fun ω => cv_bad v C (κ ω)).card * 4 ≤ 3 * Fintype.card Ω := by exact_mod_cast x
  rw [Fintype.card_subtype]
  omega

theorem cv_rounds (v : K → Ψ → X) {τ s : ℕ}
    (h : ¬∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (κ : Ω → K), AnyPredicate.Hid (fun ω : Ω × Ψ => v (κ ω.1) ω.2) (fun ω => κ ω.1) τ s (5 / 8)) :
    ∀ i : ℕ, ∃ (L : Type) (_ : Fintype L) (C : X → L → K), Fintype.card L ≤ i * 2 ^ τ ∧ HasCirc C (i * s) ∧
      4 ^ i * Fintype.card {k // cv_bad v C k} ≤ 3 ^ i * Fintype.card K
  | 0 => ⟨Fin 0, inferInstance, fun _ => Fin.elim0, by simp, (IsProj.const _).hasCirc, by
      have := Fintype.card_le_of_injective (fun k : {k // cv_bad v (fun (_ : X) => (Fin.elim0 : Fin 0 → K)) k} => k.1) Subtype.val_injective
      omega⟩
  | i + 1 => by
    obtain ⟨L, _, C, a1, a2, a3⟩ := cv_rounds v h i
    by_cases ne : Nonempty {k // cv_bad v C k}
    · have ex : ∃ (L' : Type) (_ : Fintype L') (C' : X → L' → K), Fintype.card L' ≤ 2 ^ τ ∧ HasCirc C' s ∧
          5 / 8 < (unif ({k // cv_bad v C k} × Ψ)).pr fun ω => ∃ l, C' (v ω.1.1 ω.2) l = ω.1.1 := by
        by_contra no
        exact h ⟨{k // cv_bad v C k}, inferInstance, ne, Subtype.val, fun L' i' C' b1 b2 => not_lt.1 fun b3 => no ⟨L', i', C', b1, b2, b3⟩⟩
      obtain ⟨L', _, C', b1, b2, b3⟩ := ex
      have fr := cv_frac (Ω := {k // cv_bad v C k}) Subtype.val v C' b3
      have pj : IsProj fun p : (L → K) × (L' → K) => Sum.elim p.1 p.2 := IsProj.sumElim IsProj.id.fst IsProj.id.snd
      have l1 (k : K) (b : cv_bad v (fun x => Sum.elim (C x) (C' x)) k) : cv_bad v C k :=
        lt_of_le_of_lt (Law.pr_mono _ fun ψ ⟨l, hl⟩ => ⟨.inl l, hl⟩) b
      have l2 (k : K) (b : cv_bad v (fun x => Sum.elim (C x) (C' x)) k) : cv_bad v C' k :=
        lt_of_le_of_lt (Law.pr_mono _ fun ψ ⟨l, hl⟩ => ⟨.inr l, hl⟩) b
      have le := Fintype.card_le_of_injective (fun k : {k // cv_bad v (fun x => Sum.elim (C x) (C' x)) k} =>
        (⟨⟨k.1, l1 k.1 k.2⟩, l2 k.1 k.2⟩ : {ω : {k // cv_bad v C k} // cv_bad v C' ω.1})) fun a b e => Subtype.ext (congrArg (fun z => z.1.1) e)
      refine ⟨L ⊕ L', inferInstance, fun x => Sum.elim (C x) (C' x), ?_, (pj.comp_circ (a2.prodMk b2)).mono (by rw [Nat.add_mul]; omega), ?_⟩
      · rw [Fintype.card_sum, Nat.add_mul]; omega
      · have m := Nat.mul_le_mul_left (4 ^ i) ((Nat.mul_le_mul_left 4 le).trans fr)
        rw [pow_succ, pow_succ, Nat.mul_assoc]
        refine m.trans ?_
        rw [Nat.mul_left_comm, Nat.mul_comm (3 ^ i) 3, Nat.mul_assoc]
        exact Nat.mul_le_mul_left 3 a3
    · refine ⟨L, inferInstance, C, a1.trans (Nat.mul_le_mul_right _ (by omega)), a2.mono (Nat.mul_le_mul_right _ (by omega)), ?_⟩
      have z : Fintype.card {k // cv_bad v C k} = 0 := Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 ne)
      rw [z, Nat.mul_zero]
      exact Nat.zero_le _
end

theorem hardKeysStep : HardKeysStep := fun K Ψ X _ _ _ _ _ v n t τ s hK ht W => by
  by_contra h
  obtain ⟨L, _, C, a1, a2, a3⟩ := cv_rounds v h (3 * (n + 1))
  have i : 3 * (n + 1) ≤ 2 ^ t := by omega
  obtain ⟨k, hk⟩ := W L C (a1.trans (by rw [pow_add, Nat.mul_comm (2 ^ τ)]; exact Nat.mul_le_mul_right _ i)) (a2.mono (Nat.mul_le_mul_right _ i))
  have : Nonempty {k // cv_bad v C k} := ⟨⟨k, hk⟩⟩
  have pos : 1 ≤ Fintype.card {k // cv_bad v C k} := Fintype.card_pos
  have b1 := ((Nat.mul_le_mul_left _ pos).trans a3).trans (Nat.mul_le_mul_left _ (hK.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ n))))
  rw [pow_mul, pow_mul, Nat.mul_one, ← Nat.mul_pow] at b1
  exact absurd b1 (not_le.2 (Nat.pow_lt_pow_left (by decide) (Nat.succ_ne_zero n)))

end BlockCiphers.LargeSBoxes
