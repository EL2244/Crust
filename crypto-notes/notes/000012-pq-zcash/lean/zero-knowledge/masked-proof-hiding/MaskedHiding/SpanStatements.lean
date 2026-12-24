import MaskedHiding.MonicOnto
/-! The eq polynomial, code polynomials, the passing share of an attempt, and spans of points. -/
open Finset Classical Module
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding
variable {E K : Type} [Field E] [Field K] [Finite E] [Finite K] [Algebra (ZMod 2) K] [Algebra E K]

omit [Finite K] in
/-- eqv is the multilinear eq, and its values sum to 1 -/
theorem eq_is_eq {n : ℕ} (r : Fin n → K) :
    (∀ b, eqv r b = ∏ j, (1 + r j + if b j then 1 else 0)) ∧ ∑ b, eqv r b = 1 := by
  have := char2 (K := K)
  refine ⟨fun b => prod_congr rfl fun j _ => ?_, ?_⟩
  · split_ifs
    · rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
    · rw [add_zero, CharTwo.sub_eq_add]
  · have := prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) fun j b => if b then r j else 1 - r j
    rw [Fintype.piFinset_univ] at this
    simpa [eqv] using this.symm

theorem spans_avoid (hK : Nat.card K = 2 ^ 128) (U : Submodule (ZMod 2) K) {e : ℕ}
    (he : finrank (ZMod 2) U = e) :
    ((unif K).Pr fun r => finrank (ZMod 2) (U ⊔ scale r U : Submodule (ZMod 2) K) ≠ 2 * e)
      ≤ 2 ^ (2 * e) / 2 ^ 128 := by
  refine (Pr_le _ fun r hr => ?_).trans (sA hK e U he.ge)
  have a := Submodule.finrank_sup_add_finrank_inf_eq U (scale r U)
  have b : finrank (ZMod 2) (scale r U) ≤ finrank (ZMod 2) U := Submodule.finrank_map_le _ _
  omega

theorem spans_scale (U : Submodule (ZMod 2) K) :
    ((unif K).E fun r => (Nat.card (ann (U ⊔ scale r U)) : ℝ) - 1)
      ≤ (Nat.card (ann U) : ℝ) ^ 2 / Nat.card K := by
  refine (span_ann_expect U U).trans ?_
  rw [sq, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem spans_rank (hK : Nat.card K = 2 ^ 128) :
    (∀ j ≤ 5, ((unif (Fin j → K)).Pr fun r => finrank (ZMod 2) (eqSpan (ZMod 2) r) ≠ 2 ^ j)
      ≤ 2 ^ (-95.9 : ℝ)) ∧
    ((unif (Fin 13 → K)).Pr fun r => eqSpan (ZMod 2) r ≠ ⊤) ≤ 2 ^ (-95.9 : ℝ) := by
  refine ⟨fun j hj => le_trans (b := PS (ZMod 2) K j (2 ^ j)) (Pr_le _ fun r hr => ?_)
    (le_trans ?_ pow959), (Pr_le _ fun r hr => ?_).trans ((PS_13 hK).trans pow959)⟩
  · have : finrank (ZMod 2) (eqSpan (ZMod 2) r) ≤ Fintype.card (Fin j → Bool) := finrank_range_le_card _
    simp at this; omega
  · obtain ⟨a, b, c, d, e⟩ := PS_small hK
    interval_cases j
    · exact PS_zero.le.trans (by norm_num)
    · exact a.trans (by norm_num)
    · exact b.trans (by norm_num)
    · exact c.trans (by norm_num)
    · exact d.trans (by norm_num)
    · exact e.trans (by norm_num)
  · by_contra hc; exact hr (top_of_rank (by rwa [rank2 hK]))

omit [Algebra (ZMod 2) K] in
theorem spans_cover (hE : Nat.card E = 2 ^ 32) (hK : Nat.card K = 2 ^ 128)
    (G : Submodule E ((Fin 8 → Bool) → E)) (hG : finrank E (((Fin 8 → Bool) → E) ⧸ G) ≤ 125) :
    ((unif (Fin 8 → K)).Pr fun η => ¬ ∀ x : K, ∃ h ∈ G, mlv η h = x) ≤ 29.01 / 2 ^ 96 := by
  have := G.finrank_quotient_add_finrank
  refine (Pr_le _ fun η h e => h fun x => ?_).trans (span_map_full_prob hE hK G (by simp at this; omega))
  exact e.ge (Submodule.mem_top (x := x))

omit [Algebra (ZMod 2) K] in
theorem inL_is_L (L : Subfield K) (hL : Nat.card L = 2 ^ 64) (x : K) : InL x ↔ x ∈ L := inL_iff L hL x

/-- An attempt of n steps.  Last two parts: the failing share, and released coins pass. -/
theorem passing_coins_good {F : Type} [Field F] [Finite F] [Algebra F K] (hF : Nat.card F = 2 ^ 16)
    (hK : Nat.card K = 2 ^ 128) (P : Leaf F K) {n : ℕ} (h1 : P.q + 24 ≤ n) (h2 : n < 80) :
    (∀ h, P.Passing n h → P.Good n h) ∧
    (∀ i ≤ n, ∀ h, P.Passing i h → ∃ h', (∀ l < i, h' l = h l) ∧ P.Passing n h') ∧
    ((P.run n).Pr fun o => o = none) < 1 / 2 ^ 165 ∧
    (∀ i h, i ≠ P.q + 16 → P.Passing i h → ((unif (Ans K)).Pr fun c => ¬ P.Ok i h c) < 1 / 2 ^ 15) ∧
    ∀ h, (P.run n).w (some h) ≠ 0 → P.Passing n h :=
  ⟨fun _ => P.good hF h1, fun i hi h p => by simpa [hi] using P.extend hF hK p (n - i),
    P.stop_lt hF hK h2, fun _ _ a b => P.share hF hK a b, P.run_supp n⟩

omit [Finite E] [Finite K] in
/-- the early tests "(T4) at t = 0" and "the X span K" follow from (T4) and (T2) -/
theorem early_tests {t s m : ℕ} (val : Fin t → Low → E) (con : Fin s → Fin 2 → E) (η : Fin s → Pin K m)
    (r : Ring K) (σ : Fin 32 → K) (z : Fin 7 → K) :
    (T4 val con η → T4 (t := 0) Fin.elim0 con η) ∧ (T2 r σ z → Submodule.span (ZMod 2)
      (Set.range fun p : (Fin 7 → Bool) × (Fin 6 → Bool) => ringX r p.1 p.2) = ⊤) := by
  refine ⟨fun h => ⟨fun _ b => (h.1 0 b).imp fun _ e => ⟨fun i => i.elim0, e.2⟩, h.2⟩, fun h => ?_⟩
  have := congrArg (Submodule.map (LinearMap.fst (ZMod 2) K K)) h
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
    LinearMap.range_eq_top.mpr LinearMap.fst_surjective] at this
  exact this

omit [Algebra (ZMod 2) K] in
/-- (T4) in the form the tests check: independence over K of the points and the conjugates of each pin -/
theorem pin_indep_coded {t s m : ℕ} (val : Fin t → Low → E) (con : Fin s → Fin 2 → E) (η : Fin s → Pin K m) :
    T4 val con η ↔ LinearIndependent K (Sum.elim (fun i c => algebraMap E K (val i c))
      fun (p : Fin s × (K ≃ₐ[E] K)) c => p.2 (pinW (con p.1) (η p.1) c)) ∧ ∀ j, (η j).2.2 ≠ 1 :=
  and_congr_left' (onto_iff val fun j => pinW (con j) (η j))

/-- X c: code polynomials; idx: number of a low place; ω: the coins that name the
t ω distinct points; m: place coordinates after the tenth; con: the constants of the pins. -/
theorem early_test_failure (hE : Nat.card E = 2 ^ 32) (hK : Nat.card K = 2 ^ 128)
    (X : ℕ → Polynomial E) (hX : ∀ c, (X c).Monic ∧ (X c).natDegree = c) (idx : Low ≃ Fin 1024)
    {m : ℕ} (hm : m ≤ 11) (i₀ : Fin 20 → Bool) (con : Fin 14 → Fin 2 → E)
    {Ω : Type} (ν : Law Ω) (t : Ω → ℕ) (ht : ∀ ω, t ω ≤ 63) (pt : ∀ ω, Fin (t ω) → E)
    (hp : ∀ ω, Function.Injective (pt ω)) :
    let pass := fun ω (c : Coins K m) => Pass i₀ (fun i l => (X (idx l)).eval (pt ω i)) con c
    let fail := (ν.bind fun ω => (unif (Coins K m)).map fun c => (ω, c)).Pr fun x => ¬ pass x.1 x.2
    fail < 410 / 2 ^ 96 ∧ fail < 1 / 2 ^ 87 ∧ ∀ ω, ∃ c, pass ω c := by
  intro pass fail
  have a : ∀ ω, ((unif (Coins K m)).Pr fun c => ¬ pass ω c) ≤ 409 / 2 ^ 96 := fun ω =>
    pass_fail hE hK (ht ω) hm i₀ _ (interp X (fun c => (hX c).1) (fun c => (hX c).2) _ (hp ω)
      (fun l => idx l) fun n hn => ⟨idx.symm ⟨n, by have := ht ω; omega⟩, by simp⟩) con
  have b : fail ≤ 409 / 2 ^ 96 := by
    simp only [fail, Pr, E_bind, E_map]; exact E_le _ a
  refine ⟨b.trans_lt (by norm_num), b.trans_lt (by norm_num), fun ω => ?_⟩
  by_contra hc
  have := a ω
  rw [Pr_not, Pr_false _ (not_exists.mp hc)] at this
  norm_num at this

/-- non-vacuity: the fields, polynomials, numbering and 63 points exist -/
theorem spans_instance : ∃ (E K : Type) (_ : Field E) (_ : Field K) (_ : Finite E) (_ : Finite K)
    (_ : Algebra (ZMod 2) K) (_ : Algebra E K) (X : ℕ → Polynomial E) (_ : Low ≃ Fin 1024) (pt : Fin 63 → E),
    Nat.card E = 2 ^ 32 ∧ Nat.card K = 2 ^ 128 ∧ (∀ c, (X c).Monic ∧ (X c).natDegree = c) ∧
    Function.Injective pt := by
  have e := GaloisField.card 2 32 (by norm_num)
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := GaloisField 2 32)
    (L := GaloisField 2 128) (by rw [GaloisField.finrank 2 (by norm_num), GaloisField.finrank 2 (by norm_num)]; norm_num)
  have := Fintype.ofFinite (GaloisField 2 32)
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 63) (β := GaloisField 2 32)
    (by rw [← Nat.card_eq_fintype_card (α := GaloisField 2 32), e]; simp)
  exact ⟨GaloisField 2 32, GaloisField 2 128, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, f.toRingHom.toAlgebra, fun c => Polynomial.X ^ c, Fintype.equivFinOfCardEq (by simp), p,
    e, GaloisField.card 2 128 (by norm_num), fun c => ⟨Polynomial.monic_X_pow c, by simp⟩, p.injective⟩
end MaskedHiding.HidingStatements
