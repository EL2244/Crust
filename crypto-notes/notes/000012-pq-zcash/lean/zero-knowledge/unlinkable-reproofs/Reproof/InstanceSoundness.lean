import Reproof.LineLemma
import Reproof.AccumulationCheck
import Reproof.InstancePwi
/-! Round errors of the Ligero variant, with unique decoding as the extractor (Theorem 14(b)). -/
open Finset Classical Polynomial
noncomputable section
namespace Reproofs
open Law
attribute [local irreducible] Law.E Law.bind Law.map Law.pi Law.unif Law.ret
namespace Inst
variable {F κ : Type} [Field F] [Fintype κ] (S : Inst F κ) {Δ : ℕ}
set_option linter.unusedSectionVars false

theorem vanish {p : F[X]} {d : ℕ} (hp : p.degree < d) (B : Finset S.L) (hB : B.card + d ≤ S.L.card)
    (h : ∀ ζ ∉ B, p.eval ζ.1 = 0) : p = 0 :=
  eq_zero_of_degree_lt_of_eval_index_eq_zero (v := Subtype.val) Bᶜ Subtype.val_injective.injOn
    (dmono hp (by rw [card_compl, Fintype.card_coe]; omega)) fun ζ hζ => h ζ (mem_compl.mp hζ)

def Code : Submodule F (S.L → F) := (degreeLT F S.lam0).map (LinearMap.pi fun ζ => leval ζ.1)
theorem agree_iff (B y) :
    Agree S.Code B y ↔ ∃ p : F[X], p.degree < S.lam0 ∧ ∀ ζ ∉ B, y ζ = p.eval ζ.1 :=
  ⟨fun ⟨_, ⟨p, hp, e⟩, h⟩ => ⟨p, mem_degreeLT.mp hp, fun ζ z => by rw [h ζ z, ← e]; rfl⟩,
   fun ⟨p, hp, h⟩ => ⟨_, ⟨p, mem_degreeLT.mpr hp, rfl⟩, h⟩⟩

theorem decodes_unique (hΔ : 2 * Δ + S.lam0 ≤ S.L.card) {f a b} (ha : S.Decodes Δ f a)
    (hb : S.Decodes Δ f b) : a = b := by
  obtain ⟨B, k, h⟩ := ha; obtain ⟨B', k', h'⟩ := hb
  funext i
  refine sub_eq_zero.mp (S.vanish (dsub (h i).1 (h' i).1) (B ∪ B')
    (by have := card_union_le B B'; omega) fun ζ z => ?_)
  rw [eval_sub, ← (h i).2 ζ (by grind), ← (h' i).2 ζ (by grind), sub_self]

def Xi (Δ : ℕ) (x : Fin S.nM → F) (f : S.L → Col F κ) (ξ : F) : Prop := ∃ ψ : F[X],
  ψ.degree < S.lam1 ∧ ∑ a ∈ S.I, ψ.eval a = ∑ ρ : Fin S.nM, ξ ^ ((ρ : ℕ) + 1) * x ρ ∧
  ∃ B : Finset S.L, B.card ≤ Δ ∧ ∀ ζ ∉ B,
    ψ.eval ζ.1 = (f ζ).2.2 + ∑ p, (S.Mhat ξ p).eval ζ.1 * ext3 (f ζ).1 p

variable [Finite F]
theorem xi_le (hI : S.I.Nonempty) (hΔ : 3 * Δ + S.lam1 ≤ S.L.card) {x f ŵ} (hd : S.Decodes Δ f ŵ)
    (hn : ¬ S.Rel x fun i a => (ŵ i).eval a) : (unif F).Pr (S.Xi Δ x f) ≤ S.nM / Nat.card F := by
  by_cases ex : ∃ ξ', S.Xi Δ x f ξ'
  swap
  · push Not at ex; simp only [Pr, ex, ite_false, E_const]; positivity
  obtain ⟨ξ', ψ', d', s', B', k', e'⟩ := ex
  obtain ⟨B₀, k₀, h₀⟩ := hd
  obtain ⟨ρ₀, hρ⟩ := not_forall.mp hn
  let err : Fin S.nM → F := fun ρ =>
    ∑ p, ∑ a ∈ S.I, S.M ρ p a * ext3 (fun i a => (ŵ i).eval a) p a - x ρ
  let p : F[X] := ∑ ρ : Fin S.nM, monomial (ρ + 1) (err ρ) - C (∑ ρ : Fin S.nM, err ρ * ξ' ^ ((ρ : ℕ) + 1))
  have hp : p ≠ 0 := fun e => hρ (by
    have := congrArg (fun q => coeff q (ρ₀ + 1)) e
    simp only [p, coeff_sub, finsetSum_coeff, coeff_monomial, add_left_inj, Fin.val_inj, sum_ite_eq',
      mem_univ, ite_true, coeff_zero, coeff_C_succ, sub_zero] at this
    exact sub_eq_zero.mp this)
  refine le_trans (Pr_mono _ ?_) (roots_le p hp (by
    rw [natDegree_sub_C]
    exact natDegree_sum_le_of_forall_le _ _ fun ρ _ => (natDegree_monomial_le _).trans ρ.2))
  rintro ξ - ⟨ψ, d, s, B, k, e⟩
  have cd := S.corr_deg hI fun i => (h₀ i).1
  have z := S.vanish (dsub (dsub d d') (dsub (cd ξ) (cd ξ'))) (B₀ ∪ B ∪ B')
    (by have := card_union_le (B₀ ∪ B) B'; have := card_union_le B₀ B; omega) fun ζ z => by
      have : (f ζ).1 = fun i => (ŵ i).eval ζ.1 := funext fun i => (h₀ i).2 ζ (by grind)
      simp only [eval_sub, corr_eval, e ζ (by grind), e' ζ (by grind), this]; ring
  have := congrArg (fun q => ∑ a ∈ S.I, eval a q) z
  simp only [eval_sub, sum_sub_distrib, s, s', eval_zero, sum_const_zero,
    S.corr_sum (w := fun i a => (ŵ i).eval a) fun _ _ _ => rfl] at this
  simp only [p, err, eval_sub, eval_finsetSum, eval_monomial, eval_C, mul_sub, sum_sub_distrib,
    mul_comm _ (_ ^ _)]
  linear_combination -this

theorem miss_le [Nonempty S.L] (B : Finset S.L) (hB : Δ + 1 ≤ B.card) :
    ((unif (Fin S.t → S.L)).Pr fun c => ∀ q, c q ∉ B) ≤ (1 - (Δ + 1) / S.L.card) ^ S.t := by
  have e : ∀ c : Fin S.t → S.L, ind (∀ q, c q ∉ B) = ∏ q, ind (c q ∉ B) := fun c => by
    by_cases h : ∀ q, c q ∉ B
    · simp [ind, h]
    · obtain ⟨q, hq⟩ := not_forall.mp h
      rw [prod_eq_zero (mem_univ q) (by simp only [ind, hq, ite_false])]; simp only [ind, h, ite_false]
  rw [Pr_ind, ← pi_unif (A := fun _ => S.L)]
  simp only [e]
  rw [E_pi_prod _ fun _ ζ => ind (ζ ∉ B), prod_const, card_univ, Fintype.card_fin, ← Pr_ind]
  refine pow_le_pow_left₀ (Pr_nonneg _ _) ?_ _
  rw [Pr_not, Pr_unif, Fintype.card_coe, filter_mem_eq_inter, univ_inter]
  gcongr; exact_mod_cast hB

theorem bad_event_bounds [Nonempty S.L] (hI : S.I.Nonempty) (ht : 1 ≤ S.t) (hΔ : 3 * Δ + S.lam1 ≤ S.L.card) :
    ∃ (Bad₁ : _ → _ → S.Chal → Prop) (Bad₂ : _ → S.Chal → F[X] × F[X] → S.Chal → Prop),
      (∀ x f, (unif S.Chal).Pr (Bad₁ x f) ≤ max ((Δ + 1 : ℝ) / (Nat.card F - 1)) (S.nM / Nat.card F)) ∧
      (∀ f c₁ ψ, (unif S.Chal).Pr (Bad₂ f c₁ ψ) ≤ (1 - (Δ + 1) / S.L.card) ^ S.t) ∧
      ∀ x f c₁ ψ c₂, S.Accept x c₁ c₂ ψ f → ¬ Bad₁ x f c₁ → ¬ Bad₂ f c₁ ψ c₂ →
        ∃ ŵ, S.Decodes Δ f ŵ ∧ S.Rel x fun i a => (ŵ i).eval a := by
  have := Fintype.ofFinite F
  have l1 := hI.card_pos
  have l2 := card_le_univ S.L
  let Fail : (S.L → Col F κ) → S.Chal → F[X] × F[X] → Finset S.L := fun f c ψ => univ.filter fun ζ =>
    ¬ (ψ.1.eval ζ.1 = (f ζ).2.1 + ∑ i, c.1.1 i * (f ζ).1 i ∧
      ψ.2.eval ζ.1 = (f ζ).2.2 + ∑ p, (S.Mhat c.1.2 p).eval ζ.1 * ext3 (f ζ).1 p)
  refine ⟨fun x f c => ((¬ ∃ ŵ, S.Decodes Δ f ŵ) ∧
      Close S.Code Δ ((fun ζ => (f ζ).2.1) + ∑ i, c.1.1 i • fun ζ => (f ζ).1 i)) ∨
      ((∃ ŵ, S.Decodes Δ f ŵ ∧ ¬ S.Rel x fun i a => (ŵ i).eval a) ∧ S.Xi Δ x f c.1.2),
    fun f c₁ ψ c₂ => Δ + 1 ≤ (Fail f c₁ ψ).card ∧ ∀ q, c₂.2 q ∉ Fail f c₁ ψ,
    fun x f => ?_, fun f c₁ ψ => ?_, fun x f c₁ ψ c₂ acc b₁ b₂ => ?_⟩
  · simp only [Pr_ind, E_unif_prod, E_const]
    by_cases g : ∃ ŵ, S.Decodes Δ f ŵ
    · refine le_max_of_le_right (E_le _ fun α => ?_)
      by_cases g' : ∃ ŵ, S.Decodes Δ f ŵ ∧ ¬ S.Rel x fun i a => (ŵ i).eval a
      · obtain ⟨ŵ, a, b⟩ := g'
        exact (E_mono _ fun ξ => ind_mono fun h => (h.resolve_left fun n => n.1 g).2).trans
          (S.xi_le hI hΔ a b)
      · simp only [g, g', not_true, false_and, or_self, ind, ite_false, E_const]; positivity
    · refine le_max_of_le_left (le_trans (E_mono _ fun α => E_le _ fun ξ => ind_mono fun h =>
        (h.resolve_right fun ⟨⟨ŵ, a, _⟩, _⟩ => g ⟨ŵ, a⟩).2) (not_lt.mp fun h => g ?_))
      obtain ⟨B, k, -, a⟩ := correlated_agreement (Code := S.Code) (Δ := Δ) (by
        rintro _ ⟨p, hp, rfl⟩ B k z
        rw [S.vanish (mem_degreeLT.mp hp) B (by unfold lam1 lam0 at *; omega) z, map_zero])
        (by rw [Nat.card_eq_fintype_card]; unfold lam1 lam0 at *; omega) _ _ h
      simp only [agree_iff] at a
      choose ŵ a using a
      exact ⟨ŵ, B, k, a⟩
  · simp only [Pr_ind, E_unif_prod, E_const]
    by_cases g : Δ + 1 ≤ (Fail f c₁ ψ).card
    · exact (E_mono _ fun c => ind_mono And.right).trans (S.miss_le _ g)
    · simp only [g, false_and, ind, ite_false, E_const]
      have : (Δ + 1 : ℝ) ≤ S.L.card := by exact_mod_cast (by unfold lam1 lam0 at *; omega)
      exact pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ this (Nat.cast_nonneg _))) _
  · have k : (Fail f c₁ ψ).card ≤ Δ := not_lt.mp fun h => b₂ ⟨h, fun q m =>
      (mem_filter.mp m).2 (acc.2.2.2 _ ⟨q, rfl⟩)⟩
    have ok := fun ζ (z : ζ ∉ Fail f c₁ ψ) => not_not.mp fun n => z (mem_filter.mpr ⟨mem_univ _, n⟩)
    obtain ⟨ŵ, hw⟩ : ∃ ŵ, S.Decodes Δ f ŵ := not_not.mp fun n => b₁ (Or.inl ⟨n, _, k,
      (S.agree_iff _ _).mpr ⟨ψ.1, acc.1, fun ζ z => by simp [(ok ζ z).1]⟩⟩)
    exact ⟨ŵ, hw, not_not.mp fun n => b₁ (Or.inr ⟨⟨ŵ, hw, n⟩, ψ.2, acc.2.1, acc.2.2.1, _, k,
      fun ζ z => (ok ζ z).2⟩)⟩
end Inst
end Reproofs
