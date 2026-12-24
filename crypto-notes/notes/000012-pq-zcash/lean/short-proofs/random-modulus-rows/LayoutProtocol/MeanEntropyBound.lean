import LayoutProtocol.UniformProbability
import LayoutProtocol.KeyedLawDefs
/-! keyed_hash_divergence, the relative-entropy bound L5 of notes/short-proofs/proof-codecs-split-merge.md. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
open Complex ComplexConjugate
section
variable {G S A : Type} [AddCommGroup G] [Fintype G] [AddCommGroup S] [Fintype S] [Fintype A]

lemma parseval (c : AddChar G ℂ → ℂ) :
    ∑ g, normSq (∑ χ, c χ * χ g) = Fintype.card G * ∑ χ, normSq (c χ) := by
  apply ofReal_injective
  push_cast
  simp only [← mul_conj, map_sum, map_mul, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun χ _ => ?_
  rw [sum_comm, sum_congr rfl fun χ' _ => show _ = c χ * conj (c χ') * ∑ g, (χ - χ') g by
    rw [mul_sum]
    exact sum_congr rfl fun g _ => by rw [AddChar.sub_apply, AddChar.map_neg_eq_conj]; ring]
  simp [AddChar.sum_eq_ite, sub_eq_zero, mul_comm]

/-- averaging over random subgroups -/
lemma mixing (ι : A → S →+ G) {n : ℕ} (hn : ∀ χ : AddChar G ℂ, χ ≠ 0 → #{a | χ.compAddMonoidHom (ι a) = 0} ≤ n)
    (f : G → ℝ) : ∑ a, ∑ g, ((∑ s, f (g + ι a s)) / Fintype.card S - (∑ g, f g) / Fintype.card G) ^ 2 ≤
      n * ∑ g, f g ^ 2 := by
  have hS : (Fintype.card S : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨c, hc⟩ : ∃ c : AddChar G ℂ → ℂ, ∀ g, (f g : ℂ) = ∑ χ, c χ * χ g :=
    ⟨_, fun g => by simpa using (congrFun ((AddChar.complexBasis G).sum_repr fun g => (f g : ℂ)) g).symm⟩
  have sq : ∀ x : ℝ, x ^ 2 = normSq x := fun x => by rw [normSq_ofReal, _root_.sq]
  have e : ∀ a g, (((∑ s, f (g + ι a s)) / Fintype.card S - (∑ g, f g) / Fintype.card G : ℝ) : ℂ) =
      ∑ χ : AddChar G ℂ, (if χ ≠ 0 ∧ χ.compAddMonoidHom (ι a) = 0 then c χ else 0) * χ g := fun a g => by
    push_cast
    simp only [hc]
    rw [sum_comm, sum_comm (s := (univ : Finset G)), sum_div, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun χ _ => ?_
    simp only [AddChar.map_add_eq_mul, ← mul_sum, ← AddChar.compAddMonoidHom_apply, AddChar.sum_eq_ite]
    by_cases h0 : χ = 0
    · subst h0
      have : (0 : AddChar G ℂ).compAddMonoidHom (ι a) = 0 := AddChar.ext _ _ fun _ => rfl
      simp [hS, hG, this]
    · split_ifs with h1 h2 h2
      · field_simp; simp [mul_assoc]
      · exact absurd ⟨h0, h1⟩ h2
      · exact absurd h2.2 h1
      · simp
  simp only [sq, e, hc, parseval, ← mul_sum]
  rw [mul_left_comm, sum_comm, mul_sum univ _ (n : ℝ)]
  gcongr with χ
  simp only [apply_ite normSq, map_zero, ← sum_filter, sum_const, nsmul_eq_mul]
  gcongr
  · exact normSq_nonneg _
  by_cases h0 : χ = 0
  · simp [h0]
  · exact le_trans (card_le_card fun a ha => by simpa [h0] using ha) (hn χ h0)
end

variable {E V D : Type} [Field E] [Fintype E] [AddCommGroup V] [Fintype V] [Fintype D] {m : ℕ}
def graph (cut : (Fin m → E) →+ V) (α : E) : E →+ E × V where
  toFun s := (s, cut fun i => α ^ ((i : ℕ) + 1) * s)
  map_zero' := by simp; exact map_zero cut
  map_add' a b := by simp only [mul_add, Prod.mk_add_mk, ← map_add]; rfl

lemma graphs {cut : (Fin m → E) →+ V} (hc : Function.Surjective cut) (χ : AddChar (E × V) ℂ) (h0 : χ ≠ 0) :
    #{α | χ.compAddMonoidHom (graph cut α) = 0} ≤ m := by
  by_contra hn
  obtain ⟨T, t1, t2⟩ := exists_subset_card_eq (not_le.1 hn)
  let v : Fin (m + 1) → E := fun k => (T.equivFinOfCardEq t2).symm k
  have hv : Function.Injective v := Subtype.val_injective.comp (T.equivFinOfCardEq t2).symm.injective
  refine h0 (AddChar.ext _ _ fun g => ?_)
  obtain ⟨x, hx⟩ := hc g.2
  obtain ⟨s, hs⟩ := Matrix.vecMul_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
    (Matrix.det_vandermonde_ne_zero_iff.2 hv).isUnit) (Fin.cons g.1 x)
  have e : g = ∑ k, graph cut (v k) (s k) := by
    refine Prod.ext ?_ ?_
    · simpa [Matrix.vecMul, dotProduct, Prod.fst_sum, graph] using (congrFun hs 0).symm
    · simp only [Prod.snd_sum, graph, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← map_sum, ← hx]
      exact congrArg cut (funext fun i => by
        simpa [Matrix.vecMul, dotProduct, mul_comm] using (congrFun hs i.succ).symm)
  rw [e]
  refine sum_induction _ (fun g => χ g = 1) (fun a b ha hb => by rw [AddChar.map_add_eq_mul, ha, hb, mul_one])
    (AddChar.map_zero_eq_one χ) fun k _ => ?_
  exact DFunLike.congr_fun (mem_filter.1 (t1 ((T.equivFinOfCardEq t2).symm k).2)).2 (s k)

theorem keyed_hash_divergence {E V D : Type} [Field E] [Fintype E] [AddCommGroup V] [Fintype V] [Fintype D] {m : ℕ}
    (h : E × V → D) (cut : (Fin m → E) →+ V) (hc : Function.Surjective cut) :
    (∑ a, KL (keyed h cut a) fun d => (∑ a, keyed h cut a d) / Fintype.card (E × V)) / Fintype.card (E × V) ≤
      m * Fintype.card D / Fintype.card E := by
  have hE : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have hG : (0 : ℝ) < Fintype.card (E × V) := by exact_mod_cast Fintype.card_pos
  let f : D → E × V → ℝ := fun d g => if h g = d then 1 else 0
  -- the average over the coset of g
  have av : ∀ d α (g : E × V), (∑ s, f d (g + graph cut α s)) / Fintype.card E =
      keyed h cut (α, g.2 - (graph cut α g.1).2) d := fun d α g => by
    rw [keyed, Pr_eq_sum]
    refine congrArg (· / _) (Fintype.sum_equiv (Equiv.addLeft g.1) _ _ fun s => ?_)
    have : g + graph cut α s = (g.1 + s, g.2 - (graph cut α g.1).2 + (graph cut α (g.1 + s)).2) :=
      Prod.ext rfl (by simp [← add_assoc])
    rw [this]; rfl
  have re : ∀ F : E × V → ℝ, ∑ α, ∑ g : E × V, F (α, g.2 - (graph cut α g.1).2) = Fintype.card E * ∑ a, F a :=
    fun F => by
    simp only [Fintype.sum_prod_type, mul_sum (s := (univ : Finset E))]
    refine sum_congr rfl fun α _ => ?_
    exact (sum_congr rfl fun s _ => Equiv.sum_comp (Equiv.subRight (graph cut α s).2) fun u => F (α, u)).trans
      (by simp)
  have mean : ∀ d, ∑ a, keyed h cut a d = ∑ g, f d g := fun d => by
    refine mul_left_cancel₀ hE.ne' ?_
    rw [← re fun a => keyed h cut a d]
    simp only [← av, ← sum_div]
    rw [sum_congr rfl fun α _ => show ∑ g, ∑ s, f d (g + graph cut α s) = ∑ _s : E, ∑ g, f d g from sum_comm.trans (sum_congr rfl fun s _ =>
      Equiv.sum_comp (Equiv.addRight (graph cut α s)) (f d))]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  rw [div_le_iff₀ hG]
  simp only [KL]
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ (m / Fintype.card E * Fintype.card (E × V) : ℝ) fun d _ => ?_).trans_eq (by
    rw [card_univ, nsmul_eq_mul]; ring)
  set Q := (∑ a, keyed h cut a d) / Fintype.card (E × V) with hQ
  have k0 : ∀ a, 0 ≤ keyed h cut a d := fun a => Pr_nonneg _
  rcases (show 0 ≤ Q from div_nonneg (sum_nonneg fun a _ => k0 a) hG.le).eq_or_lt with q0 | q0
  · simp only [← q0, div_zero, Real.log_zero, mul_zero, sum_const_zero]; positivity
  have var := mixing (graph cut) (graphs hc) (f d)
  have f2 : ∑ g, f d g ^ 2 = Fintype.card (E × V) * Q := by
    rw [hQ, mean, mul_div_cancel₀ _ hG.ne']
    exact sum_congr rfl fun g _ => by simp [f]
  simp only [av, ← mean, ← hQ] at var
  rw [re fun a => (keyed h cut a d - Q) ^ 2, f2] at var
  refine (sum_le_sum (g := fun a => (keyed h cut a d - Q) ^ 2 / Q + (keyed h cut a d - Q)) fun a _ => ?_).trans ?_
  · rcases (k0 a).eq_or_lt with e | e
    · rw [← e]; field_simp; simp
    · refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos e q0)) e.le).trans_eq ?_
      field_simp; ring
  · rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hQ, mul_div_cancel₀ _ hG.ne',
      sub_self, add_zero, ← hQ, ← sum_div, div_le_iff₀ q0, mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hE, mul_comm]
    exact var
end ClaimLayer.LayerProofs
