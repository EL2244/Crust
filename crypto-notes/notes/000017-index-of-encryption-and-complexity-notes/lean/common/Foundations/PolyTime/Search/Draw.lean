import Foundations.Prob.NearUniform
import Foundations.PolyTime.Search.Numbering

/-! Computing nearly uniform elements from coins, and selecting among many draws the first that passes a test. -/

noncomputable section

namespace Pke.Unif

universe u

variable {α : Type u} {e : α → Tree} {Ω Ω' ι : α → Type} [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Coded (Ω' a)]
  [∀ a, Finite (Ω' a)] [∀ a, Coded (ι a)] [∀ a, Finite (ι a)]

/-- For every computed precision `R`, one computes an element from coins in such a way that each element has
at least `1 - 1 / (R + 1)` times its probability under the uniform distribution. -/
def Drawable (e : α → Tree) (Ω : α → Type) [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] : Prop :=
  ∀ R : α → ℕ, PTime e R → ∃ (I : α → Type) (_ : ∀ a, Coded (I a)) (_ : ∀ a, Fintype (I a))
    (d : ∀ a, (I a → F2) → Ω a), Listed e I ∧ PTime (ext e fun a => I a → F2) (fun p => d p.1 p.2) ∧
      ∀ a ω, (1 - 1 / (R a + 1) : ℝ) / Nat.card (Ω a) ≤ (unif (I a → F2)).pr fun y => d a y = ω

/-- Apart from a small remainder, the long strings are split into equally large classes, one per element. -/
theorem Listed.drawable [∀ a, Nonempty (Ω a)] (h : Listed e Ω) : Drawable e Ω := by
  intro R hR
  let b (a : α) : ℕ := Nat.log 2 (Nat.card (Ω a) * (R a + 1)) + 1
  have hb : PTime e b := by unfold b; ptime
  have lower (a) : Nat.card (Ω a) * (R a + 1) ≤ 2 ^ b a := (Nat.lt_pow_succ_log_self one_lt_two _).le
  have upper : PBound e fun a => 2 ^ b a := ((h.pbound_card.mul hR.succ.pbound).mul (.const 2)).of_le fun a =>
    Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (Nat.mul_pos Nat.card_pos (R a).succ_pos).ne')
  have (a : α) : Nonempty (Fin (2 ^ b a / Nat.card (Ω a))) := ⟨⟨0, Nat.div_pos
    ((Nat.le_mul_of_pos_right _ (R a).succ_pos).trans (lower a)) Nat.card_pos⟩⟩
  obtain ⟨σ, π, -, hπ, inv⟩ := Listed.exists_retraction (ι := fun a => Ω a × Fin (2 ^ b a / Nat.card (Ω a)))
    (by ptime) (.cube hb upper) fun a => by simpa [Nat.card_fun] using Nat.mul_div_le ..
  refine ⟨fun a => Fin (b a), inferInstance, inferInstance, fun a y => (π a y).1, .fin hb, hπ.unlam.fst, fun a ω => ?_⟩
  refine (share_le_div Nat.card_pos (lower a)).trans (le_of_eq_of_le ?_ (div_le_pr_unif (σ := fun j => σ a (ω, j))
    ((Function.LeftInverse.injective (inv a)).comp (Prod.mk_right_injective ω)) fun j => congrArg Prod.fst (inv ..)))
  simp

theorem Drawable.prod (h : Drawable e Ω) (h' : Drawable e Ω') : Drawable e fun a => Ω a × Ω' a := by
  intro R hR
  have hR' : PTime e fun a => 2 * (R a + 1) := by ptime
  obtain ⟨I, _, _, d, hI, hd, share⟩ := h _ hR'
  obtain ⟨I', _, _, d', hI', hd', share'⟩ := h' _ hR'
  refine ⟨fun a => I a ⊕ I' a, inferInstance, inferInstance,
    fun a y => (d a fun i => y (.inl i), d' a fun i => y (.inr i)), hI.sum hI', by ptime, fun a ω => ?_⟩
  have := share_le_pr_pair (share_nonneg _) (share a ω.1) (share' a ω.2)
  rw [← law_bijective (Equiv.sumArrowEquivProdArrow (I a) (I' a) F2).bijective] at this
  exact (div_le_div_of_nonneg_right (share_le_pow 2 _) (Nat.cast_nonneg _)).trans this

theorem Drawable.pi {δ : ∀ a, ι a → Type} [∀ a i, Coded (δ a i)] [∀ a i, Finite (δ a i)] (h : Listed e ι)
    (h' : Drawable (ext e ι) fun p => δ p.1 p.2) : Drawable e fun a => ∀ i, δ a i := by
  intro R hR
  have := fun a => Fintype.ofFinite (ι a)
  obtain ⟨I, _, _, d, hI, hd, share⟩ := h' (fun p => Fintype.card (ι p.1) * (R p.1 + 1)) (by ptime)
  refine ⟨fun a => Σ i, I ⟨a, i⟩, inferInstance, inferInstance, fun a y i => d ⟨a, i⟩ fun j => y ⟨i, j⟩,
    h.sigma (δ := fun a i => I ⟨a, i⟩) hI, by ptime, fun a ω => ?_⟩
  have := share_le_pr_pi (Ω := δ a) (X := fun i => d ⟨a, i⟩) (share_nonneg (Fintype.card (ι a) * (R a + 1)))
    fun i => share ⟨a, i⟩ (ω i)
  rw [← law_bijective (Equiv.piCurry fun i (_ : I ⟨a, i⟩) => F2).bijective] at this
  exact (div_le_div_of_nonneg_right (share_le_pow _ _) (Nat.cast_nonneg _)).trans this

/-- Drawing and testing: suppose a decided test is passed by at least half of the elements. Then, outside a
fraction `2 ^ -J` of the coins, among many draws there is a first one that passes the test. -/
theorem Drawable.exists_pick [∀ a, Nonempty (Ω a)] (h : Drawable e Ω) {P : ∀ a, Ω a → Prop}
    (hP : PDec (ext e Ω) fun p => P p.1 p.2) {J : α → ℕ} (hJ : PTime e J) :
    ∃ (b : α → ℕ) (pick : ∀ a, V (b a) → Ω a), PTime e b ∧ PTime (ext e fun a => V (b a)) (fun p => pick p.1 p.2) ∧
      ∀ a, Rare 1 (fun ω => ¬P a ω) → Rare (J a) fun y => ¬P a (pick a y) := by
  obtain ⟨I, _, _, d, hI, hd, share⟩ := h (fun _ => 1) (.const 1)
  have places : Listed e fun a => Fin (3 * J a + 1) × I a := by ptime
  obtain ⟨φ, hφ, -⟩ := places.exists_equivFin
  let b (a : α) : ℕ := Fintype.card (Fin (3 * J a + 1) × I a)
  let draw (a : α) (y : V (b a)) (j : Fin (3 * J a + 1)) : Ω a := d a fun i => y (φ a (j, i))
  have hdraw : PTime (ext (ext e fun a => V (b a)) fun p => Fin (3 * J p.1 + 1)) fun p => draw p.1.1 p.1.2 p.2 := by
    unfold draw
    ptime
  -- a draw that passes unless every draw fails
  obtain ⟨j, hj, good⟩ := PDec.exists_ptime (e := ext e fun a => V (b a))
    (p := fun p j => ¬P p.1 (draw p.1 p.2 j) → ∀ k, ¬P p.1 (draw p.1 p.2 k)) (by ptime) (by ptime)
    fun _ => forall_imp_iff_exists_imp.1 id
  refine ⟨b, fun a y => draw a y (j ⟨a, y⟩), .fintypeCard places, by ptime, fun a half => ?_⟩
  have often : 1 / 4 ≤ (law (d a)).pr (P a) := by
    have := mul_pr_unif_le (μ := law (d a)) (share a) (P a)
    rw [Rare, Law.pr_not] at half
    norm_num at this half ⊢
    linarith
  exact ((rare_forall_not often (J a)).comp_equiv (((φ a).symm.arrowCongr (.refl F2)).trans (.curry ..))).mono
    fun y => good ⟨a, y⟩

end Pke.Unif
