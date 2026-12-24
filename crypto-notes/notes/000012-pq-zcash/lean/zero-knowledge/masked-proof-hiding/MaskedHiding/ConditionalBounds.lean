import Reproof.Expectations
import MaskedHiding.SpanTestDefs
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {α β : Type}

theorem Pr_or (μ : Law α) (p q : α → Prop) : (μ.Pr fun a => p a ∨ q a) ≤ μ.Pr p + μ.Pr q := by
  unfold Pr; rw [← E_add]
  refine μ.E_mono fun a => ?_
  by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq]

theorem Pr_le (μ : Law α) {p q : α → Prop} (h : ∀ a, p a → q a) : μ.Pr p ≤ μ.Pr q :=
  μ.Pr_mono fun a _ => h a

theorem Pr_le_or (μ : Law α) {p q r : α → Prop} {x y : ℝ} (h : ∀ a, p a → q a ∨ r a)
    (hq : μ.Pr q ≤ x) (hr : μ.Pr r ≤ y) : μ.Pr p ≤ x + y :=
  (Pr_le μ h).trans ((Pr_or μ q r).trans (add_le_add hq hr))

theorem Pr_false (μ : Law α) {p : α → Prop} (h : ∀ a, ¬ p a) : μ.Pr p = 0 := by
  simp [Pr, h]

theorem Pr_markov (μ : Law α) {p : α → Prop} {f : α → ℝ} {c : ℝ} (hc : 0 < c) (h0 : ∀ a, 0 ≤ f a)
    (h : ∀ a, p a → c ≤ f a) : μ.Pr p ≤ μ.E f / c := by
  rw [← E_div]; refine μ.E_mono fun a => ?_
  split_ifs with hp
  · rw [le_div_iff₀ hc]; simpa using h a hp
  · exact div_nonneg (h0 a) hc.le

theorem E_count {ι : Type} (μ : Law α) (s : Finset ι) (p : ι → α → Prop) {x : ℝ}
    (h : ∀ i ∈ s, μ.Pr (p i) ≤ x) : (μ.E fun a => ((s.filter fun i => p i a).card : ℝ)) ≤ s.card * x := by
  have : ∀ a, ((s.filter fun i => p i a).card : ℝ) = ∑ i ∈ s, if p i a then 1 else 0 := fun a => by
    simp
  simp only [this]; rw [E_sum]
  exact (sum_le_card_nsmul _ _ _ h).trans (by simp)

theorem Pr_ex {ι : Type} [Finite ι] (μ : Law α) (p : ι → α → Prop) {x : ℝ}
    (h : ∀ i, μ.Pr (p i) ≤ x) : (μ.Pr fun a => ∃ i, p i a) ≤ Nat.card ι * x := by
  have := Fintype.ofFinite ι
  have := Pr_markov μ (p := fun a => ∃ i, p i a) one_pos
    (f := fun a => (((univ : Finset ι).filter fun i => p i a).card : ℝ)) (fun a => by positivity)
    (fun a ⟨i, hi⟩ => by
      exact_mod_cast card_pos.mpr ⟨i, by simp [hi]⟩)
  refine this.trans ?_
  simpa using E_count μ univ p fun i _ => h i

section
variable [Finite α] [Nonempty α] [Finite β] [Nonempty β]
theorem Pr_prod (p : α × β → Prop) :
    (unif (α × β)).Pr p = (unif α).E fun a => (unif β).Pr fun b => p (a, b) := E_unif_prod _
theorem Pr_prod' (p : α × β → Prop) :
    (unif (α × β)).Pr p = (unif β).E fun b => (unif α).Pr fun a => p (a, b) := by
  rw [Pr_prod]; exact E_comm _ _ _
theorem Pr_fst (p : α → Prop) : ((unif (α × β)).Pr fun x => p x.1) = (unif α).Pr p := by
  rw [Pr_prod']; simp
theorem Pr_snd (p : β → Prop) : ((unif (α × β)).Pr fun x => p x.2) = (unif β).Pr p := by
  rw [Pr_prod]; simp
theorem Pr_equiv (e : α ≃ β) (p : β → Prop) : ((unif α).Pr fun a => p (e a)) = (unif β).Pr p :=
  E_unif_equiv e fun b => if p b then 1 else 0
theorem Pr_cons {n : ℕ} (p : (Fin (n + 1) → α) → Prop) : (unif (Fin (n + 1) → α)).Pr p
    = (unif (Fin n → α)).E fun z => (unif α).Pr fun y => p (Fin.cons y z) := by
  rw [← Pr_equiv (Fin.consEquiv fun _ => α), Pr_prod']; rfl
theorem Pr_card (p : α → Prop) : (unif α).Pr p = Nat.card {a // p a} / Nat.card α := by
  have := Fintype.ofFinite α
  simp [Pr, E_unif, Fintype.card_subtype]
theorem Pr_eq (a : α) : ((unif α).Pr fun x => x = a) = (Nat.card α : ℝ)⁻¹ := by
  rw [Pr_card]; simp
theorem Pr_coord {ι : Type} [Finite ι] (i : ι) (p : α → Prop) :
    ((unif (ι → α)).Pr fun x => p (x i)) = (unif α).Pr p := by
  have := Fintype.ofFinite ι
  rw [← pi_unif (A := fun _ : ι => α)]
  exact E_pi_coord (fun _ => unif α) i fun a => if p a then 1 else 0
theorem Pr_all {ι : Type} [Fintype ι] (p : ι → α → Prop) :
    ((unif (ι → α)).Pr fun x => ∀ i, p i (x i)) = ∏ i, (unif α).Pr (p i) := by
  rw [← pi_unif (A := fun _ : ι => α)]
  unfold Pr
  rw [← E_pi_prod (fun _ => unif α) fun i a => if p i a then 1 else 0]
  refine E_congr _ fun x => ?_
  rw [Finset.prod_ite_zero]; simp
end

/-- conditional bound: outside bad, the inner quantity is at most x -/
theorem E_le_bad (μ : Law α) {f : α → ℝ} {bad : α → Prop} {x : ℝ} (hx : 0 ≤ x) (h1 : ∀ a, f a ≤ 1)
    (h : ∀ a, ¬ bad a → f a ≤ x) : μ.E f ≤ μ.Pr bad + x := by
  rw [← E_const μ x]; unfold Pr; rw [← E_add]
  refine μ.E_mono fun a => ?_
  split_ifs with hb
  · linarith [h1 a]
  · simpa using h a hb

theorem E_le_bad2 (μ : Law α) {f : α → ℝ} {b1 b2 : α → Prop} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : ∀ a, f a ≤ 1) (h : ∀ a, ¬ b1 a → f a ≤ x) (h' : ∀ a, ¬ b2 a → f a ≤ y) :
    μ.E f ≤ μ.Pr b1 + x * μ.Pr b2 + y := by
  rw [← E_const μ y]; unfold Pr; rw [← E_mul, ← E_add, ← E_add]
  refine μ.E_mono fun a => ?_
  split_ifs with c1 c2 c2
  · linarith [h1 a]
  · linarith [h1 a]
  · linarith [h a c1]
  · linarith [h' a c2]

theorem unif_map_surj {A B : Type} [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B]
    (f : A →+ B) (hf : Function.Surjective f) (p : B → Prop) :
    ((unif A).Pr fun a => p (f a)) = (unif B).Pr p := by
  have : (unif A).map f = unif B := eq_unif_of_inv _ fun c g => by
    obtain ⟨a, rfl⟩ := hf c
    simp only [E_map, ← map_add]
    exact E_unif_add' a fun x => g (f x)
  rw [← this]; simp [Pr]

section Modulus
variable {k V : Type} [Field k] [Finite k] [AddCommGroup V] [Module k V] [Finite V]

theorem card_sub (U : Submodule k V) : (Nat.card U : ℝ) = (Nat.card k : ℝ) ^ Module.finrank k U := by
  exact_mod_cast Module.natCard_eq_pow_finrank (K := k) (V := U)

theorem one_lt_card : (1 : ℝ) < Nat.card k := by exact_mod_cast Finite.one_lt_card

theorem mean_sub (μ : Law α) (G : Submodule k V) (Ker : α → Submodule k V) (hK : ∀ a, Ker a ≤ G)
    {x : ℝ} (h : ∀ v ∈ G, v ≠ 0 → (μ.Pr fun a => v ∈ Ker a) ≤ x) :
    (μ.E fun a => (Nat.card (Ker a) : ℝ) - 1) ≤ ((Nat.card G : ℝ) - 1) * x := by
  have := Fintype.ofFinite V
  have c : ∀ U : Submodule k V, (((univ.filter fun v => v ∈ U).erase 0).card : ℝ) = Nat.card U - 1 := by
    intro U
    have := card_erase_add_one (s := univ.filter fun v => v ∈ U) (a := 0) (by simp)
    have e : Nat.card U = (univ.filter fun v => v ∈ U).card := by
      simp [Fintype.card_subtype]
    rw [e, ← this]; simp
  have := E_count μ ((univ.filter fun v => v ∈ G).erase 0) (fun v a => v ∈ Ker a) (x := x)
    fun v hv => by simp at hv; exact h v hv.2 hv.1
  rw [c] at this
  refine le_trans (le_of_eq (E_congr _ fun a => ?_)) this
  rw [← c]; congr 2; ext v; simp; tauto

theorem Pr_dim (μ : Law α) (G : Submodule k V) (Ker : α → Submodule k V) (hK : ∀ a, Ker a ≤ G)
    {x : ℝ} (h : ∀ v ∈ G, v ≠ 0 → (μ.Pr fun a => v ∈ Ker a) ≤ x) {j : ℕ} (hj : 0 < j) :
    (μ.Pr fun a => j ≤ Module.finrank k (Ker a))
      ≤ ((Nat.card k : ℝ) ^ Module.finrank k G - 1) * x / ((Nat.card k : ℝ) ^ j - 1) := by
  have l := one_lt_card (k := k)
  have hc : 0 < (Nat.card k : ℝ) ^ j - 1 := sub_pos.mpr (one_lt_pow₀ l hj.ne')
  refine (Pr_markov μ hc (f := fun a => (Nat.card (Ker a) : ℝ) - 1) (fun a => ?_) fun a ha => ?_).trans ?_
  · rw [card_sub]; exact sub_nonneg.mpr (one_le_pow₀ l.le)
  · rw [card_sub]; exact sub_le_sub_right (pow_le_pow_right₀ l.le ha) 1
  · rw [← card_sub]; exact div_le_div_of_nonneg_right (mean_sub μ G Ker hK h) hc.le
end Modulus
end MaskedHiding
