import NoAdvice.Method.Findable

/-! # Negligible quantities

A quantity is negligible if no algorithm finds a parameter at which it is noticeable. Negligible quantities can be
added, multiplied by polynomials and averaged over coins that an algorithm can draw. The last rule is the point: a
noticeable average has a noticeable share of noticeable terms, so drawing the coins finds one. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Unif Filter

variable {α α' : Type} [HasInput α] [HasInput α'] {e : α → Unif.Tree} {e' : α' → Unif.Tree} {f g : α → ℝ} {N : α → ℕ}

/-- No algorithm finds a parameter a, and a number k in unary, with f a > 1/k. -/
def Negligible (e : α → Unif.Tree) (f : α → ℝ) : Prop := ∀ᶠ p in findable (ext e fun _ => ℕ), (p.2 : ℝ) * f p.1 ≤ 1

theorem pbound_withInput (h : PBound e N) : PBound (withInput e) N := h.pull id ptree_withInput

theorem ptree_withInput_ext {ι : α → Type} [∀ a, Coded (ι a)] :
    PTree (withInput (ext e ι)) fun p => withInput e p.1 := PTree.self.fst.node PTree.self.snd.fst

theorem ptime_withInput_var {ι : α → Type} [∀ a, Coded (ι a)] : PTime (withInput (ext e ι)) fun p => p.2 :=
  PTree.self.snd.snd

namespace Negligible

theorem of_eventually (h : ∀ᶠ a in findable e, f a ≤ 0) : Negligible e f :=
  (eventually_pull h Sigma.fst ptree_ext).mono fun _ le =>
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) le).trans zero_le_one

theorem of_nonpos (h : ∀ a, f a ≤ 0) : Negligible e f := .of_eventually (.of_forall h)

theorem mono_eventually (h : Negligible e g) (le : ∀ᶠ a in findable e, f a ≤ g a) : Negligible e f :=
  (Eventually.and h (eventually_pull le Sigma.fst ptree_ext)).mono fun _ ⟨small, le⟩ =>
    (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)).trans small

theorem mono (h : Negligible e g) (le : ∀ a, f a ≤ g a) : Negligible e f := h.mono_eventually (.of_forall le)

theorem computed (h : Negligible e f) (φ : α' → α) (hφ : PTree (withInput e') fun a => e (φ a))
    (same : ∀ a, input (φ a) = input a := by intro; rfl) : Negligible e' fun a => f (φ a) :=
  eventually_computed h (fun p : Σ _ : α', ℕ => ⟨φ p.1, p.2⟩)
    ((hφ.pull _ ptree_withInput_ext).node ptime_withInput_var) fun p => same p.1

theorem pull (h : Negligible e f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a) := by ptree)
    (same : ∀ a, input (φ a) = input a := by intro; rfl) : Negligible e' fun a => f (φ a) :=
  h.computed φ (hφ.pull id ptree_withInput) same

theorem weaken {ι : α → Type} [∀ a, Coded (ι a)] (h : Negligible e f) : Negligible (ext e ι) fun p => f p.1 :=
  h.pull Sigma.fst ptree_ext

theorem restrict {c : α → Prop} (h : Negligible e f) : Negligible (sub e c) fun p => f p.1 :=
  h.pull Subtype.val ptree_sub

/-- The last two variables may be drawn in either order. -/
theorem swap {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] {f : (Σ p : Σ a, ι a, κ p.1) → ℝ}
    (h : Negligible (ext (ext e ι) fun p => κ p.1) f) :
    Negligible (ext (ext e κ) fun p => ι p.1) fun q => f ⟨⟨q.1.1, q.2⟩, q.1.2⟩ :=
  h.pull (fun q : Σ p : Σ a, κ a, ι p.1 => ⟨⟨q.1.1, q.2⟩, q.1.2⟩) (ptree_ext_swap (β := κ) (γ := ι))

theorem eventually_le (h : Negligible e f) (hN : PBound (withInput e) N) : ∀ᶠ a in findable e, N a * f a ≤ 1 := by
  obtain ⟨B, hB, le⟩ := hN.exists_ptime
  refine (eventually_computed h (fun a => ⟨a, B a⟩) (ptree_withInput.node hB)).mono fun a small => ?_
  rcases le_total (f a) 0 with neg | pos
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) neg).trans zero_le_one
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le a)) pos).trans small

theorem eventually_le_const (h : Negligible e f) {c : ℝ} (pos : 0 < c) : ∀ᶠ a in findable e, f a ≤ c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / c)
  refine (h.eventually_le (.const n)).mono fun a small => ?_
  rw [div_lt_iff₀ pos] at hn
  exact (lt_of_mul_lt_mul_left (small.trans_lt hn) (Nat.cast_nonneg _)).le

theorem mul_input (h : Negligible e f) (hN : PBound (withInput e) N) : Negligible e fun a => N a * f a :=
  (h.weaken.eventually_le (ptime_withInput_var.pbound.mul (hN.pull _ ptree_withInput_ext))).mono fun _ le => by
    rwa [Nat.cast_mul, mul_assoc] at le

theorem mul (h : Negligible e f) (hN : PBound e N) : Negligible e fun a => N a * f a :=
  h.mul_input (pbound_withInput hN)

theorem add (hf : Negligible e f) (hg : Negligible e g) : Negligible e fun a => f a + g a :=
  (Eventually.and (hf.mul (.const 2)) (hg.mul (.const 2))).mono fun p ⟨h₁, h₂⟩ => by
    norm_num at h₁ h₂ ⊢
    linarith

variable {Ξ : α → Type} [∀ a, Coded (Ξ a)] [∀ a, Finite (Ξ a)]

/-- One of polynomially many values may be chosen in any way at all. -/
theorem choose {f : (Σ a, Ξ a) → ℝ} (h : Negligible (ext e Ξ) f) (hΞ : Listed e Ξ) (i : ∀ a, Ξ a) :
    Negligible e fun a => f ⟨a, i a⟩ :=
  (eventually_listed (ι := fun p : Σ _ : α, ℕ => Ξ p.1)
    (eventually_pull h (fun q => ⟨⟨q.1.1, q.2⟩, q.1.2⟩) ptree_ext_swap)
    (hΞ.pull _ (ptree_ext.pull id ptree_withInput))).mono fun p all => all (i p.1)

/-- A bound by one of polynomially many negligible quantities is enough. -/
theorem of_exists {g : (Σ a, Ξ a) → ℝ} (h : Negligible (ext e Ξ) g) (hΞ : Listed e Ξ)
    (le : ∀ a, 0 < f a → ∃ i, f a ≤ g ⟨a, i⟩) : Negligible e f :=
  (eventually_listed (ι := fun p : Σ _ : α, ℕ => Ξ p.1)
    (eventually_pull h (fun q => ⟨⟨q.1.1, q.2⟩, q.1.2⟩) ptree_ext_swap)
    (hΞ.pull _ (ptree_ext.pull id ptree_withInput))).mono fun p all => by
      rcases le_or_gt (f p.1) 0 with neg | pos
      · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) neg).trans zero_le_one
      · obtain ⟨i, le⟩ := le p.1 pos
        exact (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)).trans (all i)

variable [∀ a, Nonempty (Ξ a)]

/-- What no algorithm finds is rare among the values of coins that an algorithm can draw. -/
theorem pr {P : (Σ a, Ξ a) → Prop} (h : ∀ᶠ p in findable (ext e Ξ), P p) (hΞ : Coins e Ξ) :
    Negligible e fun a => (unif (Ξ a)).pr fun ξ => ¬P ⟨a, ξ⟩ := by
  have code : PTime (withInput (ext e fun _ => ℕ)) fun p => e p.1 := ptree_ext.pull id ptree_withInput
  refine (rarely_drawn h (hΞ.pull _ code) (fun p ξ => ext e Ξ ⟨p.1, ξ⟩) (PTree.node code.weaken PTime.var)
    ptime_withInput_var.pbound).mono fun p small => le_trans ?_ small
  exact mul_le_mul_of_nonneg_left (Law.pr_mono _ fun ξ bad => ⟨⟨p.1, ξ⟩, rfl, rfl, bad⟩) (Nat.cast_nonneg _)

/-- **Averaging.** -/
theorem ex {f : (Σ a, Ξ a) → ℝ} (h : Negligible (ext e Ξ) f) (hΞ : Coins e Ξ) (bounded : ∀ p, f p ≤ 1) :
    Negligible e fun a => (unif (Ξ a)).ex fun ξ => f ⟨a, ξ⟩ := by
  classical
  have rare := Negligible.pr (Ξ := fun p : Σ _ : α, ℕ => Ξ p.1)
    (eventually_pull (h.mul (.const 2)) (fun q => ⟨⟨q.1.1, q.2⟩, q.1.2⟩) ptree_ext_swap) hΞ.weaken
  refine (rare.eventually_le (ptime_withInput_var.pbound.mul (.const 2))).mono fun ⟨a, k⟩ small => ?_
  have le : (unif (Ξ a)).ex (fun ξ => k * f ⟨a, ξ⟩) ≤
      (unif (Ξ a)).ex fun ξ => 1 / 2 + k * if ¬(k : ℝ) * ((2 : ℕ) * f ⟨a, ξ⟩) ≤ 1 then 1 else 0 :=
    Law.ex_mono _ fun ξ => by
      have := mul_le_mul_of_nonneg_left (bounded ⟨a, ξ⟩) (Nat.cast_nonneg k)
      split_ifs with good <;> norm_num at good <;> linarith
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_const_mul, ← Law.pr_eq] at le
  dsimp only at small ⊢
  generalize Law.pr _ _ = x at le small
  norm_num at small
  linarith

end Negligible
end NoAdvice
