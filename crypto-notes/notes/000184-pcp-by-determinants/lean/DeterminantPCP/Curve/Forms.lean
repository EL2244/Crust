import Mathlib

/-!
# Forms and their weights

A *form* is a polynomial in `t` and in some variables `y i`. We give `t` the weight `w` and each variable the weight 1.
The weight will play the part that the order of the pole plays in a Riemann–Roch space: it adds under products, and bounds
the number of zeros.
-/

noncomputable section

namespace DeterminantPCP.Curve

open PowerSeries Finset

/-- The variable of the power series. -/
scoped notation "t" => PowerSeries.X

variable {k ι κ : Type} [Field k] {w m m' : ℕ}

/-- The series `c` is a polynomial in `t` of weight at most `m`, when `t` has weight `w`. -/
def HasWeight (w m : ℕ) (c : k⟦X⟧) : Prop := ∃ p : Polynomial k, w * p.natDegree ≤ m ∧ c = p

namespace HasWeight

variable {c d : k⟦X⟧}

theorem mono (h : HasWeight w m c) (le : m ≤ m') : HasWeight w m' c := h.imp fun _ h => ⟨h.1.trans le, h.2⟩

theorem const (a : k) : HasWeight w m (C a) := ⟨Polynomial.C a, by simp, by simp⟩

theorem natCast (n : ℕ) : HasWeight w m (n : k⟦X⟧) := by simpa using const (w := w) (m := m) (n : k)

theorem zero : HasWeight w m (0 : k⟦X⟧) := by simpa using natCast (k := k) (w := w) (m := m) 0

theorem one : HasWeight w m (1 : k⟦X⟧) := by simpa using natCast (k := k) (w := w) (m := m) 1

theorem var : HasWeight w w (t : k⟦X⟧) := ⟨Polynomial.X, by simp, by simp⟩

theorem add (hc : HasWeight w m c) (hd : HasWeight w m d) : HasWeight w m (c + d) := by
  obtain ⟨⟨p, hp, rfl⟩, q, hq, rfl⟩ := hc, hd
  refine ⟨p + q, ?_, by simp⟩
  obtain h | h := le_max_iff.1 (p.natDegree_add_le q)
  exacts [(Nat.mul_le_mul_left w h).trans hp, (Nat.mul_le_mul_left w h).trans hq]

theorem mul (hc : HasWeight w m c) (hd : HasWeight w m' d) : HasWeight w (m + m') (c * d) := by
  obtain ⟨⟨p, hp, rfl⟩, q, hq, rfl⟩ := hc, hd
  exact ⟨p * q, (Nat.mul_le_mul_left w Polynomial.natDegree_mul_le).trans (by rw [mul_add]; omega), by simp⟩

theorem neg (hc : HasWeight w m c) : HasWeight w m (-c) := by simpa using hc.mul (const (m := 0) (-1))

theorem sum (s : Finset ι) {c : ι → k⟦X⟧} (h : ∀ i ∈ s, HasWeight w m (c i)) : HasWeight w m (∑ i ∈ s, c i) :=
  sum_induction c _ (fun _ _ => add) zero h

theorem prod (s : Finset ι) {c : ι → k⟦X⟧} {m : ι → ℕ} (h : ∀ i, HasWeight w (m i) (c i)) :
    HasWeight w (∑ i ∈ s, m i) (∏ i ∈ s, c i) := by
  induction s using Finset.cons_induction with
  | empty => exact one
  | cons i s _ ih => simpa only [sum_cons, prod_cons] using (h i).mul ih

/-- The weight bounds the order of vanishing. -/
theorem order_le (h : HasWeight w m c) (nonzero : c ≠ 0) {z : ℕ} (vanishes : t ^ z ∣ c) : w * z ≤ m := by
  obtain ⟨p, hp, rfl⟩ := h
  refine (Nat.mul_le_mul_left w (not_lt.1 fun lt => nonzero ?_)).trans hp
  simpa using X_pow_dvd_iff.1 vanishes _ lt

end HasWeight

/-- `f` is a form of weight at most `m`. -/
inductive IsForm (w : ℕ) : ℕ → ((ι → k⟦X⟧) → k⟦X⟧) → Prop
  | const {m c} : HasWeight w m c → IsForm w m fun _ => c
  | add {m f g} : IsForm w m f → IsForm w m g → IsForm w m fun y => f y + g y
  | var_mul {m f} (i : ι) : IsForm w m f → IsForm w (m + 1) fun y => y i * f y

namespace IsForm

variable {f g : (ι → k⟦X⟧) → k⟦X⟧}

theorem mono (hf : IsForm w m f) (le : m ≤ m') : IsForm w m' f := by
  induction hf generalizing m' with
  | const h => exact const (h.mono le)
  | add _ _ h h' => exact (h le).add (h' le)
  | var_mul i _ h =>
    obtain _ | m' := m'
    exacts [by omega, (h (by omega)).var_mul i]

theorem var (i : ι) : IsForm w 1 fun y : ι → k⟦X⟧ => y i := by
  simpa using (const (HasWeight.one (k := k) (w := w) (m := 0))).var_mul i

theorem mul (hf : IsForm w m f) (hg : IsForm w m' g) : IsForm w (m + m') fun y => f y * g y := by
  induction hg with
  | const hc =>
    induction hf with
    | const h => exact const (h.mul hc)
    | add _ _ h h' => simpa only [add_mul] using h.add h'
    | var_mul i _ h => simpa only [mul_assoc, Nat.add_right_comm _ 1] using h.var_mul i
  | add _ _ h h' => simpa only [mul_add] using h.add h'
  | var_mul i _ h => simpa only [mul_left_comm, add_assoc] using h.var_mul i

theorem smul (hf : IsForm w m f) (a : k) : IsForm w m fun y => a • f y := by
  simpa only [smul_eq_C_mul, zero_add] using (const (HasWeight.const (m := 0) a)).mul hf

theorem sum (s : Finset κ) {f : κ → (ι → k⟦X⟧) → k⟦X⟧} (h : ∀ a, IsForm w m (f a)) :
    IsForm w m fun y => ∑ a ∈ s, f a y := by
  induction s using Finset.cons_induction with
  | empty => exact const .zero
  | cons a s _ ih => simpa only [sum_cons] using (h a).add ih

theorem prod (s : Finset κ) {f : κ → (ι → k⟦X⟧) → k⟦X⟧} (h : ∀ a, IsForm w m (f a)) :
    IsForm w (m * #s) fun y => ∏ a ∈ s, f a y := by
  induction s using Finset.cons_induction with
  | empty => exact const .one
  | cons a s _ ih => simpa only [prod_cons, card_cons, Nat.mul_succ, add_comm m] using (h a).mul ih

theorem pow (hf : IsForm w m f) (n : ℕ) : IsForm w (m * n) fun y => f y ^ n := by
  simpa using prod (range n) fun _ => hf

theorem rename (hf : IsForm w m f) (σ : ι → κ) : IsForm w m fun y => f (y ∘ σ) := by
  induction hf with
  | const h => exact const h
  | add _ _ h h' => exact h.add h'
  | var_mul i _ h => exact h.var_mul (σ i)

end IsForm

variable (k ι) in
/-- The forms of all weights. -/
def forms (w : ℕ) : Subalgebra k ((ι → k⟦X⟧) → k⟦X⟧) where
  carrier := {f | ∃ m, IsForm w m f}
  mul_mem' := fun ⟨_, hf⟩ ⟨_, hg⟩ => ⟨_, hf.mul hg⟩
  add_mem' := fun ⟨m, hf⟩ ⟨m', hg⟩ => ⟨max m m', (hf.mono (le_max_left ..)).add (hg.mono (le_max_right ..))⟩
  zero_mem' := ⟨0, .const .zero⟩
  one_mem' := ⟨0, .const .one⟩
  algebraMap_mem' a := ⟨0, .const (c := algebraMap k k⟦X⟧ a) (by rw [← C_eq_algebraMap]; exact .const a)⟩

theorem var_mem_forms (i : ι) : (fun y => y i) ∈ forms k ι w := ⟨1, .var i⟩

theorem rename_mem_forms {f : (ι → k⟦X⟧) → k⟦X⟧} (hf : f ∈ forms k ι w) (σ : ι → κ) : (fun y => f (y ∘ σ)) ∈ forms k κ w :=
  let ⟨m, hf⟩ := hf
  ⟨m, hf.rename σ⟩

end DeterminantPCP.Curve
