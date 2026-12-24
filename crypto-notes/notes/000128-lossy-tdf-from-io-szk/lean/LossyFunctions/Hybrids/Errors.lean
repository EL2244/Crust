import LossyFunctions.Hybrids.Scales
import Shared.Probability.Basic

/-!
# Errors that stay small over exponentially many steps

`a ~[s] b` says that `a` and `b` differ by less than `2 ^ (-p(s))`, for every polynomial `p`. This is what
subexponential security gives for a secret whose length is much larger than `s`. The relation survives a chain of
`2 ^ poly(s)` hybrids.
-/

noncomputable section
namespace LossyFunctions
open Filter Regime

variable [Regime] {s t : Scale} {a b c a' b' ε : Index → ℝ} {f m : Index → ℕ} {X : Index → Type}

/-- The difference is below `2 ^ (-p(s))` for every polynomial `p`. -/
def Near (s : Scale) (a b : Index → ℝ) : Prop := ∀ f, Exp s f → ∀* i, f i * |a i - b i| ≤ 1

@[inherit_doc] scoped notation:50 a:51 " ~[" s "] " b:51 => Near s a b

namespace Near

theorem of_eventuallyEq (h : ∀* i, a i = b i) : a ~[s] b := fun _ _ => h.mono fun i h => by simp [h]
theorem of_eq (h : ∀ i, a i = b i) : a ~[s] b := of_eventuallyEq (.of_forall h)
@[refl] theorem refl (a : Index → ℝ) : a ~[s] a := of_eq fun _ => rfl
theorem mono (h : a ~[t] b) (le : s ≤ t) : a ~[s] b := fun f hf => h f (hf.mono le)

/-- An error may be multiplied by an exponential. -/
theorem of_le_mul (h : a ~[s] b) (hm : Exp s m) (le : ∀* i, |a' i - b' i| ≤ m i * |a i - b i|) : a' ~[s] b' := by
  intro f hf
  filter_upwards [h _ (hf.mul hm), le] with i h le
  rw [Nat.cast_mul, mul_assoc] at h
  exact (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)).trans h

theorem of_abs_le (h : a ~[s] b) (le : ∀* i, |a' i - b' i| ≤ |a i - b i|) : a' ~[s] b' :=
  h.of_le_mul (.const 1) (by simpa using le)

theorem of_le (h : ε ~[s] fun _ => 0) (le : ∀* i, |a i - b i| ≤ ε i) : a ~[s] b :=
  h.of_abs_le (le.mono fun i le => by rw [sub_zero]; exact le.trans (le_abs_self _))

theorem of_sub_eq (h : a ~[s] b) (e : ∀* i, a' i - b' i = a i - b i) : a' ~[s] b' :=
  h.of_abs_le (e.mono fun i e => by rw [e])

theorem congr (h : a ~[s] b) (ha : ∀ i, a' i = a i) (hb : ∀ i, b' i = b i) : a' ~[s] b' :=
  h.of_sub_eq (.of_forall fun i => by rw [ha, hb])

theorem symm (h : a ~[s] b) : b ~[s] a := h.of_abs_le (.of_forall fun _ => (abs_sub_comm _ _).le)
theorem abs_sub (h : a ~[s] b) : (fun i => |a i - b i|) ~[s] fun _ => 0 := h.of_abs_le (by simp)

theorem add (h : a ~[s] b) (h' : a' ~[s] b') : (fun i => a i + a' i) ~[s] fun i => b i + b' i := by
  intro f hf
  filter_upwards [h _ (hf.add hf), h' _ (hf.add hf)] with i h h'
  have : |a i + a' i - (b i + b' i)| ≤ |a i - b i| + |a' i - b' i| := dist_add_add_le (a i) (a' i) (b i) (b' i)
  have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (f i))
  push_cast at h h'
  linarith

theorem trans (h : a ~[s] b) (h' : b ~[s] c) : a ~[s] c := (h.add h').of_sub_eq (.of_forall fun _ => by ring)

instance : Trans (Near s) (Near s) (Near s) := ⟨trans⟩

theorem sub (h : a ~[s] b) (h' : a' ~[s] b') : (fun i => a i - a' i) ~[s] fun i => b i - b' i :=
  (h.add h'.symm).of_sub_eq (.of_forall fun _ => by ring)

theorem mul (h : a ~[s] b) (hm : Exp s m) (le : ∀* i, |c i| ≤ m i) : (fun i => c i * a i) ~[s] fun i => c i * b i :=
  h.of_le_mul hm (le.mono fun i le => by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right le (abs_nonneg _))

theorem nat_mul (h : a ~[s] b) (hm : Exp s m) : (fun i => m i * a i) ~[s] fun i => m i * b i := h.mul hm (by simp)

theorem le_inv (h : a ~[s] b) (hf : Exp s f) (pos : ∀* i, 0 < f i) : ∀* i, |a i - b i| ≤ 1 / f i := by
  filter_upwards [h f hf, pos] with i h pos
  rwa [le_div_iff₀ (Nat.cast_pos.2 pos), mul_comm]

/-- An error that is exponentially small in a larger scale. -/
theorem of_le_inv_two_pow (st : s ≪ t) (hm : Exp s m) (le : ∀* i, |a i - b i| ≤ m i / 2 ^ t i) : a ~[s] b := by
  intro f hf
  obtain ⟨p, hp, bound⟩ := hf.mul hm
  filter_upwards [le, bound, hp.le st] with i le bound small
  refine (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)).trans ?_
  rw [← mul_div_assoc, div_le_one (by positivity)]
  exact_mod_cast bound.trans (Nat.pow_le_pow_right Nat.two_pos small)

/-- Exponentially many errors can be added up. -/
theorem sum [∀ i, Nonempty (X i)] {S : ∀ i, Finset (X i)} {φ ψ : ∀ i, X i → ℝ} (hS : Exp s fun i => (S i).card)
    (h : ∀ x : ∀ i, X i, (∀* i, x i ∈ S i) → (fun i => φ i (x i)) ~[s] fun i => ψ i (x i)) :
    (fun i => ∑ x ∈ S i, φ i x) ~[s] fun i => ∑ x ∈ S i, ψ i x := by
  intro f hf
  filter_upwards [uniformly (P := fun i x => x ∈ S i) (Q := fun i x => (f i * (S i).card : ℕ) * |φ i x - ψ i x| ≤ 1)
    fun x hx => h x hx _ (hf.mul hS)] with i h
  rcases (S i).eq_empty_or_nonempty with empty | nonempty
  · simp [empty]
  obtain ⟨x, hx, worst⟩ := Finset.exists_max_image (S i) (fun x => |φ i x - ψ i x|) nonempty
  refine le_trans ?_ (h x hx)
  rw [Nat.cast_mul, mul_assoc, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  simpa using Finset.sum_le_sum worst

/-- **The hybrid argument,** with exponentially many steps. -/
theorem chain (H : Index → ℕ → ℝ) (hm : Exp s m)
    (step : ∀ j : Index → ℕ, (∀* i, j i < m i) → (fun i => H i (j i)) ~[s] fun i => H i (j i + 1)) :
    (fun i => H i 0) ~[s] fun i => H i (m i) := by
  refine (sum (S := fun i => Finset.range (m i)) (φ := H) (ψ := fun i j => H i (j + 1)) (by simpa using hm)
    fun j hj => step j (by simpa using hj)).of_sub_eq (.of_forall fun i => ?_)
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub']

/-- To compare two averages, fix the outcome. -/
theorem ex_support (μ : ∀ i, Law (X i)) {φ ψ : ∀ i, X i → ℝ}
    (h : ∀ x : ∀ i, X i, (∀ i, x i ∈ (μ i).support) → (fun i => φ i (x i)) ~[s] fun i => ψ i (x i)) :
    (fun i => (μ i).ex (φ i)) ~[s] fun i => (μ i).ex (ψ i) := by
  choose x mem worst using fun i => (μ i).exists_mem_ex_le fun x => |φ i x - ψ i x|
  exact (h x mem).of_abs_le (.of_forall fun i => ((μ i).abs_ex_sub_le fun _ => le_rfl).trans (worst i))

theorem ex (μ : ∀ i, Law (X i)) {φ ψ : ∀ i, X i → ℝ}
    (h : ∀ x : ∀ i, X i, (fun i => φ i (x i)) ~[s] fun i => ψ i (x i)) :
    (fun i => (μ i).ex (φ i)) ~[s] fun i => (μ i).ex (ψ i) := ex_support μ fun x _ => h x

theorem ex_const (μ : ∀ i, Law (X i)) {φ : ∀ i, X i → ℝ} (h : ∀ x : ∀ i, X i, (fun i => φ i (x i)) ~[s] a) :
    (fun i => (μ i).ex (φ i)) ~[s] a := (ex μ (ψ := fun i _ => a i) h).congr (fun _ => rfl) (by simp)

/-- The outcome may be assumed to avoid a rare event. -/
theorem ex_unless (μ : ∀ i, Law (X i)) {φ ψ : ∀ i, X i → ℝ} (bad : ∀ i, X i → Prop)
    (rare : (fun i => (μ i).pr (bad i)) ~[s] fun _ => 0) (hm : Exp s m) (bound : ∀* i, ∀ x, |φ i x - ψ i x| ≤ m i)
    (h : ∀ x : ∀ i, X i, (∀ i, x i ∈ (μ i).support) → (∀* i, ¬ bad i (x i)) →
      (fun i => φ i (x i)) ~[s] fun i => ψ i (x i)) :
    (fun i => (μ i).ex (φ i)) ~[s] fun i => (μ i).ex (ψ i) := by
  classical
  refine trans (b := fun i => (μ i).ex fun x => if bad i x then ψ i x else φ i x) ?_ (ex_support μ fun x mem => ?_)
  · refine rare.of_le_mul hm (bound.mono fun i bound => ?_)
    rw [sub_zero, abs_of_nonneg (Law.pr_nonneg _ _), Law.pr_eq, ← Law.ex_const_mul]
    refine (μ i).abs_ex_sub_le fun x => ?_
    split_ifs <;> simp [bound]
  · rcases large.em fun i => bad i (x i) with yes | no
    · exact of_eventuallyEq (yes.mono fun i h => ite_eq_left h)
    · exact (of_eventuallyEq (no.mono fun i h => ite_eq_right h)).trans (h x mem no)

end Near

/-- The difference is negligible: it is below every inverse polynomial in the attacker's size. -/
def Alike (a b : Index → ℝ) : Prop := Asymptotics.SuperpolynomialDecay large (fun i => (T i : ℝ)) (a - b)

theorem Alike.bound (h : Alike a b) (f : Index → ℕ) (hf : Poly ⊤ f) : ∀* i, f i * |a i - b i| ≤ 1 := by
  obtain ⟨e, le⟩ := hf
  filter_upwards [le, (h e).abs.eventually_le_const (show |(0 : ℝ)| < 1 by simp)] with i le h
  rw [abs_mul, abs_pow, Nat.abs_cast] at h
  exact (mul_le_mul_of_nonneg_right (mod_cast le) (abs_nonneg _)).trans h

theorem Alike.of_bound (h : ∀ f, Poly ⊤ f → ∀* i, f i * |a i - b i| ≤ 1) : Alike a b := by
  refine fun e => Metric.nhds_basis_closedBall_inv_nat_succ.tendsto_right_iff.2 fun N _ => ?_
  filter_upwards [h (fun i => (N + 1) * T i ^ e) ((Poly.const _).mul ((Poly.scale (t := ⊤) le_rfl).pow e))] with i h
  rw [mem_closedBall_zero_iff, le_div_iff₀' (by positivity)]
  simpa [mul_assoc] using h

theorem Near.alike (h : a ~[s] b) : Alike a b := .of_bound fun f hf => h f (.of_poly hf)

theorem Alike.of_le_mul (h : Alike a b) (hm : Poly ⊤ m) (le : ∀* i, |a' i - b' i| ≤ m i * |a i - b i|) : Alike a' b' := by
  refine .of_bound fun f hf => ?_
  filter_upwards [h.bound _ (hf.mul hm), le] with i h le
  rw [Nat.cast_mul, mul_assoc] at h
  exact (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)).trans h

theorem Alike.symm (h : Alike a b) : Alike b a := h.trans_abs_le fun i => (abs_sub_comm (b i) (a i)).le

theorem Alike.trans (h : Alike a b) (h' : Alike b c) : Alike a c := (h.add h').congr fun _ => sub_add_sub_cancel _ _ _

/-- The hybrid argument with polynomially many steps. -/
theorem Alike.chain (H : Index → ℕ → ℝ) (hm : Poly ⊤ m)
    (step : ∀ j : Index → ℕ, (∀* i, j i < m i) → Alike (fun i => H i (j i)) fun i => H i (j i + 1)) :
    Alike (fun i => H i 0) fun i => H i (m i) := by
  refine .of_bound fun f hf => ?_
  filter_upwards [uniformly (P := fun i j => j < m i) (Q := fun i j => (f i * m i : ℕ) * |H i j - H i (j + 1)| ≤ 1)
    fun j hj => (step j hj).bound _ (hf.mul hm)] with i h
  rcases Nat.eq_zero_or_pos (m i) with zero | pos
  · simp [zero]
  obtain ⟨j, hj, worst⟩ := Finset.exists_max_image (Finset.range (m i)) (fun j => |H i j - H i (j + 1)|)
    ⟨0, Finset.mem_range.2 pos⟩
  refine le_trans ?_ (h j (Finset.mem_range.1 hj))
  rw [Nat.cast_mul, mul_assoc, ← Finset.sum_range_sub' (H i)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  simpa using Finset.sum_le_sum worst

end LossyFunctions
