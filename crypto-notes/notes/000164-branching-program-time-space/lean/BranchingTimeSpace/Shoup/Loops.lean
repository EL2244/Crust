import BranchingTimeSpace.Shoup.Arithmetic

/-!
# Two loops, and division with remainder

A loop takes polynomial time only if its state stays short. The two loops here see to that themselves, by watching the
degree, so their running time needs no knowledge of what the steps do.
-/

noncomputable section

namespace BranchingTimeSpace.Shoup

open Complexity Polynomial

variable {α : Type} {e : α → Complexity.Tree}

/-! ## A loop with a ceiling on the degree -/

/-- Applies `step 0`, `step 1`, … to `f`, but skips any step that would take the degree above `b`. -/
def repeatBelow (b : ℕ) (step : ℕ → Poly → Poly) (f : Poly) : ℕ → Poly
  | 0 => f
  | i + 1 => if (step i (repeatBelow b step f i)).natDegree ≤ b then step i (repeatBelow b step f i) else repeatBelow b step f i

@[ptime] theorem ptime_repeatBelow {b n : α → ℕ} {step : α → ℕ → Poly → Poly} {f : α → Poly} (hb : PTime e b)
    (hstep : PTime (Complexity.ext (Complexity.ext e fun _ => ℕ) fun _ => Poly) fun p => step p.1.1 p.1.2 p.2)
    (hf : PTime e f) (hn : PTime e n) : PTime e fun a => repeatBelow (b a) (step a) (f a) (n a) := by
  have small (a i) : (repeatBelow (b a) (step a) (f a) i).natDegree ≤ b a + (f a).natDegree := by
    induction i with
    | zero => exact Nat.le_add_left ..
    | succ i ih => rw [repeatBelow]; split_ifs <;> omega
  exact PTime.recursion (σ := fun a => repeatBelow (b a) (step a) (f a))
    (fun a i g => if (step a i g).natDegree ≤ b a then step a i g else g) (fun _ _ => rfl)
    (smallIf_natDegree_le (hb.addNat (ptime_natDegree hf))) (fun a i _ => small a i) hn hf (by polytime)

/-! ## A loop that lowers the degree -/

/-- Applies `step` to `f` for as long as that lowers the degree. -/
def descend (step : Poly → Poly) (f : Poly) : Poly :=
  (fun g => if (step g).degree < g.degree then step g else g)^[f.natDegree + 1] f

/-- The loop preserves whatever its step preserves. -/
theorem descend_induction (P : Poly → Prop) {step : Poly → Poly} {f : Poly} (start : P f) (next : ∀ g, P g → P (step g)) :
    P (descend step f) :=
  Function.Iterate.rec P start (fun g hg => by split_ifs; exacts [next g hg, hg]) _

/-- At the end of the loop, the step no longer lowers the degree. -/
theorem descend_stuck (step : Poly → Poly) (f : Poly) : ¬(step (descend step f)).degree < (descend step f).degree := by
  suffices ∀ (n : ℕ) (f : Poly), f.degree < n →
      ∀ r, r = (fun g => if (step g).degree < g.degree then step g else g)^[n] f → ¬(step r).degree < r.degree from
    this _ f (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)) _ rfl
  intro n
  induction n with
  | zero =>
    intro f hf r hr
    have zero : f = 0 := by_contra fun ne => (zero_le_degree_iff.2 ne).not_gt hf
    simp [hr, zero]
  | succ n ih =>
    intro f hf r hr
    by_cases lower : (step f).degree < f.degree
    · have le : f.natDegree ≤ n := Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt (ne_zero_of_degree_gt lower)).2 hf)
      exact ih (step f) (lower.trans_le (degree_le_of_natDegree_le le)) r (by rw [hr, Function.iterate_succ_apply, ite_eq_left lower])
    · rwa [hr, Function.iterate_fixed (by exact ite_eq_right lower)]

@[ptime] theorem ptime_descend {step : α → Poly → Poly} {f : α → Poly}
    (hstep : PTime (Complexity.ext e fun _ => Poly) fun p => step p.1 p.2) (hf : PTime e f) :
    PTime e fun a => descend (step a) (f a) :=
  PTime.iterate_of_invariant (f := fun a g => if (step a g).degree < g.degree then step a g else g)
    (smallIf_natDegree_le (ptime_natDegree hf))
    (fun a i _ => Function.Iterate.rec (fun g : Poly => g.natDegree ≤ (f a).natDegree) le_rfl
      (fun g hg => by split_ifs with h; exacts [(natDegree_le_natDegree h.le).trans hg, hg]) i)
    (.ite (pdec_degree_lt hstep .var) hstep .var) (ptime_natDegree hf).succ hf

/-! ## Division -/

/-- Long division: cancel the leading term for as long as that is possible. -/
theorem modByMonic_eq_descend (f g : Poly) : f %ₘ g = descend (fun r => r - g * X ^ (r.natDegree - g.natDegree)) f := by
  obtain ⟨q, hq⟩ := descend_induction (fun r => ∃ q, r + g * q = f) (f := f)
    (step := fun r => r - g * X ^ (r.natDegree - g.natDegree)) ⟨0, by simp⟩
    fun r ⟨q, hq⟩ => ⟨q + X ^ (r.natDegree - g.natDegree), by linear_combination hq⟩
  have stuck := descend_stuck (fun r => r - g * X ^ (r.natDegree - g.natDegree)) f
  generalize descend _ f = r at hq stuck ⊢
  obtain rfl | hg := eq_or_ne g 0
  · simp [← hq]
  refine (div_modByMonic_unique q r (monic_of_ne_zero hg) ⟨hq, not_le.1 fun le => stuck ?_⟩).2
  have hr : r ≠ 0 := ne_zero_of_degree_ge_degree le hg
  have shifted : g * X ^ (r.natDegree - g.natDegree) ≠ 0 := mul_ne_zero hg (pow_ne_zero _ X_ne_zero)
  refine degree_sub_lt_left ?_ hr (Eq.trans (monic_of_ne_zero hr) (Eq.symm (monic_of_ne_zero shifted)))
  rw [degree_eq_natDegree hr, degree_eq_natDegree shifted, natDegree_mul hg (pow_ne_zero _ X_ne_zero), natDegree_X_pow,
    Nat.add_sub_cancel' (natDegree_le_natDegree le)]

variable {f g : α → Poly} {n : α → ℕ}

@[ptime] theorem ptime_mod (hf : PTime e f) (hg : PTime e g) : PTime e fun a => f a %ₘ g a := by
  simp only [modByMonic_eq_descend]
  polytime

theorem mod_eq_zero_iff {f g : Poly} : g %ₘ f = 0 ↔ f ∣ g := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  · exact modByMonic_eq_zero_iff_dvd (monic_of_ne_zero hf)

@[ptime] theorem pdec_dvd (hf : PTime e f) (hg : PTime e g) : PDec e fun a => f a ∣ g a :=
  (PDec.eq (ptime_mod hg hf) (.const 0)).congr fun _ => mod_eq_zero_iff.symm

/-- Squares `h` modulo `f`, `d` times over. -/
def squareRepeatedly (f : Poly) (d : ℕ) (h : Poly) : Poly := repeatBelow f.natDegree (fun _ r => r * r %ₘ f) h d

theorem mk_squareRepeatedly {f : Poly} (hf : f ≠ 0) (d : ℕ) (h : Poly) :
    AdjoinRoot.mk f (squareRepeatedly f d h) = AdjoinRoot.mk f h ^ 2 ^ d := by
  unfold squareRepeatedly
  induction d with
  | zero => simp [repeatBelow]
  | succ d ih =>
    rw [repeatBelow, ite_eq_left (natDegree_modByMonic_le _ (monic_of_ne_zero hf)), AdjoinRoot.mk_eq_mk.2 (dvd_modByMonic_sub ..),
      map_mul, ih]
    ring

end BranchingTimeSpace.Shoup
