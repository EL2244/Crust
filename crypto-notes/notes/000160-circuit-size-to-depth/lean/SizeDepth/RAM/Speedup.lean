import SizeDepth.Statements
import SizeDepth.RAM.Formula
import SizeDepth.Speedup.Time
import Shared.Complexity.PolyTime.Binary.Nat

/-!
# Theorem 10.3 (a)

One family of formulas serves all word lengths and time bounds, which are part of its short data. That is why the exponent
`a` depends only on the processor. The short data have size `O(w + log t)`.
-/

noncomputable section

namespace SizeDepth

open Complexity

namespace RAM

/-- A run on the input `x`, with words of `w` bits and `k` input bits in a cell, for `c t + c` steps. -/
structure Job where
  x : List Bool
  (w k t c : ℕ)
  le : k ≤ w

/-- The word length in unary, and the other numbers in binary. -/
def Job.code (j : Job) : Tree := enc (j.w, Binary.mk j.x.length, Binary.mk j.k, Binary.mk j.t, Binary.mk j.c)

theorem IsUniform.definable_job {R : RAM} (hR : R.IsUniform) : ∃ a : ℕ,
    Definable Job.code (fun j => (R.run j.w j.k j.x (j.c * j.t + j.c)).1.val.val % 2 = 1) SumVariable (fun j => bitAt j.x)
      (fun j => phases j.c j.t * j.code.size ^ a) fun j => phases j.c j.t ^ 3 * j.code.size ^ a := by
  have all := PTree.self (e := Job.code)
  have ht : BTime Job.code fun j => j.t := all.snd.snd.snd.fst
  have hc : BTime Job.code fun j => j.c := all.snd.snd.snd.snd
  exact hR.definable Job.le (fun _ => time_lt_phases_pow ..) all.snd.fst all.fst all.snd.snd.fst (by polytime) (by polytime)

/-- If the input fits into the memory, the short data have size `O(w + log t)`. -/
theorem Job.bigO_size {α : Type} (j : α → Job) {c : ℕ} (same : ∀ i, (j i).c = c)
    (fits : ∀ i, (j i).x.length ≤ (j i).k * (2 ^ (j i).w - 1)) :
    BigO (fun i => (j i).code.size) fun i => (j i).w + Nat.log 2 (j i).t := by
  have binary {n : α → ℕ} (le : ∀ i, n i ≤ 2 ^ ((j i).w + (j i).w)) :
      BigO (fun i => (enc (Binary.mk (n i))).size) fun i => (j i).w + Nat.log 2 (j i).t :=
    (bigO_size_binary.comp n).trans ⟨2, fun i => (Nat.log_mono_right (le i)).trans (by
      simp only [Nat.log_pow Nat.one_lt_two]; omega)⟩
  have few (i) : (j i).k ≤ 2 ^ (j i).w := (j i).le.trans Nat.lt_two_pow_self.le
  have node {f g : α → Tree} {S : α → ℕ} (hf : BigO (fun i => (f i).size) S) (hg : BigO (fun i => (g i).size) S) :
      BigO (fun i => ((f i).node (g i)).size) S := (hf.add hg).add (.const 1)
  refine node ⟨2, fun i => ?_⟩ (node (binary fun i => ?_) (node (binary fun i => ?_)
    (node ((bigO_size_binary.comp fun i => (j i).t).mono_right fun _ => Nat.le_add_left ..)
      ((BigO.const (enc (Binary.mk c)).size).mono_left fun i => by simp [same]))))
  · simp only [size_enc_nat]
    omega
  · exact (fits i).trans (Nat.pow_add 2 .. ▸ Nat.mul_le_mul (few i) (Nat.sub_le ..))
  · exact (few i).trans (Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_left ..))

end RAM

/-- A number is rewritten in unary in time polynomial in the number. -/
theorem inTime_toUnary :
    ∃ a : ℕ, InTime (fun w : ℕ => (enc (Binary.mk w)).word) (fun w => (enc w).word) fun w => (w + 1) ^ a := by
  obtain ⟨a, print⟩ := inTime_writeUnary (e := fun w : ℕ => enc (Binary.mk w)) (n := fun w => w) .self PTree.self
  have size : BigO (fun w : ℕ => (enc (Binary.mk w)).size) fun w => w + 1 :=
    bigO_size_binary.mono_right fun w => (Nat.log_le_self 2 w).trans w.le_succ
  have length : BigO (fun w : ℕ => (enc (Binary.mk w)).word.length) fun w => (w + 1) ^ (a + 1) := by
    simpa only [Tree.length_word] using size.mono_right fun w => Nat.le_self_pow a.succ_ne_zero _
  exact ⟨a + 1, print.mono ((length.add length).add
    ((bigO_mul .rfl (bigO_pow size Nat.succ_pos a) Nat.succ_pos fun w => Nat.pow_pos w.succ_pos).mono_right
      fun _ => Nat.pow_succ'.ge))⟩

open RAM in
/-- **Theorem 10.3 (a).** -/
theorem ram_speedup : RAMSpeedup := by
  intro R hR
  obtain ⟨a₁, formula⟩ := hR.definable_job
  obtain ⟨a₂, game⟩ := formula.mem_ATIME
  obtain ⟨a₃, toUnary⟩ := inTime_toUnary
  refine ⟨a₁ + a₂ + a₃, fun w k t L fits two constructible ⟨c, decides⟩ => ?_⟩
  generalize hT : (fun n => n + ⌈(t n : ℝ) ^ (3 / 4 : ℝ) * (w n + Real.logb 2 (t n)) ^ (a₁ + a₂ + a₃)⌉₊) = T
  let job (x : List Bool) : Job := ⟨x, w x.length, k x.length, t x.length, c, (fits _).2.1⟩
  let S (x : List Bool) := w x.length + Nat.log 2 (t x.length)
  have pos (x) : 0 < S x := Nat.add_pos_left ((fits _).1.trans (fits _).2.1) _
  have real (x) : (S x : ℝ) ≤ w x.length + Real.logb 2 (t x.length) := by
    simpa [S] using Real.natLog_two_le_logb (t x.length)
  have reading : BigO (fun x : List Bool => x.length) fun x => T x.length := .of_le fun _ => hT ▸ Nat.le_add_right ..
  -- There is time for `H³` times a power of `w + log t`.
  have budget {f : List Bool → ℕ} (h : BigO f S) (a : ℕ) (le : a ≤ a₁ + a₂ + a₃) :
      BigO (fun x => phases c (t x.length) ^ 3 * f x ^ a) fun x => T x.length := by
    subst hT
    refine (bigO_mul .rfl ((bigO_pow h pos a).mono_right fun x => Nat.pow_le_pow_right (pos x) le)
      (fun _ => Nat.pow_pos (phases_pos ..)) fun x => Nat.pow_pos (pos x)).trans
      ((bigO_phases_cube c (fun _ => Nat.two_pos.trans_le (two _)) fun x => ?_).mono_right fun _ => Nat.le_add_left ..)
    exact (Nat.cast_pow ..).trans_le (pow_le_pow_left₀ (Nat.cast_nonneg _) (real x) _)
  -- So there is time to write down the short data, and to walk down the formula.
  have binary (g) (mem : g ∈ [w, k, t]) :
      InTime (fun x => x) (fun x => (enc (Binary.mk (g x.length))).word) fun x => T x.length := by
    subst hT
    exact ((constructible g mem).inTime_length fun _ => Nat.le_add_right ..).mono <| .of_le fun x =>
      Nat.add_le_add_left (Nat.ceil_mono
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ((Nat.one_le_cast.2 (pos x)).trans (real x))))) _
  have unary : InTime (fun x => x) (fun x => (enc (w x.length)).word) fun x => T x.length :=
    ((binary w (by simp)).comp (toUnary.pull fun x : List Bool => w x.length)).mono <| BigO.rfl.add <|
      (budget (f := fun x => w x.length + 1) ((BigO.of_le fun _ => Nat.le_add_right ..).add (.const 1)) a₃
        (by omega)).mono_left fun _ => Nat.le_mul_of_pos_left _ (Nat.pow_pos (phases_pos ..))
  have walk := budget (Job.bigO_size job (fun _ => rfl) fun x => (fits _).2.2) (a₁ + a₂) (by omega)
  refine game L job T (fun _ => rfl) (fun x => decides x _ le_rfl)
    (unary.node (.node (InTime.length.mono reading) ((binary k (by simp)).node ((binary t (by simp)).node
      (g := fun _ => enc (Binary.mk c)) (.const _)))))
    ((reading.add (walk.const_mul 3)).mono_left fun x => ?_)
  have total {H s : ℕ} (hH : 0 < H) (hs : 0 < s) :
      s ^ a₂ * (H * s ^ a₁ + 1) + H ^ 3 * s ^ a₁ ≤ 3 * (H ^ 3 * s ^ (a₁ + a₂)) :=
    calc _ ≤ s ^ a₂ * (H ^ 3 * s ^ a₁ + H ^ 3 * s ^ a₁) + s ^ a₂ * (H ^ 3 * s ^ a₁) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) H))
            (Nat.mul_pos (Nat.pow_pos hH) (Nat.pow_pos hs)))) (Nat.le_mul_of_pos_left _ (Nat.pow_pos hs))
      _ = _ := by ring
  exact (Nat.add_assoc ..).trans_le (Nat.add_le_add_left (total (phases_pos ..) (Tree.size_pos _)) _)

end SizeDepth
