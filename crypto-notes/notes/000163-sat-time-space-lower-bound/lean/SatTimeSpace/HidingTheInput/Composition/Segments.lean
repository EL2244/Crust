import SatTimeSpace.HidingTheInput.Constructions
/-!
# Segments

A segment follows the machine unless it is abandoned, and it depends on X only through the hidden
bits that it reads.
-/
namespace SatTimeSpace.Hiding

/-! ## Steps on a hidden input -/

section
variable {σ : Type} {addr : σ → ℕ} {step : σ → Bool → σ} {hidden X X' : ℕ → Bool} {u S : ℕ}

/-- The list of the blocks that have been read only grows. -/
theorem countingStep_suffix (z : σ × List ℕ) :
    z.2 <:+ (countingStep addr step hidden u S X z).2 := by
  unfold countingStep
  split_ifs <;> simp

/-- **A run depends only on the hidden bits that it reads.** -/
theorem depends_on_reads (t : ℕ) (z : σ × List ℕ)
    (agree : ∀ i ∈ ((countingStep addr step hidden u S X')^[t] z).2, X i = X' i) :
    (countingStep addr step hidden u S X)^[t] z = (countingStep addr step hidden u S X')^[t] z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply'] at agree ⊢
    rw [ih fun i mem => agree i ((countingStep_suffix _).subset mem)]
    clear ih
    generalize (countingStep addr step hidden u S X')^[t] z = w at *
    unfold countingStep at *
    generalize addr w.1 / 2 ^ u = block at *
    have := agree block
    grind

/-- Until it has read `S` hidden bits, it is the run of the machine on Z_h(X). -/
theorem steps_follow (t : ℕ) (z : σ × List ℕ)
    (few : ((countingStep addr step hidden u S X)^[t] z).2.length < S) :
    ((countingStep addr step hidden u S X)^[t] z).1 =
      (fun C => step C (hidden (addr C) && X (addr C / 2 ^ u)))^[t] z.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply'] at few ⊢
    have earlier := (countingStep_suffix _).length_le.trans_lt few
    rw [← ih earlier]
    generalize (countingStep addr step hidden u S X)^[t] z = w at *
    rw [countingStep, ite_eq_right (Nat.not_le.2 earlier)]
    cases hidden (addr w.1) <;> simp

/-- So `N` segments of `T` steps, none of which is abandoned, are `T N` steps of the machine. -/
theorem segments_follow (T N : ℕ) (C : σ × Bool)
    (alive : ((runOrAbandon (countingStep addr step hidden u S X) T S)^[N] C).2 = false) :
    ((runOrAbandon (countingStep addr step hidden u S X) T S)^[N] C).1 =
      (fun C => step C (hidden (addr C) && X (addr C / 2 ^ u)))^[T * N] C.1 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Nat.mul_succ, add_comm (T * N), Function.iterate_add_apply _ T]
    simp only [Function.iterate_succ_apply'] at alive ⊢
    generalize (runOrAbandon (countingStep addr step hidden u S X) T S)^[N] C = w at *
    simp only [runOrAbandon, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le] at alive
    rw [← ih alive.1]
    exact steps_follow T _ alive.2

end

/-! ## Time and space -/

variable {α : Type} [Enc α]

@[pt] theorem hiddenPosition_pt {h : α → List ℕ} {B u i : α → ℕ} (hh : PolyTime h)
    (hB : Small B) (hu : Small u) (hi : PolyTime i) :
    PolyTime fun a => hiddenPosition (h a) (B a) (u a) (i a) := by
  unfold hiddenPosition
  refine PolyTime.div ?_ (by pt)
  refine PolyTime.foldr (f := fun p a acc => (a + i p * acc) % 2 ^ (B p + u p))
    (B := fun p => 2 * (B p + u p)) (by pt) (by pt) hh (Small.poly (by pt)) fun p k => sz_nat_le ?_
  cases (h p).drop k with
  | nil => exact Nat.two_pow_pos _
  | cons a l => exact Nat.mod_lt _ (Nat.two_pow_pos _)

variable (M : Machine α) (x r : α → ℕ)

@[pt] theorem readLimit_small {β : Type} [Enc β] {p : β → α} (hp : PolyTime p) :
    Small fun z => readLimit M (p z) := by
  have := M.size_small
  unfold readLimit; pt

/-- A step takes time q^O(1) if the hidden bits are given by a list of those that are 1. -/
theorem hiddenStep_pt (hx : Small x) (hr : Small r) :
    PolyTime2 fun (q : (α × List ℕ) × Tree × List ℕ) (z : Tree × List ℕ) =>
      hiddenStep M x r q.1 (fun i => decide (i ∈ q.2.2)) z := by
  have := M.addr_pt
  have := M.step_pt
  unfold hiddenStep countingStep isHidden; pt

/-- The configuration and the list of blocks stay short. -/
theorem hiddenStep_short (p : α × List ℕ) (X : ℕ → Bool) (t : ℕ) (C : Tree) :
    letI z := (hiddenStep M x r p X)^[t] (C, [])
    sz z.1 ≤ max (M.size p.1) (sz C) ∧ z.2.length ≤ readLimit M p.1 ∧ ∀ i ∈ z.2, i < 2 ^ x p.1 := by
  refine Function.Iterate.rec (fun z : Tree × List ℕ =>
    sz z.1 ≤ max (M.size p.1) (sz C) ∧ z.2.length ≤ readLimit M p.1 ∧ ∀ i ∈ z.2, i < 2 ^ x p.1)
    (by simp) (fun z ⟨fits, few, short⟩ => ?_) t
  have next := fun b => (M.step_le p.1 z.1 b).trans (le_max_left _ (sz C))
  unfold hiddenStep countingStep
  split_ifs with full hidden seen
  · exact ⟨fits, few, short⟩
  · exact ⟨next _, few, short⟩
  · exact ⟨next _, Nat.not_le.1 full, List.forall_mem_cons.2 ⟨hidden_lt hidden, short⟩⟩
  · exact ⟨next _, few, short⟩

theorem segments_fit (p : α × List ℕ) (X : ℕ → Bool) (t : ℕ) {C : Tree × Bool}
    (fits : sz C.1 ≤ M.size p.1) : sz ((segment M x r p X)^[t] C).1 ≤ M.size p.1 :=
  Function.Iterate.rec (fun C : Tree × Bool => sz C.1 ≤ M.size p.1) fits
    (fun C fits => (hiddenStep_short M x r p X _ C.1).1.trans (max_le le_rfl fits)) t

/-- Only the first 2^x bits of `X` matter. -/
theorem segment_congr (p : α × List ℕ) {X X' : ℕ → Bool}
    (agree : ∀ i < 2 ^ x p.1, X i = X' i) : segment M x r p X = segment M x r p X' := by
  funext C
  have : (hiddenStep M x r p X)^[2 ^ r p.1] (C.1, []) =
      (hiddenStep M x r p X')^[2 ^ r p.1] (C.1, []) :=
    depends_on_reads _ _ fun i mem => agree i ((hiddenStep_short M x r p X' _ C.1).2.2 i mem)
  simp only [segment, runOrAbandon, this]

end SatTimeSpace.Hiding
