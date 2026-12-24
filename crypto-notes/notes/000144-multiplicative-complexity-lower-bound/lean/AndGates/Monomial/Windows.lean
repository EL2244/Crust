import Mathlib

/-!
# Windows on a circle (Sections 3.1 and 3.3)

We identify a vector `w` of the paper's space `V ⊗ L` with the sequence `j ↦ p_j(w)` of its conjugates. The search for
vectors that kill all windows but one uses only three properties of this space of sequences, which `IsGabidulin` lists.
They are proved in `Conjugates`.

This file says what we search for (`Isolable`), and sets up the search (`Covers`): we begin with two vectors that kill
the windows on either side of `W_0`, and then go round the circle with one run of zeros after another.
-/

namespace AndGates.Monomial

open Module

variable {L : Type} [Field L] {n k r : ℕ} {C : Submodule L (ℤ → L)} {w : ℤ → L} {a b a' b' m : ℤ}

/-- A property that holds at `a` and fails at `b` is lost at some step between them. -/
theorem exists_boundary (P : ℤ → Prop) (le : a ≤ b) (ha : P a) (hb : ¬P b) :
    ∃ g, a ≤ g ∧ g < b ∧ P g ∧ ¬P (g + 1) := by
  induction b, le using Int.leInduction with
  | base => contradiction
  | succ b _ ih => by_cases P b <;> grind

/-- **Definition 3.7.** The sequence `w` is zero on the interval `[a, b)`. The paper says that it annihilates it. -/
def ZeroOn (w : ℤ → L) (a b : ℤ) : Prop := ∀ j, a ≤ j → j < b → w j = 0

theorem ZeroOn.mono (h : ZeroOn w a b) (inside : a ≤ a' ∧ b' ≤ b := by omega) : ZeroOn w a' b' :=
  fun j _ _ => h j (by omega) (by omega)

/-- The properties of the space `C` of sequences of conjugates that comes from a subspace of dimension at least `k` in
the field with `2 ^ n` elements. In coding theory, `C` is a Gabidulin code. -/
structure IsGabidulin (n k : ℕ) (C : Submodule L (ℤ → L)) : Prop where
  /-- The indices form a circle. -/
  periodic : ∀ w ∈ C, ∀ i j : ℤ, (n : ℤ) ∣ i - j → w i = w j
  /-- Any pattern of zeros can be rotated. -/
  rotate : ∀ w ∈ C, ∀ t, ∃ w' ∈ C, ∀ j, w' j = 0 ↔ w (j + t) = 0
  /-- Any values can be prescribed on `k` terms of a progression whose difference is coprime to `n`. -/
  prescribe : ∀ s : ℤ, IsCoprime s n → ∀ (a : ℤ) (y : ℤ → L), ∃ w ∈ C, ∀ i : ℕ, i < k → w (a + s * i) = y (a + s * i)

namespace IsGabidulin

/-- Any `k` neighboring conjugates can be set to arbitrary values. -/
theorem consecutive (hC : IsGabidulin n k C) (a : ℤ) (y : ℤ → L) : ∃ w ∈ C, ∀ j, a ≤ j → j < a + k → w j = y j := by
  obtain ⟨w, mem, h⟩ := hC.prescribe 1 isCoprime_one_left a y
  refine ⟨w, mem, fun j _ _ => ?_⟩
  convert h (j - a).toNat (by omega) using 2 <;> omega

/-- There is a run of `k - 1` zeros that ends just before `p`. -/
theorem run_before (hC : IsGabidulin n k C) (pos : 0 < k) (p : ℤ) : ∃ w ∈ C, w p ≠ 0 ∧ ZeroOn w (p + 1 - k) p := by
  obtain ⟨w, mem, h⟩ := hC.consecutive (p + 1 - k) fun j => if j = p then 1 else 0
  exact ⟨w, mem, by simp [h p (by omega) (by omega)], fun j _ _ => (h j (by omega) (by omega)).trans (ite_eq_right (by omega))⟩

/-- There is a run of `k - 1` zeros that begins just after `p`. -/
theorem run_after (hC : IsGabidulin n k C) (pos : 0 < k) (p : ℤ) : ∃ w ∈ C, w p ≠ 0 ∧ ZeroOn w (p + 1) (p + k) := by
  obtain ⟨w, mem, h⟩ := hC.consecutive p fun j => if j = p then 1 else 0
  exact ⟨w, mem, by simp [h p (by omega) (by omega)], fun j _ _ => (h j (by omega) (by omega)).trans (ite_eq_right (by omega))⟩

end IsGabidulin

/-- The values of a sequence on the window `W_0 = [0, r)`, which the paper calls `π(w)`. -/
def head (r : ℕ) : (ℤ → L) →ₗ[L] Fin r → L := LinearMap.funLeft L L fun l => (l.val : ℤ)

@[simp] theorem head_apply (w : ℤ → L) (l : Fin r) : head r w l = w l.val := rfl

/-- The window `W_0` can be isolated: some `r` vectors of `C` are independent on `W_0`, and on each other window
`W_j = [j, j + r)` one of them is zero. -/
def Isolable (n r : ℕ) (C : Submodule L (ℤ → L)) : Prop :=
  ∃ w : Fin r → ℤ → L, (∀ i, w i ∈ C) ∧ LinearIndependent L (head r ∘ w) ∧
    ∀ j : ℤ, 0 < j → j < n → ∃ i, ZeroOn (w i) j (j + r)

/-- The state of the search. The vectors chosen so far are independent on `W_0`, where their values lie in the space `S`.
They kill the windows `W_j` with `0 < j < m`, and the last `k - r` windows of the circle. -/
def Covers (n k r : ℕ) (C : Submodule L (ℤ → L)) (S : Submodule L (Fin r → L)) (m : ℤ) : Prop :=
  ∃ (q : ℕ) (w : Fin q → ℤ → L), (∀ i, w i ∈ C ∧ head r (w i) ∈ S) ∧ LinearIndependent L (head r ∘ w) ∧
    ∀ j : ℤ, 0 < j → j < n → j < m ∨ n + r ≤ j + k → ∃ i, ZeroOn (w i) j (j + r)

variable {S : Submodule L (Fin r → L)}

theorem exists_notMem_of_finrank_lt (h : finrank L S < r) : ∃ y, y ∉ S :=
  SetLike.exists_not_mem_of_ne_top S (Submodule.lt_top_of_finrank_lt_finrank (by simpa)).ne

theorem finrank_sup_span_le (S : Submodule L (Fin r → L)) (y : Fin r → L) : finrank L ↥(S ⊔ L ∙ y) ≤ finrank L S + 1 := by
  grw [Submodule.finrank_add_le_finrank_add_finrank, finrank_span_le_card]
  simp

/-- A coordinate that is zero on `S` and on `y` is zero on their span. -/
theorem apply_eq_zero_of_mem_sup {y : Fin r → L} {l : Fin r} (hS : ∀ x ∈ S, x l = 0) (hy : y l = 0) :
    ∀ x ∈ S ⊔ L ∙ y, x l = 0 :=
  sup_le (c := LinearMap.ker (LinearMap.proj l : (Fin r → L) →ₗ[L] L)) hS ((Submodule.span_singleton_le_iff_mem _ _).2 hy)

private theorem independent_cons {q : ℕ} {v : Fin q → ℤ → L} (independent : LinearIndependent L (head r ∘ v))
    (new : head r w ∉ Submodule.span L (Set.range (head r ∘ v))) : LinearIndependent L (head r ∘ Fin.cons w v) := by
  rw [Fin.comp_cons]
  exact independent.finCons new

namespace Covers

theorem mono (h : Covers n k r C S m) (le : a ≤ m := by omega) : Covers n k r C S a :=
  let ⟨q, v, mem, independent, kills⟩ := h
  ⟨q, v, mem, independent, fun j pos lt _ => kills j pos lt (by omega)⟩

/-- One more vector, with a run of zeros from `m` up to `b`, kills the windows inside this run. -/
theorem step (h : Covers n k r C S m) (mem : w ∈ C) (new : head r w ∉ S) (run : ZeroOn w m b) :
    Covers n k r C (S ⊔ L ∙ head r w) (b + 1 - r) := by
  obtain ⟨q, v, old, independent, kills⟩ := h
  refine ⟨q + 1, Fin.cons w v, Fin.cases ⟨mem, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩
    fun i => (old i).imp_right Submodule.mem_sup_left, independent_cons independent fun h => new ?_, fun j pos lt _ => ?_⟩
  · exact Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (old i).2) h
  · by_cases before : j < m ∨ n + r ≤ j + k
    · exact (kills j pos lt before).elim fun i h => ⟨i.succ, h⟩
    · exact ⟨0, run.mono⟩

/-- The search begins with the paper's `z_1` and `z_(-b)`. On `W_0` they are nonzero only at its two ends. -/
theorem start (hC : IsGabidulin n k C) (hr : 2 ≤ r) (hk : r ≤ k) :
    ∃ S, Covers n k r C S (k + 1 - r) ∧ finrank L S ≤ 2 ∧ ∀ l : Fin r, 0 < l.val → l.val + 1 < r → ∀ y ∈ S, y l = 0 := by
  obtain ⟨w, hw, last, left⟩ := hC.run_before (by omega) (r - 1 : ℕ)
  obtain ⟨z, hz, first, right⟩ := hC.run_after (by omega) 0
  have only (l : Fin r) (hl : l.val + 1 < r) : ∀ y ∈ ⊥ ⊔ L ∙ head r w, y l = 0 :=
    apply_eq_zero_of_mem_sup (by simp) (left l.val (by omega) (by omega))
  have one : Covers n k r C (⊥ ⊔ L ∙ head r w) 1 := by
    refine ⟨1, fun _ => w, fun _ => ⟨hw, by simp⟩, ?_, fun j _ _ _ => ⟨0, fun i _ _ => ?_⟩⟩
    · have : head r w ≠ 0 := fun h => last (congrFun h ⟨r - 1, by omega⟩)
      simp [Fintype.linearIndependent_iff, this]
    · exact (hC.periodic w hw i (i - n) (by simp)).trans (left _ (by omega) (by omega))
  refine ⟨_, one.step hz (fun h => first (only ⟨0, by omega⟩ hr _ h)) right.mono, ?_, fun l _ hl =>
    apply_eq_zero_of_mem_sup (only l hl) (right l.val (by omega) (by omega))⟩
  have := finrank_sup_span_le ⊥ (head r w)
  rw [finrank_bot] at this
  exact (finrank_sup_span_le _ _).trans (by omega)

/-- The search ends when it has gone round the circle. The chosen vectors are then extended to a basis on `W_0`. -/
theorem isolable (h : Covers n k r C S m) (hC : IsGabidulin n k C) (hk : r ≤ k) (round : n + r ≤ m + k) :
    Isolable n r C := by
  obtain ⟨q, v, mem, independent, kills⟩ := h
  replace mem i := (mem i).1
  replace kills j pos lt := kills j pos lt (by omega)
  obtain ⟨missing, count⟩ := Nat.exists_eq_add_of_le (show q ≤ r by simpa using independent.fintype_card_le_finrank)
  induction missing generalizing q with
  | zero => obtain rfl : r = q := count; exact ⟨v, mem, independent, kills⟩
  | succ missing ih =>
    obtain ⟨y, new⟩ := exists_notMem_of_finrank_lt ((finrank_span_eq_card independent).trans_lt (by simp [count]))
    obtain ⟨w, hw, values⟩ := hC.consecutive 0 fun j => if h : j.toNat < r then y ⟨j.toNat, h⟩ else 0
    obtain rfl : head r w = y := funext fun l => by simp [values l.val (by omega) (by omega)]
    exact ih (q + 1) (Fin.cons w v) (independent_cons independent new) (Fin.cases hw mem)
      (fun j pos lt => (kills j pos lt).elim fun i h => ⟨i.succ, h⟩) (by omega)

end Covers

end AndGates.Monomial
