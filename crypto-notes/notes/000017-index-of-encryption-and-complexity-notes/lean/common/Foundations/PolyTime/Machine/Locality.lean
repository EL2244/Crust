import Mathlib
import Foundations.Machines
import Foundations.PolyTime.Circuit.Cells

noncomputable section

/-! One step of a Turing machine touches only the tops of the stacks; hence it is a local rule on the columns
of a configuration. -/

namespace Pke.Unif

open Crypto.Complexity Turing TM2 Function

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

/-- The label, the state, and cell `i` of each stack. -/
def column (c : Cfg Γ Λ σ) (i : ℕ) : Option Λ × σ × ∀ k, Option (Γ k) :=
  (c.l, c.var, fun k => (c.stk k)[i]?)

/-- The configuration with the lists `R` placed underneath the stacks. -/
def above (c : Cfg Γ Λ σ) (R : ∀ k, List (Γ k)) : Cfg Γ Λ σ := ⟨c.l, c.var, fun k => c.stk k ++ R k⟩

/-- Placed below the stacks `S`, the lists `R` are at depth `D` or more. -/
def Deep (D : ℕ) (S R : ∀ k, List (Γ k)) : Prop := ∀ k, D ≤ (S k).length ∨ R k = []

variable [DecidableEq K]

/-- A bound on the number of stack operations that a statement can perform. -/
def depth : Stmt Γ Λ σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q => depth q + 1
  | .load _ q => depth q
  | .branch _ q q' => depth q + depth q'
  | .goto _ | .halt => 0

theorem update_append (S R : ∀ k, List (Γ k)) (k : K) (l : List (Γ k)) :
    update (fun j => S j ++ R j) k (l ++ R k) = fun j => update S k l j ++ R j := funext fun j => by
  by_cases e : j = k
  · subst e; simp
  · simp [e]

theorem length_update_le {S : ∀ k, List (Γ k)} {k : K} {l : List (Γ k)} (h : l.length ≤ (S k).length + 1) (j : K) :
    (update S k l j).length ≤ (S j).length + 1 := by
  by_cases e : j = k
  · subst e; simpa using h
  · simp [e]

theorem Deep.update {D : ℕ} {S R : ∀ k, List (Γ k)} (h : Deep (D + 1) S R) {k : K} {l : List (Γ k)}
    (hl : (S k).length ≤ l.length + 1) : Deep D (update S k l) R := fun j => (h j).imp_left fun le => by
  by_cases e : j = k
  · subst e; rw [update_self]; omega
  · rw [update_of_ne e]; omega

omit [DecidableEq K] in
theorem Deep.mono {D D' : ℕ} {S R : ∀ k, List (Γ k)} (h : Deep D S R) (le : D' ≤ D) : Deep D' S R :=
  fun j => (h j).imp_left le.trans

omit [DecidableEq K] in
theorem Deep.top {D : ℕ} {S R : ∀ k, List (Γ k)} (h : Deep (D + 1) S R) (k : K) :
    (S k ++ R k).head? = (S k).head? ∧ (S k ++ R k).tail = (S k).tail ++ R k := by
  have := h k
  cases e : S k <;> simp_all

theorem stepAux_append (q : Stmt Γ Λ σ) (v : σ) {S R : ∀ k, List (Γ k)} (h : Deep (depth q) S R) :
    stepAux q v (fun k => S k ++ R k) = above (stepAux q v S) R := by
  induction q generalizing v S with
  | push k f q ih => rw [stepAux, stepAux, ← List.cons_append, update_append, ih _ (h.update (by simp; omega))]
  | peek k f q ih => rw [stepAux, stepAux, (h.top k).1, ih _ (h.mono (Nat.le_succ _))]
  | pop k f q ih => rw [stepAux, stepAux, (h.top k).1, (h.top k).2, update_append, ih _ (h.update (by simp; omega))]
  | load f q ih => exact ih _ h
  | branch f q q' ih ih' =>
    rw [stepAux, stepAux]
    cases f v
    exacts [ih' _ (h.mono (Nat.le_add_left ..)), ih _ (h.mono (Nat.le_add_right ..))]
  | goto | halt => rfl

theorem length_stepAux_le (q : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (j : K) :
    ((stepAux q v S).stk j).length ≤ (S j).length + depth q := by
  induction q generalizing v S with
  | push k f q ih =>
    have := length_update_le (S := S) (k := k) (l := f v :: S k) le_rfl j
    exact (ih ..).trans (by rw [depth]; omega)
  | peek k f q ih => exact (ih ..).trans (by rw [depth]; omega)
  | pop k f q ih =>
    have := length_update_le (S := S) (k := k) (l := (S k).tail) (by simp; omega) j
    exact (ih ..).trans (by rw [depth]; omega)
  | load f q ih => exact ih ..
  | branch f q q' ih ih' =>
    rw [stepAux, depth]
    cases f v
    exacts [(ih' ..).trans (by omega), (ih ..).trans (by omega)]
  | goto | halt => exact le_rfl

/-- One step reaches only a bounded depth into the stacks and increases their lengths by a bounded amount. -/
theorem exists_depth [Finite Λ] (M : Λ → Stmt Γ Λ σ) : ∃ D > 0, ∀ c : Cfg Γ Λ σ,
    (∀ R, Deep D c.stk R → next M (above c R) = above (next M c) R) ∧
      ∀ k, ((next M c).stk k).length ≤ (c.stk k).length + D := by
  obtain ⟨D, hD⟩ := (Set.finite_range fun l => depth (M l)).bddAbove
  refine ⟨D + 1, D.succ_pos, ?_⟩
  rintro ⟨_ | l, v, S⟩
  · exact ⟨fun _ _ => rfl, fun _ => Nat.le_add_right ..⟩
  · have le : depth (M l) ≤ D + 1 := (hD ⟨l, rfl⟩).trans D.le_succ
    exact ⟨fun R h => stepAux_append _ _ (h.mono le),
      fun k => (length_stepAux_le ..).trans (Nat.add_le_add_left le _)⟩

theorem exists_localStep_next [Finite Λ] (M : Λ → Stmt Γ Λ σ) : ∃ D, LocalStep column (next M) D := by
  obtain ⟨D, pos, hD⟩ := exists_depth M
  let top (c : Cfg Γ Λ σ) : Cfg Γ Λ σ := ⟨c.l, c.var, fun k => (c.stk k).take D⟩
  have split (c : Cfg Γ Λ σ) : next M c = above (next M (top c)) fun k => (c.stk k).drop D := by
    rw [← (hD _).1 _ fun k => by simpa [top] using le_total ..]
    simp [above, top]
  refine ⟨D, fun c c' i i' small first near => ?_⟩
  have same : top c = top c' := by
    obtain ⟨l, var, -⟩ : c.l = c'.l ∧ c.var = c'.var ∧ _ := by simpa [column] using first 0 pos
    simp only [top, l, var]
    refine congrArg _ (funext fun k => List.ext_getElem? fun d => ?_)
    simp only [List.getElem?_take]
    split_ifs with lt
    exacts [congrFun (congrArg (·.2.2) (first d lt)) k, rfl]
  rw [split c, split c', ← same]
  refine congrArg (Prod.mk _ <| Prod.mk _ ·) (funext fun k => ?_)
  have short : ((next M (top c)).stk k).length ≤ 2 * D := by
    have := (hD (top c)).2 k
    have := List.length_take_le D (c.stk k)
    simp only [top] at *
    omega
  simp only [above]
  generalize (next M (top c)).stk k = l at short
  rcases lt_or_ge i l.length with lt | le
  · obtain rfl : i = i' := by omega
    rw [List.getElem?_append_left lt, List.getElem?_append_left lt]
  · rw [List.getElem?_append_right le, List.getElem?_append_right (by omega), List.getElem?_drop, List.getElem?_drop,
      show D + (i - l.length) = i + D - l.length by omega, show D + (i' - l.length) = i' + D - l.length by omega]
    exact congrFun (congrArg (·.2.2) (near _ short)) k

end Pke.Unif
