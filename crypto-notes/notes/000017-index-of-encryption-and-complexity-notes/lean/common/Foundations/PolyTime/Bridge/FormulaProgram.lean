import Foundations.Notions.Agreement
import Foundations.PolyTime.Bridge.Formulas
import Foundations.PolyTime.Circuit.Levels

/-! Small programs for threshold formulas. A formula is viewed as gates arranged in levels, and each subformula
is addressed by the place in the code where it starts. -/

noncomputable section

open Pke.Unif Notions

universe u

namespace Pke.Align

section Parse
variable (n m d : ℕ) (w : List F2)

/-- The gates of a formula that has depth `d` and code `w`; places in the code serve as their names. -/
def gates : Levels (Fin (w.length + 1)) m where
  θ o := (w.drop o).idxOf 1
  child i o j := ⟨min (o + (m + 2 + j * codeLength n m (min i d))) w.length, by omega⟩

/-- The literal whose code starts at the given place. -/
def literal (o : Fin (w.length + 1)) (x : Fin n → F2) : F2 := w.getD o 0 + ∑ j : Fin n, w.getD (o + (j + 1)) 0 * x j

variable {n m d w}

/-- If the code of a subformula starts at some place, the gate there takes the value of that subformula. -/
theorem climb_gates {i : ℕ} (ψ : Threshold (Fin n) m i) (hi : i ≤ d) {o : Fin (w.length + 1)}
    (h : ψ.code <+: w.drop o) (x : Fin n → F2) : (gates n m d w).climb 0 (literal n w · x) i o = ψ.val x := by
  obtain ⟨rest, h⟩ := h
  induction ψ generalizing o rest with
  | leaf i c =>
    have read (k : ℕ) : w.getD (o + k) 0 = (w.drop o).getD k 0 := by simp
    have head : w.getD o 0 = c := (read 0).trans (h ▸ rfl)
    simp only [Levels.climb, literal, head, read, ← h, Threshold.code, Threshold.val]
    rw [add_comm]
    cases i <;> simp [List.getElem?_append_left]
  | @gate i θ g ih =>
    have first : (gates n m d w).θ o = θ := by
      have mem : (1 : F2) ∈ List.ofFn fun j : Fin (m + 2) => if θ = j then (1 : F2) else 0 :=
        List.mem_ofFn.2 ⟨θ, ite_eq_left rfl⟩
      simp only [gates, ← h, Threshold.code, List.append_assoc, List.idxOf_append_of_mem mem]
      have := List.getElem_idxOf (List.idxOf_lt_length_of_mem mem)
      rw [List.getElem_ofFn] at this
      exact (congrArg Fin.val (by simpa only [ite_eq_left_iff, zero_ne_one, imp_false, not_not] using this)).symm
    have child (j : Fin m) : (g j).code <+: w.drop ((gates n m d w).child i o j) := by
      simp only [gates, min_eq_left (Nat.le_of_succ_le hi)]
      rw [← List.drop_eq_drop_min, ← List.drop_drop, ← h, ← List.drop_drop, Threshold.code, List.append_assoc,
        List.drop_left' List.length_ofFn, ← take_drop_flatten_ofFn (fun j => length_code (g j)) j]
      exact (List.take_prefix ..).trans ((List.prefix_append ..).drop _)
    have below (j : Fin m) := ih j (Nat.le_of_succ_le hi) _ (child j).choose_spec
    simp only [Levels.climb, Nat.zero_add, below, first, threshold, Threshold.val, Pi.zero_apply, add_zero]

end Parse

variable {α : Type u} {e : α → Tree} {n m d : α → ℕ} {w : α → List F2}

theorem computed_gates (hn : PTime e n) (hm : PTime e m) (hd : PTime e d) (hw : PTime e w)
    (bd : PBound e fun a => (m a + 2) ^ d a) : Levels.Computed e fun a => gates (n a) (m a) (d a) (w a) := by
  have length : PTime (ext e fun _ => ℕ) fun p => codeLength (n p.1) (m p.1) (min p.2 (d p.1)) :=
    .codeLength hn.weaken hm.weaken (by ptime) ((bd.pull _ ptree_ext).of_le fun _ =>
      Nat.pow_le_pow_right (by omega) (min_le_right ..))
  refine ⟨hm, ?_, ?_⟩ <;> unfold gates <;> ptime

theorem uAffine_literal (hn : PTime e n) (hw : PTime e w) :
    UAffine (ext e fun a => Fin ((w a).length + 1)) fun p => literal (n p.1) (w p.1) p.2 := by
  unfold literal
  ptime

end Pke.Align

namespace Pke.Unif

open Pke.Align Filter

/-- If the codes of formulas are computed, then so are programs for them. -/
theorem uProg_of_formula {α : Type u} {e : α → Tree} {n m d : α → ℕ} (φ : ∀ a, Threshold (Fin (n a)) (m a) (d a))
    (hn : PTime e n) (hm : PTime e m) (hd : PTime e d) (hφ : PTime e fun a => (φ a).code)
    (bd : PBound e fun a => (m a + 2) ^ d a) :
    UProg e (fun a (x : V (n a)) => (φ a).val x) fun a => ((m a + 2) ^ d a) ^ 3 :=
  (((computed_gates hn hm hd hφ bd).uProg (leaf := fun a => literal (n a) (φ a).code) (by ptime)
    (uAffine_literal hn hφ) hd bd).pull (fun a => ⟨a, 0⟩) PTime.finZero.ptree_ext).congr fun a x =>
      (climb_gates (o := 0) (φ a) le_rfl List.prefix_rfl x).symm

theorem hasProg_of_formula {n m d : ℕ} (φ : Threshold (Fin n) m d) :
    HasProg (fun x : V n => φ.val x) (((m + 2) ^ d) ^ 3) :=
  (uProg_of_formula (e := fun _ : Unit => .nil) (fun _ => φ) (.const n) (.const m) (.const d) (.const _)
    (.const _)).hasProg ()

variable {F : Notions.Family}

private theorem cube_le {s c n : ℕ} (h : s ≤ n ^ c + c) (hn : 2 ≤ n) : s ^ 3 ≤ n ^ ((c + 1) * 3) :=
  pow_le_pow_mul (h.trans (add_le_pow_succ hn le_rfl (Nat.lt_pow_self hn).le le_rfl)) 3

/-- As a function of key and point, a family in NC¹ is computed by programs of polynomial size. -/
theorem exists_hasProg_of_inNC1 (hF : InNC1 F) :
    ∃ c, ∀ n ≥ 2, HasProg (fun p : V n × V n => curryFamily F n p.1 p.2) (n ^ c) := by
  obtain ⟨m, d, φ, ⟨c, size⟩, eq⟩ := hF
  refine ⟨(c + 1) * 3, fun n hn => ?_⟩
  simp only [curryFamily, eq]
  exact ((hasProg_of_formula (φ n)).mono (cube_le (size n) hn)).comp_affine (IsProj.isAffine (by fun_prop))

end Pke.Unif
