import CellSpec.AbsenceExclusion
import CellSpec.UpdateRelation
/-! From the circuit's relation to one insertion step: on an honest root, InsW gives R(L + k), or an H_qt collision between a witness input and an input of R(L) on k's path, or Coll. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ClearedLeafRows
open TowerField Leaf
variable (P : Cell.Par)
def CollL (c : Nat) (k : Dg) (L : List Dg) (u : XW) : Prop := ∃ j ≤ u.n, ∃ a ∈ wit P c k u j, ∃ b ∈ hon P (85 - c - j) (c + j) (digit k (c + j)) (sub c k L j), Clash P a b
theorem inp_inj2 {b x s y t} (h : inp b x s = inp b y t) : s = t := by
  cases b <;> simp only [inp, D.l, List.cons_append, List.nil_append, List.cons.injEq, if_true, if_false, Bool.false_eq_true] at h <;> exact D.ext (by tauto) (by tauto) (by tauto) (by tauto)
theorem dlt (k i) : digit k i < 8 := by unfold digit; split <;> omega
theorem Rsm (f i L) (h : L.length ≤ 3) : R P f i L = hL P (L.getD 0 Z, L.getD 1 Z, L.getD 2 Z) := by cases f <;> simp [R, h]
theorem walk {c d k u L} (hc : c + d ≤ 85) (x : X P c d (R P (86 - c) c L) k u) (no : ¬ CollL P c k L u) :
    (∀ j < u.n, 3 < (sub c k L j).length ∧ u.p (c + j) = sibs P (kids P (85 - c - j) (c + j) (sub c k L j)) (digit k (c + j))) ∧
    (sub c k L u.n).length ≤ 3 ∧ u.leaf = ((sub c k L u.n).getD 0 Z, (sub c k L u.n).getD 1 Z, (sub c k L u.n).getD 2 Z) := by
  obtain ⟨hn, rt, -⟩ := x
  have inj : ∀ j ≤ u.n, ∀ a ∈ wit P c k u j, ∀ b ∈ hon P (85 - c - j) (c + j) (digit k (c + j)) (sub c k L j), Cell.H P "qt" a = Cell.H P "qt" b → a = b :=
    fun j hj a ha b hb e => by by_contra z; exact no ⟨j, hj, a, ha, b, hb, z, e⟩
  simp only [wit, hon, lvI, List.forall_mem_cons] at inj
  have S : ∀ j < u.n, reroot P c u.n k u.p (hL P u.leaf) (u.n - j) = R P (85 - c - j + 1) (c + j) (sub c k L j) →
      (3 < (sub c k L j).length ∧ u.p (c + j) = sibs P (kids P (85 - c - j) (c + j) (sub c k L j)) (digit k (c + j))) ∧
      reroot P c u.n k u.p (hL P u.leaf) (u.n - (j + 1)) = R P (85 - c - (j + 1) + 1) (c + (j + 1)) (sub c k L (j + 1)) := by
    intro j hj b
    obtain ⟨-, ⟨i1, i2, -⟩, ⟨-, -, i3, -⟩, ⟨-, -, -, i4, -⟩, -⟩ := inj j (by omega)
    rw [show u.n - j = u.n - j - 1 + 1 by omega, reroot, show c + u.n - 1 - (u.n - j - 1) = c + j by omega, up, step_eq, R] at b; split at b
    · exact absurd (i1 (by rw [R] at b; exact b)) (inp_ne _ _ _ _)
    · rw [oct_up P _ _ (dlt k (c + j)), up, step_eq P ((digit k (c + j)).testBit 2)] at b
      have t := inp_inj (i2 b); rw [step_eq P ((digit k (c + j)).testBit 1), step_eq P ((digit k (c + j)).testBit 1)] at t
      have t' := inp_inj (i3 t); rw [step_eq, step_eq] at t'
      refine ⟨⟨by omega, Prod.ext (inp_inj2 (i4 t')) (Prod.ext (inp_inj2 (i3 t)) (inp_inj2 (i2 b)))⟩, ?_⟩
      rw [show 85 - c - (j + 1) + 1 = 85 - c - j by omega]; exact inp_inj (i4 t')
  have V : ∀ j ≤ u.n, reroot P c u.n k u.p (hL P u.leaf) (u.n - j) = R P (85 - c - j + 1) (c + j) (sub c k L j) := by
    intro j; induction j with
    | zero => intro _; rw [show 85 - c - 0 + 1 = 86 - c by omega]; exact rt
    | succ j ih => intro hj; exact (S j hj (ih (by omega))).2
  refine ⟨fun j hj => (S j hj (V j (by omega))).1, ?_⟩
  have b := V _ (Nat.le_refl _); obtain ⟨⟨i1, i2, -⟩, -⟩ := inj _ (Nat.le_refl _)
  rw [Nat.sub_self, reroot, R] at b; split at b
  · next l => exact ⟨l, lfI_inj (i1 (by rw [R] at b; exact b))⟩
  · rw [oct_up P _ _ (dlt k (c + u.n)), up, step_eq] at b; exact absurd (i2 b).symm (inp_ne _ _ _ _)
theorem sub_mem (c k L) (j) : ∀ x ∈ sub c k L j, x ∈ L := by
  induction j with
  | zero => exact fun _ => id
  | succ j ih => exact fun x a => ih x (List.mem_filter.1 a).1
theorem ins_R {c d k rt' u L} (hc : c + d ≤ 85) (h : InsW P c d (R P (86 - c) c L) k rt' u) (nz : Z ∉ L) :
    (k ∉ L ∧ rt' = R P (86 - c) c (L ++ [k])) ∨ CollL P c k L u ∨ ∃ i < c + d, Coll P (u.p i) (digit k i) := by
  refine or_iff_not_imp_right.2 fun x => ?_; rw [not_or] at x
  refine ⟨fun m => x.1 (X_excludes P hc h.1 m), ?_⟩
  obtain ⟨Q, l, e⟩ := walk P hc h.1 x.1; have hn := h.1.1; have z : Z ∉ sub c k L u.n := fun a => nz (sub_mem _ _ _ _ _ a)
  have b : Canon u.leaf ∧ newSub P (c + u.n) u.leaf k = R P (86 - (c + u.n)) (c + u.n) (sub c k L u.n ++ [k]) := by
    rw [e]; generalize sub c k L u.n = S at *
    rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨e, _ | _⟩⟩⟩ <;> simp [eq_comm (a := Z)] at l z <;> (try omega) <;> simp [Canon, newSub, put, *] <;> rw [Rsm P _ _ _ (by simp)] <;> rfl
  have B : ∀ j ≤ u.n, reroot P c u.n k u.p (newSub P (c + u.n) u.leaf k) j = R P (86 - (c + (u.n - j))) (c + (u.n - j)) (sub c k L (u.n - j) ++ [k]) := by
    intro j hj; induction j with
    | zero => exact b.2
    | succ j ih =>
      obtain ⟨p1, p2⟩ := Q (u.n - (j + 1)) (by omega)
      rw [reroot, ih (by omega), show c + u.n - 1 - j = c + (u.n - (j + 1)) by omega, p2, show u.n - j = u.n - (j + 1) + 1 by omega, sub, ← Nat.add_assoc, Nat.sub_sub 85]
      have hi : c + (u.n - (j + 1)) < 85 := by omega
      generalize c + (u.n - (j + 1)) = i at *; generalize sub c k L (u.n - (j + 1)) = S at *
      rw [show 86 - i = 85 - i + 1 by omega, show 86 - (i + 1) = 85 - i by omega, R, if_neg (by simp; omega)]
      simp only [oct, List.filter_append, List.filter_cons, List.filter_nil]; have := dlt k i
      generalize digit k i = q at *; interval_cases q <;> simp <;> rfl
  have := B _ (Nat.le_refl _); rw [Nat.sub_self] at this; exact ((h.2 b.1).resolve_left x.2).trans this
/-- Coll names a collision between one of the level's three witness inputs and an all-empty node input -/
theorem Coll.named {l d} (h : Coll P l d) : ∃ a ∈ lvI P d l (Zl P), ∃ n < 3, Clash P a ((E P n).l ++ (E P n).l) := by
  by_contra no
  have k : ∀ b x s n, n < 3 → inp b x s ∈ lvI P d l (Zl P) → step P b x s = E P (n + 1) → x = E P n ∧ s = E P n := fun b x s n hn m e => by
    have : inp b x s = inp b (E P n) (E P n) := by_contra fun z => no ⟨_, m, n, hn, by cases b <;> exact z, (step_eq ..).symm.trans e⟩
    exact ⟨inp_inj this, inp_inj2 this⟩
  have a := k _ _ _ 2 (by omega) (by simp [lvI]) h.2; have b := k _ _ _ 1 (by omega) (by simp [lvI]) a.1; have c := k _ _ _ 0 (by omega) (by simp [lvI]) b.1
  exact h.1 (Prod.ext c.2 (Prod.ext b.2 a.2))
end ClearedLeafRows
#print axioms ClearedLeafRows.Coll.named
#print axioms ClearedLeafRows.ins_R
