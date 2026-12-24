import CellSpec.AbsenceGadgets
/-! X under the root R(L) excludes nf from L, or an H_qt input of the witness collides with one on nf's path in the honest trie (one key; inputs are word lists, hashed at 8 B a word). -/
set_option linter.deprecated false
namespace ClearedLeafRows
open TowerField Leaf
variable (P : Cell.Par)
def Clash (a b : List K) : Prop := a ≠ b ∧ Cell.H P "qt" a = Cell.H P "qt" b
def sub (c : Nat) (k : Dg) (L : List Dg) : Nat → List Dg
  | 0 => L
  | j+1 => (sub c k L j).filter (digit · (c + j) = digit k (c + j))
def inp (b : Bool) (x s : Dg) : List K := if b then s.l ++ x.l else x.l ++ s.l
def lfI (c : Lf) : List K := c.1.l ++ c.2.1.l ++ c.2.2.l
/-- the three node inputs of one level, top first -/
def lvI (d : Nat) (l : Lvl) (x : Dg) : List (List K) := [inp (d.testBit 2) (step P (d.testBit 1) (step P (d.testBit 0) x l.1) l.2.1) l.2.2, inp (d.testBit 1) (step P (d.testBit 0) x l.1) l.2.1, inp (d.testBit 0) x l.1]
def sibs (c : Nat → Dg) (d : Nat) : Lvl := let p := fun q => hN P (c (2 * q)) (c (2 * q + 1)); (c (d ^^^ 1), p (d / 2 ^^^ 1), hN P (p (2 * (1 - d / 4))) (p (2 * (1 - d / 4) + 1)))
def kids (f i : Nat) (L : List Dg) (j : Nat) : Dg := R P f (i + 1) (L.filter (digit · i = j))
/-- honest inputs at level i: leaf, and the nodes above child d -/
def hon (f i d : Nat) (L : List Dg) : List (List K) := lfI (L.getD 0 Z, L.getD 1 Z, L.getD 2 Z) :: lvI P d (sibs P (kids P f i L) d) (kids P f i L d)
def wit (c : Nat) (k : Dg) (u : XW) (j : Nat) : List (List K) := lfI u.leaf :: lvI P (digit k (c + j)) (u.p (c + j)) (reroot P c u.n k u.p (hL P u.leaf) (u.n - j - 1))
theorem step_eq (b x s) : step P b x s = Cell.H P "qt" (inp b x s) := by cases b <;> rfl
theorem inp_inj {b x s y t} (h : inp b x s = inp b y t) : x = y := by
  cases b <;> simp only [inp, D.l, List.cons_append, List.nil_append, List.cons.injEq, if_true, if_false, Bool.false_eq_true] at h <;> exact D.ext (by tauto) (by tauto) (by tauto) (by tauto)
theorem inp_ne (b x s c) : inp b x s ≠ lfI c := fun h => by have := congrArg List.length h; cases b <;> simp [inp, lfI, D.l] at this
theorem lfI_inj {a b} (h : lfI a = lfI b) : a = b := by
  simp only [lfI, D.l, List.cons_append, List.nil_append, List.cons.injEq] at h
  exact Prod.ext (D.ext (by tauto) (by tauto) (by tauto) (by tauto)) (Prod.ext (D.ext (by tauto) (by tauto) (by tauto) (by tauto)) (D.ext (by tauto) (by tauto) (by tauto) (by tauto)))
theorem oct_up (c : Nat → Dg) (d) (h : d < 8) : oct P c = up P d (sibs P c d) (c d) := by interval_cases d <;> rfl
theorem X_excludes {c D nf u} {L : List Dg} (hc : c + D ≤ 85) (x : X P c D (R P (86 - c) c L) nf u) (m : nf ∈ L) :
    ∃ j ≤ u.n, ∃ a ∈ wit P c nf u j, ∃ b ∈ hon P (85 - c - j) (c + j) (digit nf (c + j)) (sub c nf L j), Clash P a b := by
  by_contra no; obtain ⟨hn, rt, n1, n2, n3⟩ := x
  have inj : ∀ j ≤ u.n, ∀ a ∈ wit P c nf u j, ∀ b ∈ hon P (85 - c - j) (c + j) (digit nf (c + j)) (sub c nf L j), Cell.H P "qt" a = Cell.H P "qt" b → a = b :=
    fun j hj a ha b hb e => by by_contra z; exact no ⟨j, hj, a, ha, b, hb, z, e⟩
  simp only [wit, hon, lvI, List.forall_mem_cons] at inj
  have d : ∀ i, digit nf i < 8 := by intro i; unfold digit; split <;> omega
  have k : ∀ j ≤ u.n, nf ∈ sub c nf L j ∧ reroot P c u.n nf u.p (hL P u.leaf) (u.n - j) = R P (85 - c - j + 1) (c + j) (sub c nf L j) := by
    intro j; induction j with
    | zero => intro _; exact ⟨m, by rw [show 85 - c - 0 + 1 = 86 - c by omega]; exact rt⟩
    | succ j ih =>
      intro hj; obtain ⟨a, b⟩ := ih (by omega); refine ⟨List.mem_filter.2 ⟨a, by simp⟩, ?_⟩
      obtain ⟨-, ⟨i1, i2, -⟩, ⟨-, -, i3, -⟩, ⟨-, -, -, i4, -⟩, -⟩ := inj j (by omega)
      rw [show u.n - j = u.n - j - 1 + 1 by omega, reroot, show c + u.n - 1 - (u.n - j - 1) = c + j by omega, up, step_eq, R] at b; split at b
      · exact absurd (i1 (by rw [R] at b; exact b)) (inp_ne _ _ _ _)
      · rw [oct_up P _ _ (d (c + j)), up, step_eq P ((digit nf (c + j)).testBit 2)] at b
        have t := inp_inj (i2 b); rw [step_eq P ((digit nf (c + j)).testBit 1), step_eq P ((digit nf (c + j)).testBit 1)] at t
        have t := inp_inj (i3 t); rw [step_eq, step_eq] at t
        rw [show 85 - c - (j + 1) + 1 = 85 - c - j by omega]; exact inp_inj (i4 t)
  obtain ⟨a, b⟩ := k _ (Nat.le_refl _); obtain ⟨⟨i1, i2, -⟩, -⟩ := inj _ (Nat.le_refl _)
  rw [Nat.sub_self, reroot, R] at b; split at b
  · next l =>
    have t : u.leaf = _ := lfI_inj (i1 (by rw [R] at b; exact b)); rw [t] at n1 n2 n3; generalize sub c nf L u.n = S at *
    rcases S with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at a l n1 n2 n3 <;> tauto
  · rw [oct_up P _ _ (d (c + u.n)), up, step_eq] at b; exact inp_ne _ _ _ _ (i2 b).symm
end ClearedLeafRows
#print axioms ClearedLeafRows.X_excludes
