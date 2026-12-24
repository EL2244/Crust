import ConcreteGap.Circuit.Bookkeeping
import ConcreteGap.Circuit.Routing

/-!
# The tests in one visit

Each party decides whether the position and the tile are new, and whether an earlier visit has crossed this one.
-/

noncomputable section
namespace ConcreteGap.Circuit
open Complexity Layout
open Finset hiding ext

variable {α ι : Type} [Coded ι] {e : α → Tree} {Γ : Scope α ι}

variable (e) in
/-- The layouts `L a` have the stages of the layout `S`, and the printer knows their grids. -/
structure PrintedLayout (L : α → Layout) (S : Layout) : Prop where
  word : ∀ a, (L a).word = S.word
  label : ∀ a, (L a).label = S.label
  a : PTime e fun a => (L a).a

variable {L : α → Layout} {S : Layout} (printed : PrintedLayout e L S)
include printed

theorem PrintedLayout.weaken : PrintedLayout (counted e) (fun p => L p.1) S :=
  ⟨fun _ => printed.word _, fun _ => printed.label _, printed.a.weaken⟩

theorem PrintedLayout.depth (a : α) (j : ℕ) : (L a).depth j = S.depth j := by simp only [Layout.depth, printed.word]

theorem PrintedLayout.hullSize (a : α) (y : List F2) (j : ℕ) : (L a).hullSize y j = S.hullSize y j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [hullSize_succ, hullSize_succ, ih, printed.word]

variable {c : α → Conversation} {β : α → ℕ} {v w : α → Talk} {j k : ℕ} {y : List F2}

/-- The position and the tile are compared with each known pair. -/
theorem Test.isNew (rows : Mat e Γ free (fun _ => S.hullSize y j) (fun a => 2 * (L a).a) fun a => (L a).hullRow (c a) y (β a) j)
    (hv : Vec e Γ free (fun a => 2 * (L a).a) v) :
    Test e Γ (fun a => S.hullSize y j * (4 * (L a).a + 2))
      fun a => IsNew ((L a).known (c a) y (β a) j) ((L a).position (v a), (L a).tile (v a)) := by
  have hA := printed.a
  refine .as (Test.all (fun _ => S.hullSize y j) (Test.op (¬· ∧ ¬·)
    (Test.all (fun p => (L p.1).a) (Test.eq (rows.get fun p => (p.1.2, p.2)) (hv.get fun p => p.2)))
    (Test.all (fun p => (L p.1).a) (Test.eq (rows.get fun p => (p.1.2, (L p.1.1).a + p.2)) (hv.get fun p => (L p.1.1).a + p.2)))))
    fun a _ _ _ => congrArg bitOf ?_
  simp only [IsNew, mem_known_iff, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, ne_eq, funext_iff, Fin.forall_iff,
    position, tile, printed.hullSize]

/-- The known pairs of a bucket, from the earlier visits to it. -/
theorem Mat.hull (j : ℕ) (past : ∀ k < j, S.word k = y → Vec e Γ free (fun a => 2 * (L a).a) fun a => c a k (β a)) :
    Mat e Γ (fun a => (S.hullSize y j - 1) * (10 * (L a).a + 2)) (fun _ => S.hullSize y j) (fun a => 2 * (L a).a)
      fun a => (L a).hullRow (c a) y (β a) j := by
  have hA := printed.a
  induction j with
  | zero =>
    exact Makes.reindex Bit.zero (fun _ _ => ()) (.const _) (by simp) fun _ _ k hk => by simp [hullSize, earlierVisits] at hk
  | succ j ih =>
    have earlier := ih fun k hk => past k (by omega)
    by_cases word : S.word j = y <;>
      simp only [hullRow, hullSize_succ, printed.word, printed.hullSize, word, ite_true, ite_false]
    swap; exact earlier
    have now := past j j.lt_succ_self word
    by_cases first : S.hullSize y j = 0 <;> simp only [first, ite_true, ite_false]
    · exact Makes.reindex now (fun _ k => k.2) (by ptime) (by simp) fun _ _ k hk => ⟨hk.2, rfl⟩
    refine .as (let_bits rows := earlier;
      let_bits new := Test.isNew printed rows now.within;
      Mat.entries (fun _ => S.hullSize y j + S.hullSize y j) (fun a => 2 * (L a).a)
        (Bit.ite (fun p => p.1.2 < S.hullSize y j) (rows.get fun p => (p.1.2, p.2))
          (Bit.add (rows.get fun p => (p.1.2 - S.hullSize y j, p.2))
            (Bit.mul new.within (Bit.add (rows.get fun p => (0, p.2)) (now.get fun p => p.2)))))) (by intros; rfl) fun a _ => ?_
    obtain ⟨n, size⟩ := Nat.exists_eq_succ_of_ne_zero first
    tally
    rw [sum_range_add, sum_eq_zero fun i hi => by simp [mem_range.1 hi]]
    simp only [ite_eq_right (not_lt.2 (Nat.le_add_right _ _)), sum_const, card_range, smul_eq_mul, size, Nat.succ_eq_add_one,
      show max 1 (2 * (n + 1)) - 1 = 2 * n + 1 by omega, Nat.add_sub_cancel]
    linarith

variable (e Γ L) in
/-- The talk `v` of stage `j` is at hand, up to its `n`-th switch. -/
abbrev TalkUntil (j n : ℕ) (v : α → Talk) : Prop :=
  Vec e Γ free (fun a => 2 * (L a).a + ((L a).label j).length + 2 * n) v

theorem Bit.turn {n : ℕ} (hv : TalkUntil e Γ L j n v) (X : Party) {i : ℕ} (hi : i < n) :
    Bit e Γ free fun a => (L a).turn j (v a) X i :=
  hv.get (fun a => 2 * (L a).a + ((L a).label j).length + 2 * i + X.toNat) (fun _ _ => by have := X.toNat_le; dsimp only; omega)
    (by have := printed.a; simp only [printed.label]; ptime)

/-- Whether the label is right and the first `n` turns agree. -/
theorem Test.reaches {m : ℕ} (hv : TalkUntil e Γ L j m v) (n : ℕ) (hn : n ≤ m) :
    Test e Γ (fun _ => (S.label j).length + 2 * n) fun a => (L a).Reaches j (v a) n := by
  have hA := printed.a
  induction n with
  | zero =>
    simp only [TalkUntil, printed.label] at hv
    exact .as (Test.equals (fun _ => (S.label j).length) (fun p => (S.label j).getD p.2 0) (hv.get fun p => 2 * (L p.1).a + p.2))
      (by simp [Reaches, HasLabel, reported, printed.label])
  | succ n ih =>
    exact .as (Test.and (ih (by omega)) (Test.eq (Bit.turn printed hv alice hn) (Bit.turn printed hv bob hn)))
      (by simp only [Reaches, Nat.forall_lt_succ_right, and_assoc, implies_true])

/-- Whether the first `d` turns lead to a run that the printer knows. -/
theorem Test.leadsTo {m : ℕ} (hw : TalkUntil e Γ L k m w) (d : ℕ) (hd : d ≤ m) (hβ : PTime e β) :
    Test e Γ (fun _ => d) fun a => (L a).descend k (β a / 2 ^ d) (w a) d = β a := by
  induction d generalizing β with
  | zero => exact (Bit.const (fun _ => bitOf True) (.const _)).is (by simp [descend])
  | succ d ih =>
    have gate (r : ℕ) := Bit.op (fun u b => bitOf (u = 1 ∧ b.val = r)) (ih (β := fun a => β a / 2) (by omega) (by ptime))
      (Bit.turn printed hw alice hd)
    refine .as (Bit.ite (fun a => β a % 2 = 0) (gate 0).within (gate 1).within) fun a _ _ _ => ?_
    have := ((L a).turn k (w a) alice d).val_lt
    simp only [descend, bitOf_eq_one, pow_succ', ← Nat.div_div_eq_div_mul]
    split <;> exact congrArg bitOf (propext (by omega))

omit printed in
/-- The gates that compare a visit of stage `j` with one of the earlier stage `k`. -/
def crossCost (S : Layout) (a k j : ℕ) : ℕ :=
  2 * a + (S.label k).length + 3 * (S.depth k - S.depth j) + 4 * meet (S.word k) (S.word j) + 2

/-- Whether the visit of stage `k` has crossed this one. -/
theorem Test.crosses (hv : TalkUntil e Γ L j (meet (S.word k) (S.word j)) v)
    (past : TalkUntil e Γ L k (S.depth k) fun a => c a k (β a / 2 ^ (S.depth k - S.depth j)))
    (deeper : S.depth j ≤ S.depth k) (hβ : PTime e β) :
    Test e Γ (fun a => crossCost S (L a).a k j) fun a => (L a).Crosses (c a) k j (β a) (v a) := by
  have hA := printed.a
  have short := meet_le_depth (L := S) (S.word k) j
  simp only [Crosses, crossCost, printed.depth, printed.word]
  generalize meet (S.word k) (S.word j) = n at *
  generalize hd : S.depth k - S.depth j = d at *
  have same_run (i) (hi : i ≤ n) : Test e Γ (fun _ => d + 2 * i)
      fun a => (L a).descend k (β a / 2 ^ d) (c a k (β a / 2 ^ d)) (d + i) = (L a).descend j (β a) (v a) i := by
    induction i with
    | zero => exact Test.leadsTo printed past d (by omega) hβ
    | succ i ih =>
      refine .as (Test.and (ih (by omega)) (Test.eq (Bit.turn printed past alice (i := d + i) (by omega))
        (Bit.turn printed hv alice hi))) fun a _ _ _ => congrArg bitOf (propext ?_)
      have digits (x y : ℕ) (b b' : F2) : x = y ∧ b = b' ↔ 2 * x + b.val = 2 * y + b'.val := by
        have := b.val_lt; have := b'.val_lt
        rw [← (ZMod.val_injective 2).eq_iff]; omega
      exact digits ..
  exact .as (Test.and (Test.reaches printed past (d + n) (by omega)) (Test.and
    (Test.all (fun a => (L a).a) (Test.eq (past.get fun p => (L p.1).a + p.2) (hv.get fun p => (L p.1).a + p.2)))
    (same_run n le_rfl))) (by simp only [funext_iff, Fin.forall_iff, tile, implies_true])

end ConcreteGap.Circuit
