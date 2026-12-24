import ThreeXors.IndependentFactors.Shifts.Hybrids.RevealedTablesFromKeys
import ThreeXors.IndependentFactors.Shifts.Reduction.NoiseProductsOfBatches

/-! # The order of the hybrids

These are the ranks of Step 2 in the proof of Theorem 27.8 (Table 3). Keys are replaced in the order of increasing
`rank`: lower levels first, within a level from the last pass to the first, and within a pass in the reverse of the
order in which a batch applies its gadgets. The selected trees, the frames and the shift come after all levels. The
paper's ranks are triples in lexicographic order, which are packed here into one number.

The *end* of pass `i` on level `e` is `e * levelWidth + (R + 1 - i) * passWidth`, the first rank above those of the
pass. Every root that a pass may read ranks at or above its end (`le_rootRank`). -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

namespace Whole
variable (S : Whole) (c : S.Vec)

/-- The number of ranks reserved for one pass: one for each length of a string in a renaming, and a few for the other
gadgets. -/
noncomputable def passWidth : ℕ := (range (S.R + 1)).sup S.m + 5

/-- The number of ranks reserved for one level. After its passes come a rank for the keys of the noise factors, used
only on level 0, and a rank for the roots `cell` that the level admits. -/
noncomputable def levelWidth : ℕ := (S.R + 1) * S.passWidth + 2

/-- The first rank above all levels, ⊤₀ in the paper. It is the rank of the selected trees. -/
noncomputable def top : ℕ := (S.L₀ + 1) * S.levelWidth

/-- The lowest rank of pass `i` on level `e`. Later passes come first. -/
noncomputable def start (e i : ℕ) : ℕ := e * S.levelWidth + (S.R - i) * S.passWidth

/-- The side that the hidden bits `c` select at a bin with the given unknown: the value of the junta, or 0 if the
unknown is a pair of wires. -/
def side : Payee S.toSetting → F2
  | .sel s => s.f c
  | .pair _ => 0

/-- The planted roots with the name `y` and the bit `e` are roots of selected trees: they belong to the inputs, and the
junta in their name has the value `e`. -/
def IsSelectedTree (y : S.ProductName) (e : F2) : Prop :=
  y.plane.chain = .inp ∧ ∃ s, S.IsSel s (2 ^ (y.plane.pass + 2)) ∧ y.j = S.nm.pay (.sel s) ∧ s.f c = e

/-- The rank of a root, as in the last two columns of Table 3. -/
noncomputable def rootRank : Root S.toSetting → ℕ
  | .cell l .. => (below l.1.chain l.1.level l.1.pass).2 * S.levelWidth + (S.R + 1) * S.passWidth + 1
  | .real .. => S.top + 3
  | .copy .. => S.top + 2
  | .shift _ => S.top + 3
  | .lane .. => (S.R + 1) * S.passWidth
  | .rek y _ _ e => if S.IsSelectedTree c y e then S.top else S.start y.plane.level y.plane.pass
  | .ren u _ _ _ st .. => S.start u.level u.pass + (S.passWidth - 1 - st.child.1.length)
  | .nrm d .. => S.start d.use.level d.use.pass + 3
  | .shr u .. => S.start u.level u.pass + 2
  | .cp u _ y j _ =>
    if (S.stair u.pass).outSide S.ht j = S.side c y.2 then S.top + 1 else S.start u.level u.pass + 1

/-- The rank of a key. The keys of a sharing rank with the roots of its symbols, and the own keys of the noise factors
with the roots of their links. -/
noncomputable def rank : S.Holder → ℕ
  | .inl r => S.rootRank c r.1
  | .inr (.inl x) => S.start 0 x.1.1.1.pass + 2
  | .inr (.inr _) => (S.R + 1) * S.passWidth

/-- Only the track of the inputs has level 0. -/
theorem _root_.Pke.IndependentFactors.Shift.IsStage.level_pos {T : Setting} {h : Fam T.R} {e : ℕ} (s : IsStage h e)
    (ne : h ≠ .inp) : 0 < e := by
  cases h <;> simp only [IsStage, ne_eq, not_true] at s ne <;> omega

/-- Except from the inputs, induced terms go exactly one level down. -/
theorem _root_.Pke.IndependentFactors.Shift.IsStage.succ_eq_of_below {T : Setting} {h h' : Fam T.R} {e e' i : ℕ}
    (s : IsStage h' e') (ne : h ≠ .inp) (eq : below h e i = (h', e')) : e' + 1 = e := by
  cases h <;> simp only [below, ne_eq, not_true] at eq ne <;> (try split_ifs at eq) <;> cases eq <;>
    simp only [IsStage] at s <;> omega

/-- The passes of a level fit into the ranks reserved for it. -/
theorem passes_le_levelWidth (i : ℕ) : (S.R + 1 - i) * S.passWidth ≤ S.levelWidth :=
  (Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans (Nat.le_add_right ..)

/-- A pass ends before the next level begins. -/
theorem pass_end_le_next_level (e i : ℕ) : e * S.levelWidth + (S.R + 1 - i) * S.passWidth ≤ (e + 1) * S.levelWidth :=
  (Nat.add_le_add_left (S.passes_le_levelWidth i) _).trans_eq (Nat.succ_mul ..).symm

/-- Every pass ends before the selected trees are reached. -/
theorem pass_end_le_top {e : ℕ} (le : e ≤ S.L₀) (i : ℕ) : e * S.levelWidth + (S.R + 1 - i) * S.passWidth ≤ S.top :=
  (S.pass_end_le_next_level e i).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ le))

/-- A pass ends before any earlier pass of the same level begins. -/
theorem pass_end_le_start (e : ℕ) {i i' : ℕ} (lt : i' < i) :
    e * S.levelWidth + (S.R + 1 - i) * S.passWidth ≤ S.start e i' :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

/-- Lemma 27.11(a): every root that a batch admits ranks above the pass of the batch. -/
theorem le_rootRank {u : Use S.toSetting} (stage : IsStage u.chain u.level) {r : Root S.toSetting}
    (h : S.Admits u r) : u.level * S.levelWidth + (S.R + 1 - u.pass) * S.passWidth ≤ S.rootRank c r := by
  have top := S.pass_end_le_top stage.le_L₀ u.pass
  have passes := Nat.mul_le_mul_right S.passWidth (Nat.sub_le (S.R + 1) u.pass)
  have earlier {h e i} (a : (h, e) = (u.chain, u.level) ∧ i < u.pass) :=
    (S.pass_end_le_start u.level a.2).trans_eq (congrArg (S.start · i) (Prod.mk.inj a.1).2.symm)
  cases r <;> simp only [Ledger.Admits, rootRank] at h ⊢
  -- The roots of the tables t, q and p, and those of the links, come right after the passes of the level.
  case cell => simp only [h]; omega
  case lane => rw [show u.level = 0 from (h ▸ stage : IsStage .inp _)]; omega
  -- A planted root is selected, or belongs to an earlier pass, or comes from the next level up.
  case rek =>
    split_ifs
    exacts [top, h.elim earlier fun h => (S.pass_end_le_next_level ..).trans
      (stage.succ_eq_of_below h.1 h.2 ▸ Nat.le_add_right ..)]
  -- The roots of the other gadgets belong to earlier passes.
  case cp =>
    have := earlier h
    split_ifs <;> omega
  case ren | nrm | shr => exact (earlier h).trans (Nat.le_add_right ..)
  -- The copies of the frames and the shift come after all levels.
  all_goals omega

end Whole

namespace Maps
variable {S : Whole} {s : ℕ} {ε : ℝ} {μ : Maps S s ε}

/-- The two families have the same keys at all ranks from `n` on. This is how we say that a table depends only on keys
of rank at least `n`. -/
def Keys.Agree (c : S.Vec) (n : ℕ) (k k' : μ.Keys) : Prop := ∀ h, n ≤ S.rank c h → k h = k' h

theorem Keys.Agree.mono {c : S.Vec} {n n' : ℕ} {k k' : μ.Keys} (h : Agree c n k k') (le : n ≤ n') : Agree c n' k k' :=
  fun o ho => h o (le.trans ho)

end Maps

end Pke.IndependentFactors.Shift
