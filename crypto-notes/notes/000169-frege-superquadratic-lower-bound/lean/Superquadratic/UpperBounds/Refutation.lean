import Superquadratic.Geometry
import Superquadratic.UpperBounds.Records
import Superquadratic.UpperBounds.Rows
/-!
# The refutation of Section 5

Name the zero records at the bottom, then the records that these point to, and so on up the cylinder. They form a labeling,
so the rows can be added up. The contradiction is then reached in one pass through the N sums of entries.
-/
namespace Superquadratic.UpperBounds
open ProofSystems.Frege Derives

/-- The column of table t, when zones have 2w + 1 columns. -/
def tableColumn (w : ℕ) (t : Fin 7) : ℕ := 2 * t * (2 * w + 1) + w

variable [Parameters]

def siteAt (y : ℕ) (c : ZMod width) : Site := ⟨c, Fin.clamp y H⟩

/-- The record that is reached by following the pointers up column c for y steps. -/
def record : ℕ → ZMod width → Record
  | 0, c => bottomRecord (siteAt 0 c)
  | y + 1, c => recordAbove (siteAt y c) (record y c)

theorem up_siteAt (y : ℕ) (c : ZMod width) : (siteAt y c).up = siteAt (y + 1) c :=
  Site.ext rfl (Fin.ext (by simp only [siteAt, Site.up, Fin.clamp]; omega))

theorem siteAt_tableColumn (t : Fin 7) : siteAt H (tableColumn w t) = topMiddle ⟨2 * t, by omega⟩ :=
  Site.ext rfl (Fin.ext (min_self H))

theorem tableColumn_injective : Function.Injective fun t => (tableColumn w t : ZMod width) := fun t t' h => by
  have := congrArg (fun c => (siteAt H c).zone.val) h
  simp only [siteAt_tableColumn, zone_topMiddle] at this
  omega

theorem topWord_table (t : Fin 7) {x : Site} (hx : x = siteAt H (tableColumn w t)) (j : Index) :
    (if x = topMiddle x.zone then entryAt x.zone j else constants 0) = fun k => .var (.table t j k) := by
  rw [hx, siteAt_tableColumn, zone_topMiddle, ite_eq_left rfl]
  funext k
  simp [entryAt]

theorem topWord_zero {x : Site} (hx : ¬∃ t, x.column = tableColumn w t) (j : Index) :
    (if x = topMiddle x.zone then entryAt x.zone j else constants 0) = constants 0 := by
  refine ite_eq_right_iff.2 fun middle => funext fun k => ite_eq_right fun even => hx ⟨⟨x.zone / 2, by omega⟩, ?_⟩
  rw [tableColumn, show 2 * (x.zone.val / 2) = x.zone by omega]
  exact congrArg Site.column middle

variable [Budget] [MemoriesFit] {Γ : Context Variable}

/-- (Tables), for seven words that are known to be the entries with the indices j. -/
theorem Knows.sum_ne_zero (hΓ : Knows 102 Γ) (j : Fin 7 → Index) {word : Fin 7 → Fin (21 * μ) → Formula Variable}
    (h : ∀ t, Γ ⊢[1, 100] equal (word t) fun k => .var (.table t (j t) k)) :
    Γ ⊢[1, 1000] ∼(equal (fun k => ((List.finRange 7).map (word · k)).foldr plus (.const false)) (constants 0)) := by
  have sums k (l : List (Fin 7)) : Γ ⊢[1, 103 + 7 * l.length] (l.map (word · k)).foldr plus (.const false) ⇔
      (l.map fun t => .var (.table t (j t) k)).foldr plus (.const false) := by
    induction l with
    | nil => exact (refl (d := 0) .const).mono
    | cons t l ih => exact plus_congr (d := 103 + 7 * l.length) ((h t).bit k).mono ih
  have same := all_congr (l := List.finRange (21 * μ)) fun k =>
    iff_congr (d := 152) (sums k (List.finRange 7)) (refl (A := constants 0 k) .const)
  exact (same.not_congr.symm.replace (hΓ _ (mem_constraints.2 (.inr ⟨j, rfl⟩)))).mono

variable (hΓ : Knows 100 Γ)
include hΓ

/-- **A pass through the sums of entries.** Seven records that hold entries of the seven tables do not sum to zero. -/
theorem Knows.tables {θ : Fin 7 → Record} (named : ∀ t, Named (θ t)) :
    Γ ⊢[N, 2000] (all (List.finRange 7) fun t => holdsEntry t (θ t)) ⇒
      ∼(equal (fun k => ((List.finRange 7).map fun t => θ t .here .f k).foldr plus (.const false)) (constants 0)) := by
  have : Short (List.finRange 7) := .of_le (by simp)
  have sized t j : Sized 13 (equal (θ t .here .f) fun k => .var (.table t j k)) :=
    .equal (fun _ => (named _ _ _ _).mono) fun _ => .var
  -- The seven indices are interleaved into one address.
  let indices (i : Fin (7 * μ)) := indexOf (θ ⟨i % 7, by omega⟩) ⟨i / 7, by omega⟩
  have interleaved (t : Fin 7) (k : Fin μ) : indices ⟨7 * k + t, by omega⟩ = indexOf (θ t) k :=
    congrArg₂ (fun t => indexOf (θ t)) (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))
  rw [N_eq_two_pow]
  refine suppose (.all fun t => .lookup (fun _ => (named _ _ _ _).mono) (sized t)) fun entries => ?_
  refine Derives.by_cases (A := indices) (fun _ => named _ _ _ _) fun a known => ?_
  refine (hΓ.weaken.weaken.sum_ne_zero (fun t k => a ⟨7 * k + t, by omega⟩) (word := (θ · .here .f)) fun t => ?_).mono
  refine ((lookup_iff (A := indexOf (θ t)) (all_intro fun k => ?_) (sized t)).replace
    (entries.weaken.all_elim t (List.mem_finRange t))).mono
  exact interleaved t k ▸ known.bit _

variable (named : ∀ y ≤ H, ∀ c, Named (record y c))
include named

/-- **The named records form a labeling.** Each is stored at its site, and overlaps its right neighbor. -/
theorem Knows.labeling {y : ℕ} (hy : y ≤ H) (c : ZMod width) :
    Γ ⊢[N, 100 * y + 2100] storedAt (siteAt y c) 0 (record y c) ∧
    Γ ⊢[N, 100 * y + 2100] sameLabel (record y (c + 1) .here) (record y c .right) := by
  induction y generalizing c with
  | zero =>
    have bottom c := (hΓ.bottom (x := siteAt 0 c) (Nat.zero_min H) (named 0 hy c)).lift (c := N)
    exact ⟨(bottom c).left.mono, ((bottom (c + 1)).right.left.label_trans (bottom c).right.right.label_symm).mono⟩
  | succ y ih =>
    replace ih := ih (by omega)
    have below := named y (by omega)
    have up c := (hΓ.up (below c) (named _ hy c)).mp (hΓ.routed (below c) (ih c).1 (by omega))
    have side := ((hΓ.side (below c) (below (c + 1))).mp (hΓ.routed (below c) (ih c).1 le_rfl)).mp
      ((ih (c + 1)).1.and (ih c).2)
    exact ⟨up_siteAt y c ▸ (up c).left.mono,
      (((up (c + 1)).right.left.label_trans side).label_trans (up c).right.right.label_symm).mono⟩

/-- **The constraints are refuted** at the cost of a constant number of passes for each hash table. -/
theorem Knows.refutation (columns : width ≤ breadth) (rows : H ≤ breadth)
    (rule : rowsSize width H (tableColumn w) + 2 ≤ ruleSize) : Γ ⊢[N, 100 * H + 3000] .const false := by
  have : Short (List.finRange 7) := .of_le (by simp)
  have : Short (List.range width) := ⟨by simpa⟩
  have : Short (List.finRange H) := ⟨by simpa⟩
  have labeling {y} (hy : y ≤ H) := hΓ.labeling named hy
  have entries := all_intro (l := List.finRange 7) fun t =>
    (hΓ.top_entry (named H le_rfl _) (min_self H) (topWord_table t rfl)).mp (labeling le_rfl _).1
  refine (contradiction (d := 100 * H + 2900) (all_intro fun k => ?_)
    ((hΓ.tables fun t => named H le_rfl (tableColumn w t)).mp entries)).mono
  -- Add up bit k of the rows.
  let bit (part : Part) (y : Fin (H + 1)) (c : ZMod width) := record y c .here part k
  have bottom c : Γ ⊢[N, 100 * H + 2200] bit .f 0 c ⇔ .const false :=
    ((hΓ.bottom (x := siteAt 0 c) (Nat.zero_min H) (named 0 H.zero_le c)).right.left.label_bit .f k).lift.mono
  have step (y : Fin H) c : Γ ⊢[N, 100 * H + 2194]
      bit .f y.succ c ⇔ plus (plus (bit .f y.castSucc c) (bit .g y.castSucc c)) (bit .g y.castSucc (c + 1)) := by
    have own part := refl (Γ := Γ) (c := N) (named y y.isLt.le c .here part k)
    have below := named y y.isLt.le c
    have up := (hΓ.up below (named (y + 1) y.isLt c)).mp (hΓ.routed below (labeling y.isLt.le c).1 (by omega))
    have sum := (hΓ.sum below).mp (labeling y.isLt.le c).1
    exact (((up.right.left.label_bit .f k).trans (sum.bit k)).trans
      (plus_congr (d := 100 * y + 2108) (plus_congr (own .f) (own .g)).mono
        ((labeling y.isLt.le c).2.label_bit .g k).symm)).mono
  have top (c : ZMod width) : Γ ⊢[N, 100 * H + 2200]
      if ∃ t, c = tableColumn w t then .const true else bit .f (.last H) c ⇔ .const false := by
    split_ifs with table
    · exact scheme (.const true) [] (by simp)
    · exact (((hΓ.top_zero (x := siteAt H c) (named H le_rfl c) (min_self H) (topWord_zero table)).mp
        (labeling le_rfl c).1).bit k).mono
  refine (rule₃ (isAxiom_rowsAddUp tableColumn_injective (bit .f) (bit .g)) rule (all_intro fun c : ℕ => bottom c)
    (all_intro fun y => all_intro fun c : ℕ => step y c) (all_intro fun c : ℕ => top c) ?_).mono
  exact (Sized.iff (.sum (List.finRange 7) fun t => named H le_rfl (tableColumn w t) .here .f k) .const).mono (by simp)

end Superquadratic.UpperBounds
