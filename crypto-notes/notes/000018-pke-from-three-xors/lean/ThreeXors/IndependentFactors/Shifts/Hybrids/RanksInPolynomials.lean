import ThreeXors.IndependentFactors.Shifts.Hybrids.OrderOfHybrids
import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.OccurringSymbols

/-! # Which vertices the gadgets of a batch read

This is Lemma 27.11(e), with similar bounds for the sharings. Counted from the start of a pass, the planted roots have
rank 0, the roots that hide the first factors of shares rank 1, the symbols of the sharings rank 2, the normal form rank
3, and the renamings the ranks from 4 on. Selected roots rank higher. A lemma whose name ends in `mem_rank` says that a
polynomial reads only vertices of at least a given rank. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

/-- The symbols of a sharing are valid roots. -/
theorem Engine.isRoot_shr (S : Engine) (u : S.In) (ty) (y : S.Tgs u.1) (i) : S.IsRoot (.shr u.1.1 ty y.1 i) :=
  Ledger.IsBase.isRoot ⟨u.1.2, u.2, y.2⟩

/-- Batches at the inputs have level 0. -/
theorem Engine.level_eq_zero {S : Engine} (u : S.In) : u.1.1.level = 0 := by
  have := u.1.2.stage
  rwa [u.2] at this

namespace Whole
variable {S : Whole} (c : S.Vec)

/-- A pass has enough ranks for all lengths of its strings and for its other gadgets. -/
theorem m_add_le_passWidth {i : ℕ} (hi : i ≤ S.R) : S.m i + 5 ≤ S.passWidth :=
  Nat.add_le_add_right (le_sup (f := S.m) (mem_range.2 (Nat.lt_succ_of_le hi))) 5

/-- A pass ends `passWidth` ranks after its start. -/
theorem start_add_passWidth (e : ℕ) {i : ℕ} (hi : i ≤ S.R) :
    S.start e i + S.passWidth = e * S.levelWidth + (S.R + 1 - i) * S.passWidth := by
  rw [start, Nat.succ_sub hi, Nat.succ_mul, add_assoc]

theorem start_zero_le_top (i : ℕ) : S.start 0 i ≤ S.top := by
  have : (S.R - i) * S.passWidth ≤ (S.R + 1) * S.passWidth := Nat.mul_le_mul_right _ (by omega)
  have : S.levelWidth ≤ S.top := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  unfold start levelWidth at *
  omega

/-- The variable of a vertex has the rank of its root. -/
theorem sym_mem_rank {n : ℕ} {ν : Node S.toSetting} (h : n ≤ S.rootRank c ν.1) :
    S.sym ν ∈ supported S.Tb {ν : S.F.Node | n ≤ S.rootRank c ν.1.1} := by
  unfold Ledger.sym
  split_ifs
  exacts [X_mem_supported.2 h, zero_mem _]

/-- Expanding a vertex into its descendants keeps its rank. -/
theorem ex_mem_rank {n : ℕ} {ν : Node S.toSetting} (h : n ≤ S.rootRank c ν.1) (d : ℕ) :
    S.ex ν d ∈ supported S.Tb {ν : S.F.Node | n ≤ S.rootRank c ν.1.1} := by
  unfold Ledger.ex
  split_ifs
  · refine supported_mono (fun ν' e => ?_) (S.F.expand_mem_supported _ d)
    rwa [Set.mem_ofPred, e.1]
  · exact zero_mem _

variable (u : S.Us)

/-- The open vertices of a batch rank above its pass. -/
theorem le_rootRank_cell (j) (κ : S.Cells u j) :
    S.start u.1.level u.1.pass + S.passWidth ≤ S.rootRank c κ.1.1 := by
  obtain ⟨d, e⟩ := κ.2
  rw [start_add_passWidth _ u.2.pass]
  exact S.le_rootRank c u.2.stage (by simpa only [d.2.2] using (d.2.1.node _ (List.mem_of_getElem? e)).2.1)

/-- The ranks of the vertices that a renaming reads up to strings of length `n`. Shorter strings have higher ranks, so
each post reads only roots above those that hide it. -/
theorem line_subset_rank (j κ n) : (S.ren u j).Line κ n ⊆
    {ν | S.start u.1.level u.1.pass + (S.passWidth - 1 - n) ≤ S.rootRank c ν.1.1} := by
  rintro _ ⟨_, rfl | ⟨st, k, le, rfl⟩⟩
  · exact le_trans (by omega) (le_rootRank_cell c u j κ)
  · exact Nat.add_le_add_left (Nat.sub_le_sub_left le _) _

/-- All vertices of a renaming rank above the roots of the normal form. -/
theorem line_subset_above_normal_form (j κ) : (S.ren u j).Line κ (S.m u.1.pass) ⊆
    {ν | S.start u.1.level u.1.pass + 4 ≤ S.rootRank c ν.1.1} := by
  refine fun _ h => Nat.le_trans ?_ (line_subset_rank c u j κ _ h)
  have := m_add_le_passWidth u.2.pass
  omega

/-- The vertices under the roots of the normal form rank above the sharings. -/
theorem pads_subset_rank (y) : (S.norm u).Pads y ⊆ {ν | S.start u.1.level u.1.pass + 3 ≤ S.rootRank c ν.1.1} := by
  rintro _ ⟨k, _, -, rfl⟩
  exact (congrArg (fun u : Use S.toSetting => S.start u.level u.pass + 3) k.1.1.2.2).ge

/-- Lemma 27.11(e): the left factors of the normal form read only vertices that rank above the sharings. -/
theorem left_mem_rank (y ty) : (S.norm u).left y ty ∈
    supported S.Tb {ν : S.F.Node | S.start u.1.level u.1.pass + 3 ≤ S.rootRank c ν.1.1} := by
  refine supported_mono (Set.union_subset (pads_subset_rank c u y) ?_) (Forest.Norm.left_mem_supported y ty)
  exact fun _ ⟨_, j, _, _, h⟩ => Nat.le_of_succ_le (line_subset_above_normal_form c u j _ h)

/-- The same for the right factors. -/
theorem right_mem_rank (y ty) : (S.norm u).right y ty ∈
    supported S.Tb {ν : S.F.Node | S.start u.1.level u.1.pass + 3 ≤ S.rootRank c ν.1.1} :=
  supported_mono (pads_subset_rank c u y) (Forest.Norm.right_mem_supported y ty)

/-- A polynomial in the symbols of a sharing reads no vertex below the rank of the sharing. -/
theorem put_mem_rank (u : S.In) (ty y p) : Print.put u ty y p ∈
    supported S.Tb {ν : S.F.Node | S.start 0 u.1.1.pass + 2 ≤ S.rootRank c ν.1.1} :=
  aeval_mem_supported_of_forall (fun _ => sym_mem_rank c (by rw [← Engine.level_eq_zero u]; exact le_rfl)) p

/-- At the inputs, what is posted under the planted roots of side `e` reads only the trees that hide the shares of that
side. -/
theorem inOut_mem_rank (b : S.Snd) (u : S.In) (ty e a y) {n : ℕ}
    (h : ∀ x ∈ S.cpSet u e, n ≤ S.rootRank c (S.cpNode u y x).1.1) :
    Engine.inOut b u ty e a y ∈ supported S.Tb {ν : S.F.Node | n ≤ S.rootRank c ν.1.1} := by
  cases a
  exacts [Forest.openLeft_mem_supported (fun x hx _ => h x hx) (fun _ _ => C_mem_supported _) ty,
    Forest.openRight_mem_supported (fun x hx _ => h x hx) ty]

end Whole

end Pke.IndependentFactors.Shift
