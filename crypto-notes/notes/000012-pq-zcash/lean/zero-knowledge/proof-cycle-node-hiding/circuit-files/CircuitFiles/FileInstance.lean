import CircuitFiles.Hiding
/-! A toy circuit file that passes okFile, with two valid tables for one statement. -/
namespace NodeHiding.Files.Small
open TowerField RecursiveVerifier RecursiveVerifier.ProductDecider CompiledCircuits

/-- a matrix of two rows with one entry 1 each, at the columns x and y -/
def mat (x y : ℕ) : List ℕ := [2, 2, 1, 2, 16384 + x, 1, 0, 0, 16384 + y, 1, 0, 0]
def words : List ℕ := [0, 64, 0, 0, 0, 4096, 0, 0] ++ List.replicate 64 0 ++ mat 10 0 ++ mat 11 169 ++ mat 169 3
def enc (x : ℕ) : List UInt8 := [.ofNat x, .ofNat (x / 256), 0, 0, 0, 0, 0, 0]
/-- the products w₁₀ w₁₁ = w₁₆₉ and w₀ w₁₆₉ = w₃ -/
def file : ByteArray := ⟨(words.flatMap enc).toArray⟩
def G (q r : ℕ) : Lc := (([[10, 0], [11, 169], [169, 3]].getD q [])[r]?.map (·, kT 1)).toList
/-- No slot: words 0 to 2 hold the value of the table at the empty point, and word 3 is solved from the second product. -/
def plan : Plan where
  n := 0
  pi _ := []
  ch _ := []
  e0 _ := []
  e1 _ := []
  u _ := []
  t _ := []
  v := [0, 1, 2]
  s := []
  κ := []
  k := []
  salt := []
  a := []
  y := []
  d := []
  st := List.range' 169 10
  acc := [0, 1, 2, 3]
  br := 179
  final := ⟨[], []⟩
  claim := ⟨[], []⟩
  weight := ⟨[], []⟩
  steps := #[.elt [0, 1, 2] .val, .solve (row G 0 1) [3], .block 0 0]
  tms := #[1, 1, 1, 2]
  masks := #[]
  fills := #[⟨[], [], [0, 1, 2, 3], [], #[], #[], #[]⟩]
  bstep _ := 2
  mode _ := (0, 0, 0)
  place _ := (0, 1)

def O : Array ℕ := (List.range' 8 33 2 ++ [84, 96] ++ List.range' 108 30 2).toArray
theorem size_file : file.size = 864 := by decide +kernel
theorem byte_enc : ∀ (l : List ℕ) i, ∀ j < 8, (l.flatMap enc)[8 * i + j]! = (enc (l.getD i 0))[j]!
  | [], i, j, h => by interval_cases j <;> simp [enc] <;> rfl
  | x :: l, 0, j, h => by interval_cases j <;> rfl
  | x :: l, i + 1, j, h => by
    rw [show 8 * (i + 1) + j = 8 * i + j + 8 by ring, List.getD_cons_succ, ← byte_enc l i j h]; simp [enc]
theorem wd_file (i) : wd file i = words.getD i 0 := by
  by_cases h : i < 108
  · have b : ∀ j < 8, file.get! (8 * i + j) = (enc (words.getD i 0))[j]! := fun j l => by
      rw [← byte_enc _ i j l]; exact List.getElem!_toArray
    have z := b 0 (by omega)
    simp only [wd, size_file, le, add_assoc, Nat.reduceAdd, Nat.reduceDiv, if_pos h, Nat.reduceLT, b, ← add_zero (8 * i) ▸ z]
    clear b z; revert i; decide +kernel
  · rw [wd, size_file, if_neg (by omega), List.getD_eq_default _ _ (not_lt.1 h)]
theorem offs_file : offs file = O := by simp only [offs, wd_file]; decide +kernel
theorem counts : wd file 1 = 64 ∧ wd file 4 = 0 ∧ ∀ q < 32, wd file O[q]! = 0 ∧ wd file O[32 + q]! ≤ 2 ∧
    ∀ r < 2, matC file O 1 q r = G q r ∧ stored file O q r = (G q r).map fun e => (e.1 + 16384, e.2) := by
  simp only [matC, rowC, stored, wd_file, size_file]; decide +kernel
theorem G_high {q r} (h : 3 ≤ q ∨ 2 ≤ r) : G q r = [] := by
  rcases q with _ | _ | _ | q <;> rcases r with _ | _ | r <;> first | rfl | omega
theorem Gm_file : Gm file = G := funext fun q => funext fun r => by
  obtain ⟨-, a, c⟩ := counts
  rw [Gm, offs_file, a]
  split
  · obtain ⟨x, y, z⟩ := c q ‹_›
    by_cases h : r < 2
    · exact (z r h).1
    · rw [G_high (by omega), matC]; simp only [x, zero_mul]; rw [if_neg (by omega), if_neg (by omega)]
  · exact (G_high (by omega)).symm
theorem kr_empty : kr .empty = fun _ _ => [] := funext fun q => funext fun r => by
  have : ∀ i, LedgerRules.BackendDecider.kw .empty i = 0 := fun i => by
    simp [LedgerRules.BackendDecider.kw, LedgerRules.BackendDecider.w64, LedgerRules.BackendDecider.g8]
  simp [kr, LedgerRules.BackendDecider.kl, this]
theorem rows_ok : plan.rowsOk G = true := by
  have low : ∀ G' ∈ [G, fun _ _ => []], ∀ kind < 3, ∀ r < 2, ((row G' kind r).cols.all (· < 1032192) &&
    (parts (row G' kind r)).all fun k => plan.Free k || plan.solved k || k = plan.final) = true := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; decide +kernel
  refine List.all_eq_true.2 fun kind l => List.all_eq_true.2 fun r _ => ?_
  by_cases h : r < 2
  · exact low G (by simp) kind (List.mem_range.1 l) r h
  · have : row G kind r = row (fun _ _ => []) kind 0 := by simp only [row, fun q => G_high (q := q) (.inr (not_lt.1 h))]
    simp only [this]
    exact low _ (by simp) kind (List.mem_range.1 l) 0 (by omega)
theorem blocks_ok : plan.blocksOk (fun _ _ => []) G = true := by
  refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨?_, by simp⟩, List.all_eq_true.2 fun u _ => ?_⟩
  · simp [plan, Plan.fill, Fill.ok]
  · rcases u with _ | u
    · decide +kernel
    · refine Bool.or_eq_true_iff.2 (.inl (List.all_eq_true.2 fun j _ => decide_eq_true ?_))
      exact dif_neg (show ¬ _ < 4 by omega)
theorem plan_ok : plan.ok (fun _ _ => []) G = true := by
  simp only [Plan.ok, rows_ok, blocks_ok]; decide +kernel

theorem file_ok : okFile .empty file plan = true := by
  obtain ⟨a, b, c⟩ := counts
  have g : ∀ q r, (if q < 32 then matC file (offs file) (2 ^ min (wd file 4) 13) q r else []) = G q r :=
    fun q r => congrFun (congrFun Gm_file q) r
  simp only [okFile, look_tab, g, kr_empty, plan_ok, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq, a, and_true, true_and]
  rw [offs_file]
  intro q h
  obtain ⟨x, y, z⟩ := c q h
  refine ⟨by rw [nrow, x]; omega, fun r _ => ?_⟩
  by_cases l : r < 2
  · exact (z r l).2
  · rw [G_high (by omega), stored]; simp only [x, zero_mul]; rw [if_neg (by omega), if_neg (by omega)]; rfl

/-- the table with the factors a and b -/
noncomputable def tbl (a b : KK) : Tbl := fun c => if c = 168 then 1 else if c = 10 then a else if c = 11 then b else if c = 169 then a * b else 0
theorem tbl_valid (S M a b) : plan.Valid S (kr .empty) (Gm file) M (tbl a b) := by
  rw [Gm_file, kr_empty]
  refine ⟨rfl, fun c h => ?_, fun kind l r _ k m f => ?_, fun _ _ _ _ _ => mul_zero _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · simp only [tbl]; rw [if_neg, if_neg, if_neg, if_neg] <;> omega
  · by_cases e : kind = 0 ∧ r = 1
    · obtain ⟨rfl, rfl⟩ := e
      exact absurd f ((by decide : ∀ k ∈ parts (row G 0 1), ¬ plan.Free k) k m)
    refine parts_iff.mpr ?_ k m
    by_cases e : kind = 0 ∧ r = 0
    · obtain ⟨rfl, rfl⟩ := e
      simp [row, G, Con.Holds, Con.lhs, iF_kT, iK_one, tbl]
    · have : ∀ q, 3 ≤ q → G q r = [] := fun q h => G_high (.inl h)
      obtain rfl | rfl | rfl : kind = 0 ∨ kind = 1 ∨ kind = 2 := by omega
      · simp [row, Con.Holds, Con.lhs, G_high (.inr (show 2 ≤ r by omega))]
      · simp [row, Con.Holds, Con.lhs, this]
      · simp [row, Con.Holds, Con.lhs, this, List.range_succ]

/-- The hypotheses of file_sat and file_wi hold together, for any table 𝖬, with two valid tables that share the statement. -/
theorem file_instance (M) : ∃ S : Setup KK FF, S.x = AdjoinRoot.root fK ∧ okFile .empty file plan = true ∧ ∃ w w', w ≠ w' ∧
    plan.Valid S (kr .empty) (Gm file) M w ∧ plan.Valid S (kr .empty) (Gm file) M w' ∧ plan.st.map w = plan.st.map w' := by
  obtain ⟨S, x⟩ := setup_files
  refine ⟨S, x, file_ok, tbl 0 1, tbl 1 0, fun e => ?_, tbl_valid .., tbl_valid .., by simp [plan, tbl, List.range']⟩
  simpa [tbl] using congrFun e 10
end NodeHiding.Files.Small
