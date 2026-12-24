import ShiftConjugacy.Equivalences
/-!
# Paths, components and blocks

The vocabulary of Section 13. A matrix is read as a graph with an edge wherever it has a non-zero entry. Restriction to
a component is taking a block, and it respects products because a path that leaves a component does not come back.
-/
namespace ShiftConjugacy.Components
open Matrix Finset
variable {ι κ μ ι' κ' : Type}

/-! ## Entries of products -/

section
variable [Fintype κ] {M : Matrix ι κ ℤ} {N : Matrix κ μ ℤ} {i : ι} {j : κ} {k : μ}

theorem exists_middle (h : (M * N) i k ≠ 0) : ∃ j, M i j ≠ 0 ∧ N j k ≠ 0 :=
  let ⟨j, _, h⟩ := exists_ne_zero_of_sum_ne_zero h; ⟨j, mul_ne_zero_iff.1 h⟩

theorem mul_entry_ne_zero (hM : Nonneg M) (hN : Nonneg N) (h : M i j ≠ 0) (h' : N j k ≠ 0) : (M * N) i k ≠ 0 :=
  ((mul_pos ((hM i j).lt_of_ne' h) ((hN j k).lt_of_ne' h')).trans_le (hM.le_mul hN i j k)).ne'

end

/-! ## Blocks -/

/-- The rows `K` and the columns `L` of a matrix. -/
def block (K : Finset ι) (L : Finset κ) (M : Matrix ι κ ℤ) : Matrix K L ℤ := M.submatrix Subtype.val Subtype.val

@[simp] theorem block_apply (K : Finset ι) (L : Finset κ) (M : Matrix ι κ ℤ) (i : K) (j : L) :
    block K L M i j = M i j := rfl

theorem nonneg_block {M : Matrix ι κ ℤ} (h : Nonneg M) {K : Finset ι} {L : Finset κ} : Nonneg (block K L M) :=
  fun _ _ => h _ _

/-- Blocks multiply, if every path of two edges from `K` to `K''` passes through `K'`. -/
theorem block_mul [Fintype κ] {K : Finset ι} (K' : Finset κ) {K'' : Finset μ} {M : Matrix ι κ ℤ} {N : Matrix κ μ ℤ}
    (h : ∀ i ∈ K, ∀ k ∈ K'', ∀ j, M i j ≠ 0 → N j k ≠ 0 → j ∈ K') :
    block K K' M * block K' K'' N = block K K'' (M * N) := by
  ext i k
  refine (sum_coe_sort K' fun j => M i j * N j k).trans (sum_subset (subset_univ _) fun j _ hj => ?_)
  by_contra hne
  exact hj (h i i.2 k k.2 j (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne))

/-! ## Components -/

variable {A : Matrix ι ι ℤ} {i j k v : ι} {m n : ℕ} {K : Finset ι}

/-- There is a path, possibly empty, from one vertex to the other. -/
def Reaches (A : Matrix ι ι ℤ) : ι → ι → Prop := Relation.ReflTransGen fun i j => A i j ≠ 0

theorem Reaches.refl : Reaches A i i := Relation.ReflTransGen.refl

theorem Reaches.edge (h : A i j ≠ 0) : Reaches A i j := Relation.ReflTransGen.single h

theorem Reaches.trans (h : Reaches A i j) (h' : Reaches A j k) : Reaches A i k := Relation.ReflTransGen.trans h h'

variable [Fintype ι]

open Classical in
/-- The strongly connected component of `v`. -/
noncomputable def component (A : Matrix ι ι ℤ) (v : ι) : Finset ι := univ.filter fun i => Reaches A v i ∧ Reaches A i v

theorem mem_component : i ∈ component A v ↔ Reaches A v i ∧ Reaches A i v := by simp [component]

theorem self_mem_component : v ∈ component A v := mem_component.2 ⟨.refl, .refl⟩

theorem reaches_of_mem (h : i ∈ component A v) : Reaches A v i := (mem_component.1 h).1

theorem returns_of_mem (h : i ∈ component A v) : Reaches A i v := (mem_component.1 h).2

theorem component_eq (h : i ∈ component A v) : component A i = component A v := by
  ext j
  simp only [mem_component] at h ⊢
  exact ⟨fun g => ⟨h.1.trans g.1, g.2.trans h.2⟩, fun g => ⟨h.2.trans g.1, g.2.trans h.1⟩⟩

/-- A path that leaves a component does not come back. -/
theorem mem_component_of_between (hi : i ∈ component A v) (hk : k ∈ component A v) (h : Reaches A i j)
    (h' : Reaches A j k) : j ∈ component A v :=
  mem_component.2 ⟨(reaches_of_mem hi).trans h, h'.trans (returns_of_mem hk)⟩

/-! ## Paths and powers -/

variable [DecidableEq ι]

/-- Paths can be joined. -/
theorem pow_add_ne_zero (hA : Nonneg A) (h : (A ^ m) i j ≠ 0) (h' : (A ^ n) j k ≠ 0) : (A ^ (m + n)) i k ≠ 0 := by
  rw [pow_add]; exact mul_entry_ne_zero (hA.pow m) (hA.pow n) h h'

theorem pow_zero_ne_zero (A : Matrix ι ι ℤ) (v : ι) : (A ^ 0) v v ≠ 0 := by simp

/-- A closed path can be repeated. -/
theorem pow_mul_ne_zero (hA : Nonneg A) (h : (A ^ m) v v ≠ 0) (n : ℕ) : (A ^ (m * n)) v v ≠ 0 := by
  induction n with
  | zero => exact pow_zero_ne_zero A v
  | succ n ih => exact pow_add_ne_zero hA ih h

theorem loop_pow_ne_zero (hA : Nonneg A) (h : A v v ≠ 0) (n : ℕ) : (A ^ n) v v ≠ 0 := by
  simpa only [one_mul] using pow_mul_ne_zero (m := 1) hA (by rwa [pow_one]) n

theorem Reaches.of_pow (h : (A ^ n) i j ≠ 0) : Reaches A i j := by
  induction n generalizing j with
  | zero =>
    obtain rfl : i = j := by simpa [Matrix.one_apply] using h
    exact .refl
  | succ n ih =>
    obtain ⟨x, h, h'⟩ := exists_middle (pow_succ A n ▸ h)
    exact (ih h).trans (.edge h')

theorem Reaches.exists_pow (h : Reaches A i j) (hA : Nonneg A) : ∃ n, (A ^ n) i j ≠ 0 := by
  induction h with
  | refl => exact ⟨0, pow_zero_ne_zero A i⟩
  | tail _ h ih =>
    obtain ⟨n, ih⟩ := ih
    exact ⟨n + 1, pow_add_ne_zero hA ih (by rwa [pow_one])⟩

theorem Reaches.of_power (h : Reaches (A ^ n) i j) : Reaches A i j :=
  Relation.reflTransGen_closed (fun _ _ => Reaches.of_pow) i j h

/-- `v` lies on a cycle, so that its component is what the paper calls an irreducible component. -/
def OnCycle (A : Matrix ι ι ℤ) (v : ι) : Prop := ∃ n, 0 < n ∧ (A ^ n) v v ≠ 0

theorem OnCycle.of_return (hA : Nonneg A) (hn : 0 < n) (h : (A ^ n) v i ≠ 0) (back : Reaches A i v) : OnCycle A v :=
  let ⟨m, back⟩ := back.exists_pow hA; ⟨n + m, by omega, pow_add_ne_zero hA h back⟩

theorem block_pow (h : ∀ i ∈ K, ∀ k ∈ K, ∀ j, Reaches A i j → Reaches A j k → j ∈ K) (n : ℕ) :
    block K K A ^ n = block K K (A ^ n) := by
  induction n with
  | zero => ext i j; simp [Matrix.one_apply]
  | succ n ih => rw [pow_succ, pow_succ, ih, block_mul K fun i hi k hk j g g' => h i hi k hk j (.of_pow g) (.edge g')]

theorem component_pow (A : Matrix ι ι ℤ) (v : ι) (n : ℕ) :
    block (component A v) (component A v) A ^ n = block (component A v) (component A v) (A ^ n) :=
  block_pow (fun _ hi _ hk _ => mem_component_of_between hi hk) n

/-! ## Renaming the vertices -/

variable [Fintype κ] [DecidableEq κ] [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
variable {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ} {S : Matrix κ ι ℤ} {l : ℕ}

theorem rename_pow (A : Matrix ι ι ℤ) (e : ι' ≃ ι) (n : ℕ) : A.submatrix e e ^ n = (A ^ n).submatrix e e :=
  (map_pow (reindexRingEquiv ℤ e.symm) A n).symm

theorem rename_equivalence (h : IsShiftEquivalence A B R S l) (e : ι' ≃ ι) (e' : κ' ≃ κ) :
    IsShiftEquivalence (A.submatrix e e) (B.submatrix e' e') (R.submatrix e e') (S.submatrix e' e) l := by
  constructor <;> simp only [submatrix_mul_equiv, rename_pow, h.AR, h.BS, h.RS, h.SR]

theorem rename_steps (h : PositiveSteps A B R) (e : ι' ≃ ι) (e' : κ' ≃ κ) :
    PositiveSteps (A.submatrix e e) (B.submatrix e' e') (R.submatrix e e') := by
  induction h generalizing ι' κ' with
  | step S hR hS hA hB =>
    exact .step (S.submatrix e' e) (fun _ _ => hR _ _) (fun _ _ => hS _ _) (by rw [submatrix_mul_equiv, hA])
      (by rw [submatrix_mul_equiv, hB])
  | trans _ _ ih ih' => simpa only [submatrix_mul_equiv] using Steps.trans (ih e (.refl _)) (ih' (.refl _) e')

theorem realizable_rename (e : ι' ≃ ι) (e' : κ' ≃ κ) :
    RealizableBySteps (A.submatrix e e) (B.submatrix e' e') (R.submatrix e e') ↔ RealizableBySteps A B R := by
  refine exists_congr fun n => ?_
  rw [rename_pow, submatrix_mul_equiv]
  exact ⟨fun h => by simpa using rename_steps h e.symm e'.symm, fun h => rename_steps h e e'⟩

/-! ## Shift equivalence in Williams' sense -/

/-- A shift equivalence of lag `l` in which all four matrices are non-negative. -/
structure NonnegEquivalence (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) (l : ℕ) : Prop
    extends IsShiftEquivalence A B R S l where
  nonneg_A : Nonneg A
  nonneg_B : Nonneg B
  nonneg_R : Nonneg R
  nonneg_S : Nonneg S

namespace NonnegEquivalence
variable (h : NonnegEquivalence A B R S l)
include h

theorem symm : NonnegEquivalence B A S R l :=
  ⟨h.toIsShiftEquivalence.symm, h.nonneg_B, h.nonneg_A, h.nonneg_S, h.nonneg_R⟩

theorem trans [Fintype μ] [DecidableEq μ] {C : Matrix μ μ ℤ} {R' : Matrix κ μ ℤ} {S' : Matrix μ κ ℤ} {l' : ℕ}
    (h' : NonnegEquivalence B C R' S' l') : NonnegEquivalence A C (R * R') (S' * S) (l + l') :=
  ⟨h.toIsShiftEquivalence.trans h'.toIsShiftEquivalence, h.nonneg_A, h'.nonneg_B, h.nonneg_R.mul h'.nonneg_R,
    h'.nonneg_S.mul h.nonneg_S⟩

theorem delay (a b : ℕ) : NonnegEquivalence A B (A ^ a * R) (B ^ b * S) (a + b + l) :=
  ⟨h.toIsShiftEquivalence.delay a b, h.nonneg_A, h.nonneg_B, (h.nonneg_A.pow a).mul h.nonneg_R,
    (h.nonneg_B.pow b).mul h.nonneg_S⟩

theorem rename (e : ι' ≃ ι) (e' : κ' ≃ κ) :
    NonnegEquivalence (A.submatrix e e) (B.submatrix e' e') (R.submatrix e e') (S.submatrix e' e) l :=
  ⟨rename_equivalence h.toIsShiftEquivalence e e', fun _ _ => h.nonneg_A _ _, fun _ _ => h.nonneg_B _ _,
    fun _ _ => h.nonneg_R _ _, fun _ _ => h.nonneg_S _ _⟩

end NonnegEquivalence

end ShiftConjugacy.Components
