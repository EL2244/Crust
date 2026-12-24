import ConcreteGap.Extraction.Code.Sliced

/-!
# Counting the exposed bits

The number of bits that a change exposes is the sum, over the degrees, of the ranks of some small matrices. These are
linear in the change, so the kernel can find the ranks for all sums of a few given changes at once.
-/

noncomputable section
namespace ConcreteGap.BaseCode
open Complexity Finset Code Sliced

/-- The sums of linear forms, on truth tables. -/
def withXors : List (ℕ × ℕ) → ℕ → (ℕ → ℕ) → ℕ → ℕ
  | [], _, y => y
  | (a, b) :: rest, n, y => withXors rest (n + 1) fun i => bif i.beq n then y a ^^^ y b else y i

variable (K : BaseCode)

/-- The truth table of a linear form. -/
def formTable : ℕ → ℕ := withXors K.sums K.r fun i => if i < K.r then coordinateTable K.r i else 0

/-- The truth table of a product of linear forms. -/
def productTable : List Leaf → ℕ
  | [] => 1 <<< 2 ^ K.r - 1
  | (a, _) :: c => K.formTable a &&& productTable c

/-- The truth table of `tilt`. -/
def tiltTable (e : ℕ → F2) : List Leaf → ℕ
  | [] => 0
  | (a, i) :: c => (K.formTable a &&& tiltTable e c) ^^^ if e i = 0 then 0 else K.productTable c

theorem table_form (a : ℕ) : table (K.form a) = K.formTable a := by
  have sums (l : List (ℕ × ℕ)) (n : ℕ) (y : ℕ → Word K.r) (t : ℕ → ℕ) (same : ∀ a, table (y a) = t a) :
      table (fun z => withSums l n (y · z) a) = withXors l n t a := by
    induction l generalizing n y t with
    | nil => exact same a
    | cons p l ih =>
      refine ih (n + 1) (fun i z => if i = n then y p.1 z + y p.2 z else y i z) _ fun i => ?_
      simp only [cond_eq_ite, Nat.beq_eq, ← same]
      split_ifs
      exacts [table_add _ _, rfl]
  refine sums _ _ (fun i z => if i < K.r then pad z i else 0) _ fun i => ?_
  split_ifs with h
  · simpa only [pad_of_lt _ h] using table_coordinate ⟨i, h⟩
  · exact table_add.zero

theorem table_product (c : List Leaf) : table (product K.form 0 c) = K.productTable c := by
  induction c with
  | nil => exact table_one
  | cons p c ih => simp [Code.product, productTable, table_mul, table_form, ih]

theorem table_tilt (e : ℕ → F2) (c : List Leaf) : table (tilt K.form e c) = K.tiltTable e c := by
  induction c with
  | nil => exact table_add.zero
  | cons p c ih =>
    rcases F2.eq_zero_or_one (e p.2) with h | h <;> simp [tilt, tiltTable, h, table_add _ _, table_mul, table_form, table_product, ih]

variable (D : ℕ) (free : List ℕ)

/-- The leading term of a wire of degree `d`. -/
def leadVector (d : ℕ) (w : Wire) : ℕ := leadingPart K.r d (K.productTable w.outside)

/-- The wires of degree `d` that are not free. -/
def fixedWires (d : ℕ) : List Wire := K.wires.filter fun w => w.level = d ∧ w.index ∉ free

/-- A basis for their leading terms. -/
def levelBasis (d : ℕ) : List ℕ := basis ((K.fixedWires free d).map (K.leadVector d))

/-- The wires of the top degree `D`. -/
def topWires : List Wire := K.wires.filter (·.level = D)

/-- The wires that a change in the top degree may expose in the degree `d`. -/
def probes (d : ℕ) : List Wire :=
  K.wires.filter fun w => w.level = d + 1 ∧ ∀ p ∈ w.outside, p.2 ∈ (K.topWires D).map Wire.index

/-- How a wire shows up in the degree `d` under the change `e`, modulo what other wires can cancel. -/
def exposed (d : ℕ) (w : Wire) (e : ℕ → F2) : ℕ := eliminate (K.levelBasis free d) (leadingPart K.r d (K.tiltTable e w.outside))

/-- Some digits of a vector. -/
def digitsAt (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: rest => Nat.bit (v.testBit c) (digitsAt v rest)

variable (changes : List (ℕ → F2))

/-- The digits that the given changes can affect. -/
def spare (d : ℕ) : List ℕ := (List.range (2 ^ K.r)).filter <| Nat.testBit <|
  changes.foldr (fun e v => (K.probes D d).foldr (fun w v => K.exposed free d w e ||| v) 0 ||| v) 0

/-- The number of bits that the change `e` exposes in the given degrees. -/
def exposedBits (e : ℕ → F2) (degrees : List ℕ) : ℕ := List.sum <| degrees.map fun d =>
  (basis ((K.probes D d).map fun w => digitsAt (K.exposed free d w e) (K.spare D free changes d))).length

/-- For each sum of changes, two to the number of probes that it does not expose. -/
def weights : (degrees : List ℕ) → List ℕ
  | [] => [2 ^ 2 ^ changes.length - 1]
  | d :: rest => doubleAtZeros (weights rest) <| echelon <| (K.probes D d).map fun w =>
    (K.spare D free changes d).map fun c => parities (changes.map fun e => (K.exposed free d w e).testBit c)

theorem leadVector_eq (d : ℕ) : K.leadVector d = fun w => leadingPart K.r d (table (K.lead w)) :=
  funext fun w => by rw [lead, table_product, leadVector]

theorem exposed_add (d : ℕ) (w : Wire) (e e' : ℕ → F2) :
    K.exposed free d w (e + e') = K.exposed free d w e ^^^ K.exposed free d w e' := by
  simp only [exposed, ← table_tilt, tilt_add]
  exact ((isLinear_leadingPart K.r d).modulo _) _ _

theorem digitsAt_xor (v v' : ℕ) (l : List ℕ) : digitsAt (v ^^^ v') l = digitsAt v l ^^^ digitsAt v' l := by
  induction l with
  | nil => exact (Nat.xor_self 0).symm
  | cons c l ih => rw [digitsAt, digitsAt, digitsAt, ih, Nat.xor_bit, Nat.testBit_xor]

theorem lane_weights {u : ℕ} (lt : u < 2 ^ changes.length) (degrees : List ℕ) :
    lane u (K.weights D free changes degrees) * 2 ^ K.exposedBits D free changes (subsetSum changes u) degrees =
      2 ^ (degrees.map fun d => (K.probes D d).length).sum := by
  have probe (d w) (l : List ℕ) : lane u (l.map fun c => parities (changes.map fun e => (K.exposed free d w e).testBit c)) =
      digitsAt (K.exposed free d w (subsetSum changes u)) l := by
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.map_cons, lane, ih, testBit_parities (fun e e' => by rw [exposed_add, Nat.testBit_xor]) lt, digitsAt]
  induction degrees with
  | nil => simp [weights, exposedBits, lane, lt, Nat.bit_val]
  | cons d rest ih =>
    have step := lane_doubleAtZeros_echelon u (K.weights D free changes rest) <| (K.probes D d).map fun w =>
      (K.spare D free changes d).map fun c => parities (changes.map fun e => (K.exposed free d w e).testBit c)
    simp only [List.map_map, Function.comp_def, probe, List.length_map] at step
    rw [weights, exposedBits, List.map_cons, List.sum_cons, pow_add, ← mul_assoc, step, mul_assoc, ← exposedBits, ih,
      List.map_cons, List.sum_cons, pow_add]

theorem exists_exposed (e : ℕ → F2) : ∃ R ⊆ K.wires.toFinset, #R = K.exposedBits D free changes e (List.range D) ∧
    ∀ e', (∀ i ∈ (K.topWires D).map Wire.index, e' i = e i) → K.Exposes free e' R := by
  have reduced (d) := (isLinear_leadingPart K.r d).modulo (K.levelBasis free d)
  have linear (d) : IsLinear fun f : Word K.r =>
      digitsAt (eliminate (K.levelBasis free d) (leadingPart K.r d (table f))) (K.spare D free changes d) :=
    fun f g => (congrArg (digitsAt · _) (reduced d f g)).trans (digitsAt_xor _ _ _)
  choose R subset size independent using fun d => (linear d).exists_independent (fun w => tilt K.form e w.outside) (K.probes D d)
  have member {d w} (mem : w ∈ R d) : w ∈ K.wires ∧ w.level = d + 1 ∧ ∀ p ∈ w.outside, p.2 ∈ (K.topWires D).map Wire.index :=
    (List.mem_filter.1 (List.mem_toFinset.1 (subset d mem))).imp_right of_decide_eq_true
  refine ⟨(range D).biUnion R, biUnion_subset.2 fun d _ w mem => List.mem_toFinset.2 (member mem).1, ?_, fun e' same d => ?_⟩
  · rw [card_biUnion fun d _ d' _ ne => disjoint_left.2 fun w mem mem' => ne (by
      have := (member mem).2.1; have := (member mem').2.1; omega)]
    simp only [size, table_tilt]
    rfl
  refine ⟨_, (below_le_kernel K.r d).trans ((isLinear_leadingPart K.r d).kernel_le_modulo (K.levelBasis free d)),
    fun w mem fixed => eliminate_basis (List.mem_map.2 ⟨w, List.mem_filter.2 ⟨List.mem_toFinset.1 mem, decide_eq_true fixed⟩,
      congrFun (K.leadVector_eq d) w⟩), ?_⟩
  have level : {w ∈ (range D).biUnion R | w.level - 1 = d} = if d < D then R d else ∅ := by
    ext w
    have (d) (mem : w ∈ R d) := (member mem).2.1
    split_ifs <;> simp only [mem_filter, mem_biUnion, mem_range, notMem_empty] <;> grind
  rw [level]
  split_ifs
  · refine independent_iff.2 fun c relation => independent_iff.1 (independent d) c ((linear d).mem_kernel.2 ?_)
    rw [sum_congr rfl fun w mem => congrArg (c w • ·) (tilt_congr K.form fun p hp => (same _ ((member mem).2.2 p hp)).symm),
      (reduced d).mem_kernel.1 relation]
    simpa using digitsAt_xor 0 0 _
  · simp [Independent]

end ConcreteGap.BaseCode
