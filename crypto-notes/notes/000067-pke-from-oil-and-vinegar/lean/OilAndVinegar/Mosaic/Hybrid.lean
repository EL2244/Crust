import OilAndVinegar.Background.Samples

/-!
# Replacing the cells in order of grade (Sections 3.2 and 7.3)

Each cell `j` of a square has its own key `f j`, and holds `image j (f j) x + cross f x j` for a common uniform input
`x`. Suppose that one image looks random even if `x` is known, and that the cross terms in a cell depend only on the
keys of higher grade. Then the whole square looks random. The keys of the lowest grade occur in no cross term, so their
images act as one-time pads. Once those cells are uniform, the keys of the next grade occur only in their own images,
and so on.
-/

noncomputable section
namespace OilAndVinegar.Mosaic
open Complexity Cryptography Finset Function

section OneLength
variable {J K X Y : Type}

/-- The cross terms in a cell depend only on the keys of higher grade. -/
def FromHigherGrades (grade : J → ℕ) (cross : (J → K) → X → J → Y) : Prop :=
  ∀ f f' x j, (∀ k, grade j < grade k → f k = f' k) → cross f x j = cross f' x j

variable [DecidableEq J] [AddCommGroup Y] (keys : Law K) (image : J → K → X → Y) (cross : (J → K) → X → J → Y)
  {grade : J → ℕ} {real : Finset J} {j : J}

/-- The square in which only some cells are real, and the others hold a filler. -/
def partlyReal (real : Finset J) (f : J → K) (filler : J → Y) (x : X) : J → Y :=
  fun j => if j ∈ real then image j (f j) x + cross f x j else filler j

/-- The reduction. It is given an input and an alleged image, which it puts in the cell `j`. -/
def withChallenge (real : Finset J) (j : J) (f : J → K) (filler : J → Y) : X × Y → J → Y
  | (x, y) => partlyReal image cross real f (update filler j (y + cross f x j)) x

/-- If no real cell has a lower grade than `j`, then the reduction does not need the key of `j`. -/
theorem withChallenge_image (higher : FromHigherGrades grade cross) (new : j ∉ real)
    (lowest : ∀ k ∈ real, grade j ≤ grade k) (f : J → K) (key : K) (filler : J → Y) (x : X) :
    withChallenge image cross real j f filler (x, image j key x) =
      partlyReal image cross (insert j real) (update f j key) filler x := by
  have unused (k : J) (le : grade j ≤ grade k) : cross (update f j key) x k = cross f x k :=
    higher _ _ x k fun i lt => update_of_ne (by rintro rfl; omega) ..
  funext k
  rcases eq_or_ne k j with rfl | other
  · simp [withChallenge, partlyReal, new, unused]
  · by_cases mem : k ∈ real
    · simp [withChallenge, partlyReal, other, mem, unused k (lowest k mem)]
    · simp [withChallenge, partlyReal, other, mem]

variable [Fintype J] [Finite X] [Nonempty X] [Finite Y]

/-- The hybrid in which the cells outside `real` are uniform. -/
def hybrid (real : Finset J) : Law (J → Y) :=
  (keys.iid J).bind fun f => (unif (J → Y)).bind fun filler => law (partlyReal image cross real f filler)

/-- The output of the reduction. -/
def challenged (real : Finset J) (j : J) (challenge : Law (X × Y)) : Law (J → Y) :=
  (keys.iid J).bind fun f => (unif (J → Y)).bind fun filler => challenge.map (withChallenge image cross real j f filler)

/-- A real image makes the cell `j` real. -/
theorem challenged_image (higher : FromHigherGrades grade cross) (new : j ∉ real)
    (lowest : ∀ k ∈ real, grade j ≤ grade k) :
    challenged keys image cross real j (keys.bind fun key => law fun x => (x, image j key x)) =
      hybrid keys image cross (insert j real) := by
  ext φ
  simp only [challenged, hybrid, Law.ex_bind, Law.ex_map, ex_law, withChallenge_image image cross higher new lowest]
  conv_rhs => rw [Law.iid, Law.ex_pi_update _ j]
  exact Law.ex_congr _ fun f => Law.ex_comm ..

/-- A uniform image is a one-time pad, and leaves the cell `j` uniform. -/
theorem challenged_unif : challenged keys image cross real j (unif (X × Y)) = hybrid keys image cross real := by
  refine Law.bind_congr _ fun f => Law.ext' fun φ => ?_
  simp only [Law.ex_bind, Law.ex_map, ex_law, ex_unif_pair, withChallenge, Law.ex_comm (unif (J → Y)) (unif X)]
  refine Law.ex_congr _ fun x => ?_
  conv_rhs => rw [← ex_unif_comp (law_update (K := fun _ => Y) j), ex_unif_pair]
  exact Law.ex_congr _ fun filler =>
    ex_unif_add (cross f x j) fun y => φ (partlyReal image cross real f (update filler j y) x)

/-- The hybrid argument, at one length. -/
theorem pseudorandom_hybrid [Bits X] [Bits Y] {size cost : ℕ} {ε : ℝ} (higher : FromHigherGrades grade cross)
    (random : ∀ j, Pseudorandom (keys.bind fun key => law fun x => (x, image j key x)) (size + cost) ε)
    (circuit : ∀ real j f filler, HasCirc (withChallenge image cross real j f filler) cost) (real : Finset J) :
    Pseudorandom (hybrid keys image cross real) size (#real * ε) := by
  induction real using Finset.induction_on_min_value grade with
  | empty =>
    have nothing_real (f filler x) : partlyReal image cross ∅ f filler x = filler := funext fun j => ite_eq_right (by simp)
    have uniform : hybrid keys image cross ∅ = unif (J → Y) := by
      ext φ
      simp [hybrid, nothing_real]
    exact (Indist.of_eq uniform).mono le_rfl (by simp)
  | insert j real new lowest ih =>
    have step : hybrid keys image cross (insert j real) ≈[size, ε] hybrid keys image cross real := by
      rw [← challenged_image keys image cross higher new lowest, ← challenged_unif keys image cross (j := j)]
      exact Indist.bind _ fun f => Indist.bind _ fun filler => Indist.map (random j) (circuit real j f filler) le_rfl
    refine (step.trans ih).mono le_rfl ?_
    rw [card_insert_of_notMem new]
    push_cast
    linarith

end OneLength

variable {J K X Y : ℕ → Type} [∀ n, Fintype (J n)] [∀ n, Coded (J n)] [∀ n, Coded (K n)]
  [∀ n, Finite (X n)] [∀ n, Nonempty (X n)] [∀ n, Coded (X n)] [∀ n, Bits (X n)] [∀ n, Coded (Idx (X n))]
  [∀ n, Finite (Y n)] [∀ n, AddCommGroup (Y n)] [∀ n, Coded (Y n)] [∀ n, Bits (Y n)] [∀ n, Coded (Idx (Y n))]

/-- **The square looks random** if each image does, the cross terms come from higher grades, and both take polynomial
time. -/
theorem looksRandom_by_grades (keys : ∀ n, Law (K n)) (grade : ∀ n, J n → ℕ) (image : ∀ n, J n → K n → X n → Y n)
    (cross : ∀ n, (J n → K n) → X n → J n → Y n) (higher : ∀ n, FromHigherGrades (grade n) (cross n))
    (random : Polynomially fun n size ε =>
      ∀ j, Pseudorandom ((keys n).bind fun key => law fun x => (x, image n j key x)) size ε)
    (fast_image : PTime (ext enc fun n => J n × K n × X n) fun p => image p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fast_cross : PTime (ext enc fun n => (J n → K n) × X n × J n) fun p => cross p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hJ : Listed enc J := by polytime) (hK : Bounded enc K := by polytime) (hX : PSpace enc X := by polytime)
    (hY : PSpace enc Y := by polytime) (add : PAdd enc Y := by polytime) :
    LooksRandom fun n => ((keys n).iid (J n)).bind fun f => law fun x j => image n j (f j) x + cross n f x j := by
  classical
  have := add.bounded
  obtain ⟨cost, small, circuit⟩ := exists_circuit_bound
    (fun n challenge (a : Finset (J n) × J n × (J n → K n) × (J n → Y n)) =>
      withChallenge (image n) (cross n) a.1 a.2.1 a.2.2.1 a.2.2.2 challenge) (by polytime)
  -- The reduction adds `cost n` gates, and the advantage grows by the number of cells.
  refine random.of_reduces (.linear (fun _ _ _ _ _ h size_le ε_le j => Indist.mono (h j) size_le ε_le)
    (monotonic_indist _ _) (.const 1) small (polyBounded_card hJ) (.of_forall fun n size ε _ random => ?_))
  have all_real := pseudorandom_hybrid (keys n) (image n) (cross n) (size := size) (higher n) (one_mul size ▸ random)
    (fun real j f filler => circuit n (real, j, f, filler)) univ
  unfold hybrid partlyReal at all_real
  simpa only [Pseudorandom, mem_univ, ite_true, Law.bind_const, card_univ] using all_real

end OilAndVinegar.Mosaic
