import WorstCaseLpn.Votes.Branching
import WorstCaseLpn.Votes.Extension

/-! # Votes along lines (Section 2.3, and "One coordinate" in Lemma 6.2)

The input wires test the values of a polynomial `P` of low degree. To multiply the test at a point `a` by a test at a point `p`,
we walk from `a` to `p` one coordinate at a time, as in the sum-check protocol, and keep the joint tests of `P` at `a` and at the
point reached. As `a` runs along a line, these two values are a pair of polynomials in one variable. The points of the line
vote on which pair it is. After that, the two polynomials can be tested at different places. -/

noncomputable section
namespace WorstCaseLpn.Votes
open Complexity Finset Function Polynomial

variable {A X W K Y Y' : Type} [Bits X] {ℓ r : ℕ}

/-! ## Large votes -/

/-- The products of `g` with all tests of the value `h`. -/
def tests (g : A → F2) (h : A → Y) : Set (A → F2) := Set.range fun (test : Y → F2) x => g x * test (h x)

theorem tests_subset {g : A → F2} {h : A → Y} {h' : A → Y'} (φ : Y → Y') (determined : ∀ x, h' x = φ (h x)) :
    tests g h' ⊆ tests g h :=
  Set.range_subset_iff.2 fun test => ⟨fun y => test (φ y), funext fun x => by simp only [determined]⟩

/-- Every test is a sum of tests for equality. -/
theorem tests_subset_span [Fintype Y] [DecidableEq Y] {g : A → F2} {h : A → Y} {S : Set (A → F2)}
    (known : ∀ y, (fun x => g x * if h x = y then 1 else 0) ∈ S) : tests g h ⊆ Submodule.span F2 S :=
  Set.range_subset_iff.2 fun test => mem_span_of_sum test _ known fun x => by simp [mul_comm]

variable [Fintype K]

/-- **An error-correcting code gives nearly unanimous votes.** Let any `r` symbols of a codeword determine its message. For each
candidate, every position votes on whether the codeword of `message` has the candidate's symbol there. The right candidate gets
a yes from all positions, and a wrong one from fewer than `r`. So tests of single symbols lead to tests of the whole message. -/
theorem large_vote {M : Type} [Fintype M] (code : M → K → Y)
    (distance : ∀ m m' (points : Finset K), r ≤ #points → (∀ t ∈ points, code m t = code m' t) → m = m') (pos : 0 < r)
    (g : X × W → F2) (message : X × W → M) :
    Yields K r (⋃ t, tests g fun x => code (message x) t) (Fintype.card M) (tests g message) := by
  classical
  have candidate (m : M) :
      Yields K r (⋃ t, tests g fun x => code (message x) t) 1 {fun x => g x * if message x = m then 1 else 0} := by
    refine .vote (fun _ => 1) (fun t x => g x * if code (message x) t = code m t then 1 else 0) (.const 1)
      (fun t => Set.mem_iUnion.2 ⟨t, (if · = code m t then 1 else 0), rfl⟩) fun x => ?_
    by_cases right : message x = m
    · simpa [right] using pos
    · refine not_le.1 fun many => right (distance _ _ _ many fun t dissents => ?_)
      by_contra differs
      simp [right, differs] at dissents
  exact ((Yields.iUnion candidate).more_votes (mul_one _).le).then_sums (tests_subset_span fun m => Set.mem_iUnion.2 ⟨m, rfl⟩)

/-! ## Walking to a point -/

/-- The paper's wires `T`. For every point `a`, they are the joint tests of `P` at `a` and at the point that has the coordinates
in `s` from `p` and the others from `a`. -/
def jointTests (P : W → (Fin ℓ → K) → K) (g : X × W → F2) (p : Fin ℓ → K) (s : Finset (Fin ℓ)) : Set (X × W → F2) :=
  ⋃ a, tests g fun x => (P x.2 a, P x.2 (s.piecewise p a))

variable [Field K] {P : W → (Fin ℓ → K) → K} {s : Finset (Fin ℓ)} {i : Fin ℓ}

/-- One vote for each pair of polynomials moves all the points of the line through `a` in the direction `i`. -/
theorem one_line (pos : 0 < r) (low : ∀ w, LowDegree r (P w)) (g : X × W → F2) (p : Fin ℓ → K) (new : i ∉ s) (a : Fin ℓ → K) :
    Yields K r (jointTests P g p s) (Fintype.card K ^ (2 * r))
      (⋃ t, tests g fun x => (P x.2 (update a i t), P x.2 ((insert i s).piecewise p (update a i t)))) := by
  -- On the line, `h` gives the value of `P` where a walk starts, and `h'` its value at the point that the walk has reached.
  choose h start using fun w => low w a i
  choose h' reached using fun w => low w (s.piecewise p a) i
  have vote := large_vote (r := r) (fun (f : degreeLT K r × degreeLT K r) (t : K) => (f.1.1.eval t, f.2.1.eval t))
    (fun _ _ _ many agree => Prod.ext (eq_of_agree many fun t mem => congrArg Prod.fst (agree t mem))
      (eq_of_agree many fun t mem => congrArg Prod.snd (agree t mem))) pos g fun x => (h x.2, h' x.2)
  refine ((vote.more_wires (Set.iUnion_subset fun t => ?voters)).more_votes ?count).fewer_results
    (Set.iUnion_subset fun t => ?moved)
  case voters =>
    refine Set.subset_iUnion_of_subset (update a i t) (tests_subset id fun x => ?_)
    simp only [← update_piecewise_of_notMem _ _ _ new, start, reached, id]
  case moved =>
    refine tests_subset (fun f => (f.1.1.eval t, f.2.1.eval (p i))) fun x => ?_
    simp only [piecewise_insert, ← update_piecewise_of_notMem _ _ _ new, update_idem, start, reached]
  case count => simp [two_mul, pow_add]

/-- **One coordinate.** There are `Q ^ (ℓ - 1)` lines in a direction, where `Q` is the size of the field. -/
theorem one_coordinate (pos : 0 < r) (low : ∀ w, LowDegree r (P w)) (g : X × W → F2) (p : Fin ℓ → K) (new : i ∉ s) :
    Yields K r (jointTests P g p s) (Fintype.card K ^ (ℓ + 2 * r - 1)) (jointTests P g p (insert i s)) := by
  -- A line is given by its other coordinates.
  let foot (line : {j // j ≠ i} → K) : Fin ℓ → K := (Equiv.funSplitAt i K).symm (0, line)
  have covered (a : Fin ℓ → K) : update (foot fun j => a j) i (a i) = a :=
    update_eq_iff.2 ⟨rfl, fun j other => dite_eq_right other⟩
  refine ((Yields.iUnion fun line => one_line pos low g p new (foot line)).more_votes ?_).fewer_results <|
    Set.iUnion_subset fun a => Set.subset_iUnion_of_subset (fun j => a j) (Set.subset_iUnion_of_subset (a i) (by rw [covered]))
  rw [Nat.sub_add_comm i.pos, pow_add]
  simp

variable [DecidableEq K]

/-- The encoding of a polynomial: one bit for each point `a` and each value `α`, which tells whether `P a = α`. -/
def encoding (P : (Fin ℓ → K) → K) (o : (Fin ℓ → K) × K) : F2 := if P o.1 = o.2 then 1 else 0

/-- **A value of the polynomial is cheap,** since `ℓ` steps lead to its point from every other. -/
theorem costs_value (pos : 0 < r) (low : ∀ w, LowDegree r (P w)) (p : Fin ℓ → K) :
    Costs K r (fun w => encoding (P w)) (fun x : X × W => P x.2 p) (ℓ * Fintype.card K ^ (ℓ + 2 * r - 1)) := by
  intro g
  have walk (s : Finset (Fin ℓ)) :
      Yields K r (products (fun w => encoding (P w)) g) (#s * Fintype.card K ^ (ℓ + 2 * r - 1)) (jointTests P g p s) := by
    induction s using Finset.induction_on with
    | empty =>
      exact .sums (Set.iUnion_subset fun a => (tests_subset (h := fun x : X × W => P x.2 a) (fun α => (α, α)) (by simp)).trans
        (tests_subset_span fun α => ⟨(a, α), rfl⟩))
    | insert i s new ih =>
      rw [card_insert_of_notMem new, add_one_mul]
      exact ih.trans (one_coordinate pos low g p new)
  refine ((walk univ).more_votes (by simp)).fewer_results (Set.iUnion_subset fun test => Set.range_subset_iff.2 fun o => ?_)
  exact Set.mem_iUnion.2 ⟨o.1, fun y => test y.2 * if y.1 = o.2 then 1 else 0, by simp only [piecewise_univ, encoding, mul_assoc]⟩

end WorstCaseLpn.Votes
