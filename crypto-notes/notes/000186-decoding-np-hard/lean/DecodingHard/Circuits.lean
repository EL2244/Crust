import DecodingHard.Sets
import DecodingHard.Background.Unambiguous
import Shared.Complexity.PolyTime.Calculus.Blocks

/-!
# From circuits to quadratic equations (Section 6.1)

A circuit is encoded by a system with a variable for each input and each gate. The solutions are in bijection with the
satisfying assignments, so this serves both for NP and for promise-UP.
-/

noncomputable section

namespace DecodingHard

open Complexity PromiseProblem Finset Matrix

/-- Does a quadratic system have a solution? -/
def Solvability : PromiseProblem QuadraticSystem := ofSet {Q | Q.solutions.Nonempty}

/-- The same question, with the promise that there is at most one. -/
def UniqueSolvability : PromiseProblem QuadraticSystem where
  yes := {Q | ∃ z, Q.solutions = {z}}
  no := {Q | Q.solutions = ∅}
  disjoint _ := fun ⟨z, one⟩ none => Set.singleton_ne_empty z (one.symm.trans none)

variable {n s : ℕ}

/-! ## Writing down a quadratic polynomial -/

theorem quadratic_add (M M' : Matrix (Fin (n + 1)) (Fin (n + 1)) F2) (z : Word n) :
    quadratic (M + M') z = quadratic M z + quadratic M' z := by
  simp only [quadratic, Matrix.add_apply, add_mul, sum_add_distrib]

/-- The product of two affine functions. -/
theorem quadratic_vecMulVec (a b : Test n) (z : Word n) : quadratic (vecMulVec a b) z = test a z * test b z := by
  simp only [quadratic, test, dotProduct, sum_mul_sum, vecMulVec_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The functions `quadratic M` are exactly those of degree at most 2. -/
theorem exists_quadratic_iff {f : Word n → F2} : (∃ M, quadratic M = f) ↔ HasDegreeLE f 2 := by
  refine ⟨fun ⟨M, eq⟩ => eq ▸ degree_quadratic M, fun hf => ?_⟩
  suffices ∀ {d f}, HasDegreeLE f d → d ≤ 2 → ∃ M, ∀ z : Word n, quadratic M z = f z from (this hf le_rfl).imp fun _ => funext
  intro d f hf le
  induction hf using HasDegreeLEIn.induction with
  | const c => exact ⟨vecMulVec (c • Test.one) Test.one, fun z => by rw [quadratic_vecMulVec]; simp⟩
  | add f g d _ _ ih ih' =>
    obtain ⟨⟨M, hM⟩, M', hM'⟩ := And.intro (ih le) (ih' le)
    exact ⟨M + M', fun z => by rw [quadratic_add, hM, hM']⟩
  | mul_coord f d i hf =>
    obtain ⟨a, rfl⟩ := exists_test (hf.mono (by omega))
    exact ⟨vecMulVec a (Test.var i), fun z => by rw [quadratic_vecMulVec, test_var]⟩

/-- The equation `w = op u v`, for three affine functions. -/
def gateEquation (op : F2 → F2 → F2) (u v w : Test n) : Matrix (Fin (n + 1)) (Fin (n + 1)) F2 :=
  let given (p : F2) : Test n := op p 0 • (v + .one) + op p 1 • v
  vecMulVec w Test.one + (vecMulVec (u + .one) (given 0) + vecMulVec u (given 1))

theorem gateEquation_iff (op : F2 → F2 → F2) (u v w : Test n) (z : Word n) :
    quadratic (gateEquation op u v w) z = 0 ↔ test w z = op (test u z) (test v z) := by
  have interpolate (g : F2 → F2) (x : F2) : g 0 * (x + 1) + g 1 * x = g x := by
    rcases F2.eq_zero_or_one x with rfl | rfl <;> simp [show (1 : F2) + 1 = 0 from rfl]
  simp only [gateEquation, quadratic_add, quadratic_vecMulVec, test_add, test_smul, test_one, interpolate, mul_one]
  rw [mul_comm, mul_comm (test u z), interpolate (op · (test v z))]
  exact CharTwo.add_eq_zero

/-! ## The system of a circuit -/

/-- A wire as an affine function of the variables, as it is seen by a gate that can read the first `g` gates. -/
def wire (g : ℕ) (v : Fin n ⊕ F2 ⊕ Fin s) : Test (n + s) :=
  v.elim (fun i => .var (Fin.castAdd s i))
    (Sum.elim (fun c => c • .one) fun g' => if g'.val < g then .var (Fin.natAdd n g') else 0)

/-- One equation sets the output to 1, and there is an equation for each gate. -/
def system (C : Gates (Fin n) Unit s) : QuadraticSystem where
  n := n + s
  equations := vecMulVec (wire s (C.out ()) + Test.one) Test.one ::
    List.ofFn fun g => gateEquation (C.op g) (wire g (C.left g)) (wire g (C.right g)) (.var (Fin.natAdd n g))

/-- The solutions are the satisfying assignments, each followed by the values that it gives to the gates. -/
theorem solutions_system (C : Gates (Fin n) Unit s) :
    (system C).solutions = (fun x => Fin.append x (C.value x)) '' {x | C.run x () = 1} := by
  have solves (x w) : Fin.append x w ∈ (system C).solutions ↔ (C.out ()).elim x (Sum.elim id w) = 1 ∧
      ∀ g, w g = C.op g (Gates.read x w g (C.left g)) (Gates.read x w g (C.right g)) := by
    have inner (g : Fin s) (v) : test (wire g v) (Fin.append x w) = Gates.read x w g v := by
      rcases v with i | c | g'
      · simp [wire, Gates.read]
      · simp [wire, Gates.read]
      · by_cases h : g' < g <;> simp [wire, Gates.read, h]
    have outer (v) : test (wire s v) (Fin.append x w) = v.elim x (Sum.elim id w) := by rcases v with i | c | g <;> simp [wire]
    refine List.forall_mem_cons.trans (and_congr ?_ (List.forall_mem_ofFn_iff.trans (forall_congr' fun g => ?_)))
    · refine ((quadratic_vecMulVec (n := n + s) ..).congr_left).trans ?_
      rw [test_add, test_one, outer]
      exact (by decide : ∀ x : F2, (x + 1) * 1 = 0 ↔ x = 1) _
    · exact (gateEquation_iff (n := n + s) ..).trans (by rw [inner, inner, test_var, Fin.append_right])
  refine Set.ext fun z : Word (n + s) => ⟨fun hz => ?_, fun ⟨x, accepts, eq⟩ => eq ▸ (solves x _).2 ⟨accepts, C.value_eq x⟩⟩
  obtain ⟨x, w, rfl⟩ : ∃ x w, Fin.append x w = z := ⟨_, _, Fin.append_castAdd_natAdd⟩
  obtain ⟨accepts, gates⟩ := (solves x w).1 hz
  obtain rfl := C.value_unique x gates
  exact ⟨x, accepts, rfl⟩

theorem polyTime_system : PolyTime fun C : Σ n, Netlist (Fin n) Unit => system C.2.2 := by polytime

theorem circuitSAT_reducesTo_solvability : (ofSet CircuitSAT).ReducesTo Solvability :=
  have same (C : Σ n, Netlist (Fin n) Unit) : (system C.2.2).solutions.Nonempty ↔ C ∈ CircuitSAT :=
    solutions_system C.2.2 ▸ Set.image_nonempty
  ⟨_, polyTime_system, fun C => (same C).2, fun C => mt (same C).1⟩

/-- The Cook–Levin reduction keeps a witness unique. -/
theorem InUP.reducesTo_uniqueSolvability {X : Type} [Coded X] {A : PromiseProblem X} (h : InUP A) :
    A.ReducesTo UniqueSolvability := by
  classical
  obtain ⟨n, ok, hn, hok, yes, no⟩ := inUP_iff.1 h
  obtain ⟨C, hC, run⟩ := PTime.exists_netlist (e := enc) (ι := fun a => Fin (n a)) (κ := fun _ => Unit)
    (f := fun a x _ => if ok a x then 1 else 0) (by ptime)
  have accepts (a) : {x | (C a).2.run x () = 1} = {x | ok a x} := Set.ext fun x => by
    rw [show (C a).2.run = _ from run a]
    simp
  refine ⟨fun a => system (C a).2, (polyTime_system.ptime.pull _
    (PTime.sigmaMk (δ := fun _ n => Netlist (Fin n) Unit) hn hC)).polyTime, fun a h => ?_, fun a h => ?_⟩
  · obtain ⟨x, hx, unique⟩ := yes a h
    exact ⟨_, (solutions_system _).trans ((congrArg _ ((accepts a).trans
      (Set.eq_singleton_iff_unique_mem.2 ⟨hx, unique⟩))).trans Set.image_singleton)⟩
  · exact (solutions_system _).trans (Set.image_eq_empty.2 ((accepts a).trans (Set.eq_empty_of_forall_notMem (no a h))))

end DecodingHard
