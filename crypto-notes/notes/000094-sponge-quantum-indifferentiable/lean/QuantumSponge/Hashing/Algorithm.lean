import QuantumSponge.Search
import QuantumSponge.Hashing.Amplitudes
import QuantumSponge.Hashing.Scheme
import Shared.Quantum.Algorithms.Implementation

/-! # The simulator makes three queries (Section 8.2)

It fetches the oracle's value at the path found, answers with a second query, and erases the value with a third. The erasing
works because the answer does not change which path is found. -/

noncomputable section
namespace QuantumSponge
open Matrix Shared.Quantum
set_option synthInstance.maxSize 512
variable {Φ Z M Ω X G A K F : Type}

/-- What is fetched for the result of a search. -/
def fetched [Zero X] (f : List M → X) : Option (List M) → X
  | some (a :: p) => f (a :: p)
  | _ => 0

theorem Iteration.search_of_eq_off_source {C : Iteration M Ω X G} {paths z f g g' e} (h : C.route paths z f g = some e)
    (same : ∀ p', p' ≠ Iteration.source z e → g' p' = g p') : C.search z g' = C.search z g := by
  obtain ⟨p, finds, follows⟩ := Iteration.route_eq_some.1 h
  rw [Iteration.search_eq_some.2 finds, Iteration.search_eq_some]
  exact finds.congr fun p' far => same p' fun eq => far (eq ▸ follows.near)

/-- An addition to one part of a register, controlled by the rest of it. -/
theorem queryImplements_add {T Rest B : Type} [Fintype F] [Fintype T] [DecidableEq T] [Fintype Rest] [DecidableEq Rest] [Fintype B]
    [DecidableEq B] [Add B] {O : K → Op F} {n : ℕ} (e : T ≃ Rest × B) (v : K → Rest → B)
    (h : ∀ c, QueryImplements O (fun k => basisMap (· + v k c)) n) :
    QueryImplements O (fun k => basisMap fun x => e.symm ((e x).1, (e x).2 + v k (e x).1)) n :=
  ((QueryImplements.controlled (V := fun k c => basisMap (· + v k c)) h).submatrix e e).congr fun k => by
    ext x' x
    simp only [submatrix_apply, controlled_apply, basisMap_apply, e.eq_symm_apply, Prod.ext_iff]
    by_cases same : (e x').1 = (e x).1 <;> simp [same]

namespace Setting
variable (S : Setting Φ Z M Ω X G)

def found (z : Z) (μ : S.Memory) : Option (List M) := S.search (S.prim.point z) (S.extend none μ.1)

theorem routeOf_fetched [Zero X] (z : Z) (f : S.paths → X) (μ : S.Memory) :
    S.routeOf z (fun _ => fetched (S.extend S.iv f) (S.found z μ)) μ = S.routeOf z f μ := by
  unfold routeOf Iteration.route found
  rcases S.search (S.prim.point z) (S.extend none μ.1) with _ | _ | ⟨a, p⟩
  · rfl
  · simp [Iteration.stateAt]
  · by_cases mem : a :: p ∈ S.paths <;> simp [extend, fetched, mem]

variable [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G] [Inhabited G]

theorem found_of_unpackOn {z : Z} {f : S.paths → X} {μ' μ : S.Memory} (h : S.unpackOn z (S.routeOf z f μ) μ' μ ≠ 0) :
    S.found z μ' = S.found z μ := by
  cases route : S.routeOf z f μ <;> rw [route] at h
  · rw [found, found, (by_contra fun no => left_ne_zero_of_mul h (one_apply_ne no) : μ'.1 = μ.1)]
  · exact Iteration.search_of_eq_off_source route (S.extend_eq_of_openCell (left_ne_zero_of_mul h))

variable [AddCommGroup X] [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A] [AddCommGroup A] (shown : X → A)

/-- Steps 2 and 4, on the query, a work register and the memory. -/
def fetchOp (f : S.paths → X) : Op (((Z × A) × X) × S.Memory) :=
  basisMap fun x => ((x.1.1, x.1.2 + fetched (S.extend S.iv f) (S.found x.1.1.1 x.2)), x.2)

/-- Decompression needs no query, since the work register settles the route. -/
def unpackOp : Op (((Z × A) × X) × S.Memory) := controlled fun q => switch (S.routeOf q.1.1 fun _ => q.2) (S.unpackOn q.1.1)

/-- Step 3. -/
def respondOp (f : S.paths → X) : Op (((Z × A) × X) × S.Memory) :=
  S.unpackOp * basisMap (fun x : ((Z × A) × X) × S.Memory =>
    (((x.1.1.1, x.1.1.2 + (S.answerOn x.1.1.1 f x.2 (S.routeOf x.1.1.1 (fun _ => x.1.2) x.2)).elim 0 shown), x.1.2), x.2)) * S.unpackOp

def clean (x : (Z × A) × S.Memory) : ((Z × A) × X) × S.Memory := ((x.1, 0), x.2)

omit [AddCommGroup X] in
theorem vecMul_respondOp (f : S.paths → X) (F : ((Z × A) × X) × S.Memory → ℂ) (z : Z) (a : A) (y : X) (μ : S.Memory) :
    (F ᵥ* S.respondOp shown f) (((z, a), y), μ) = through (S.unpackOn z (S.routeOf z (fun _ => y) μ))
      (fun j μ' => F (((z, a + (S.answerOn z f j (S.routeOf z (fun _ => y) μ)).elim 0 shown), y), μ')) μ :=
  (vecMul_unpack_add_pack F (fun q => switch (S.routeOf q.1.1 fun _ => q.2) (S.unpackOn q.1.1))
    (fun q j => ((q.1.1, q.1.2 + (S.answerOn q.1.1 f j (S.routeOf q.1.1 (fun _ => q.2) j)).elim 0 shown), q.2)) (fun _ _ => rfl) _ _).trans
    ((S.keepsKey z fun _ => y).through (fun route j μ' => F (((z, a + (S.answerOn z f j route).elim 0 shown), y), μ')) μ)

/-- The algorithm applies the operator of Definition 8.1, and leaves its work register clean. -/
theorem algorithm_eq (xor : ∀ y : X, y + y = 0) (f : S.paths → X) :
    S.fetchOp f * S.respondOp shown f * S.fetchOp f * basisMap S.clean = basisMap S.clean * Reading.query (S.reading shown f) := by
  refine ext_iff_vecMul.2 fun F => funext fun ⟨⟨z, a⟩, μ⟩ => ?_
  have query (F : (Z × A) × S.Memory → ℂ) : (F ᵥ* Reading.query (S.reading shown f)) ((z, a), μ) = _ :=
    (vecMul_unpack_add_pack F (fun q => (S.reading shown f q.1).unpack) (fun q j => (q.1, q.2 + (S.reading shown f q.1).value j))
      (fun _ _ => rfl) _ _).trans ((S.keepsKey z f).through (fun route j μ' => F ((z, a + (S.answerOn z f j route).elim 0 shown), μ')) μ)
  simp only [← vecMul_vecMul, query, fetchOp, vecMul_basisMap, clean, zero_add, vecMul_respondOp, routeOf_fetched]
  refine through_congr fun j μ' hj hμ' => ?_
  rw [← S.keepsKey z f j μ hj] at hμ'
  rw [S.found_of_unpackOn hμ', S.found_of_unpackOn hj, xor]

variable [Fintype F] {O : K → Op F} {f : K → S.paths → X} {n : ℕ} {shown}

variable (O f n) in
/-- With `n` queries to `O k`, any affine function of one value of `f k` can be added to a register. -/
def Serves : Prop := ∀ (B : Type) [Fintype B] [DecidableEq B] [AddCommGroup B] (p : List M) (v : X → B), Affine v →
  QueryImplements O (fun k => basisMap (· + v (S.extend S.iv (f k) p))) n

variable (shown) in
def AffineAnswers : Prop := ∀ z edge p g, Affine fun y => shown (S.reply S.prim.back z edge (S.stateAt p y g))

variable {S}

omit [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G] [Fintype Z] [DecidableEq Z] in
theorem Serves.add_answer (h : S.Serves O f n) (affine : S.AffineAnswers shown) (z : Z) (μ : S.Memory) :
    ∀ route, QueryImplements O (fun k => basisMap (· + (S.answerOn z (f k) μ route).elim 0 shown)) n
  | none => by
    simp only [answerOn]
    exact (h A [] (fun _ => (S.prim.lookup z μ.2).elim 0 shown) (affine_const _) :)
  | some edge => by
    simp only [answerOn, Option.elim_some]
    generalize Iteration.source (S.prim.point z) edge = p
    exact (h A p _ (affine (S.prim.point z) edge p ((S.extend none μ.1 p).getD default)) :)

theorem Serves.three_queries (h : S.Serves O f n) (affine : S.AffineAnswers shown) (xor : ∀ y : X, y + y = 0) :
    QueryImplements O (fun k => Reading.query (S.reading shown (f k))) (3 * n) := by
  have value : ∀ result, QueryImplements O (fun k => basisMap (· + fetched (S.extend S.iv (f k)) result)) n
    | some (a :: p) => h X (a :: p) id affine_id
    | some [] | none => h X [] (fun _ => 0) (affine_const 0)
  have fetch : QueryImplements O (fun k => S.fetchOp (A := A) (f k)) n :=
    queryImplements_add (T := ((Z × A) × X) × S.Memory) (Rest := (Z × A) × S.Memory)
      ⟨fun x => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2), fun _ => rfl, fun _ => rfl⟩
      (fun k c => fetched (S.extend S.iv (f k)) (S.found c.1.1 c.2)) fun _ => value _
  have unpack : IsUnitary (S.unpackOp (A := A)) :=
    isIsometry_controlled fun q => (S.isReflection_unpack shown (fun _ => q.2) q.1.1).isUnitary
  have respond : QueryImplements O (fun k => S.respondOp shown (f k)) n :=
    ((queryImplements_add (T := ((Z × A) × X) × S.Memory) (Rest := Z × X × S.Memory)
      ⟨fun x => ((x.1.1.1, x.1.2, x.2), x.1.1.2), fun x => (((x.1.1, x.2), x.1.2.1), x.1.2.2), fun _ => rfl, fun _ => rfl⟩
      (fun k c => (S.answerOn c.1 (f k) c.2.2 (S.routeOf c.1 (fun _ => c.2.1) c.2.2)).elim 0 shown)
      fun _ => h.add_answer affine _ _ _).const_mul unpack).mul_const unpack
  have clean : IsIsometry (basisMap (S.clean (A := A))) := isIsometry_basisMap fun _ _ e => congrArg (fun x => (x.1.1, x.2)) e
  exact (((fetch.mul respond).mul fetch).of_ancillas clean clean fun k => S.algorithm_eq shown xor (f k)).cast (by omega)

/-- One query is enough if the route does not depend on the oracle. -/
theorem Serves.one_query (h : S.Serves O f n) (affine : S.AffineAnswers shown) (blind : ∀ z f, S.routeOf z f = S.routeOf z 0) :
    QueryImplements O (fun k => Reading.query (S.reading shown (f k))) n := by
  have unpack : IsUnitary (controlled fun q : Z × A => switch (S.routeOf q.1 0) (S.unpackOn q.1)) :=
    isIsometry_controlled fun q => (S.isReflection_unpack shown 0 q.1).isUnitary
  refine (((queryImplements_add (T := (Z × A) × S.Memory) (Rest := Z × S.Memory)
    ⟨fun x => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2), fun _ => rfl, fun _ => rfl⟩
    (fun k c => (S.answerOn c.1 (f k) c.2 (S.routeOf c.1 0 c.2)).elim 0 shown)
    fun _ => h.add_answer affine _ _ _).const_mul unpack).mul_const unpack).congr fun k => ?_
  simp only [Reading.query, reading, blind _ (f k)]
  rfl

end Setting

end QuantumSponge
