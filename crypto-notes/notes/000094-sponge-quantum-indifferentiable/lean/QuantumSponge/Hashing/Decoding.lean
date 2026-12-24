import QuantumSponge.Hashing.Rows
import QuantumSponge.Hashing.Steps
import QuantumSponge.Hashing.Algorithm

/-! # The growing simulator is the simulator of Definition 8.1

Measure the hidden bits of all paths of length at most `L`, in the computational basis. With the bits of the random oracle, the
outcome `y` makes a function on these paths. Each of the first `L` calls then acts, step by step, as the simulator with that function. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Function Shared.Quantum
open scoped Kronecker

/-- Apply a unitary to the part `a μ` of a register and measure that part, keeping the rest. This is a complete measurement. -/
theorem sum_normSq_measure {W Y N : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y] [Fintype N] [DecidableEq N] {U : Op Y}
    (unitary : IsUnitary U) {a : W → Y} {rest : W → N} (inj : Injective fun μ => (a μ, rest μ)) {K : Y → Matrix N W ℂ}
    (entries : ∀ y m μ, K y m μ = if m = rest μ then U y (a μ) else 0) (ψ : Ket W) : ∑ y, normSq (K y *ᵥ ψ) = normSq ψ := by
  rw [← ((unitary.kronecker (isUnitary_one (ι := N))).mul (isIsometry_basisMap inj)).normSq_mulVec ψ, mul_basisMap,
    normSq_eq_sum_fst]
  refine sum_congr rfl fun y _ => congrArg normSq (funext fun m => sum_congr rfl fun μ _ => ?_)
  show K y m μ * _ = U y (a μ) * (1 : Op N) m (rest μ) * _
  rw [entries, Matrix.one_apply, mul_ite, mul_one, mul_zero]

namespace Scheme
set_option synthInstance.maxSize 512
variable {Φ Z M Ω G Msg R A Q : Type} {b : ℕ} (C : Scheme Φ Z M Ω G Msg b) [Finite M] {L t : ℕ}

/-- The function f of the ideal world. -/
def oracleOn (H : Hash Msg) (y : C.pathsUpTo L → Word b) : C.pathsUpTo L → Word b := fun p => C.value H p (y p)

/-- The records without the hidden bits. -/
def restrict (L : ℕ) (μ : Records M Ω G b) : (C.upTo L).Memory := (fun p => (μ.1 p).2, μ.2)

/-- The amplitude of the outcome `y`. -/
def amplitude (y : C.pathsUpTo L → Word b) (μ : Records M Ω G b) : ℂ := ∏ p, hadamardWord b (y p) (μ.1 p).1

variable {C} {μ : Records M Ω G b} {z : Z}

theorem Fits.found_restrict (h : C.Fits t μ) (le : t ≤ L) : (C.upTo L).found z (C.restrict L μ) = C.found z μ := by
  refine congrArg (C.search (C.prim.point z)) (funext fun p => ?_)
  by_cases hp : p ∈ C.pathsUpTo L
  exacts [dite_eq_left hp, (dite_eq_right hp).trans (congrArg Prod.snd (h.blank le hp)).symm]

variable [DecidableEq M] [Inhabited G]

/-- The bound on the length of paths is never met. -/
theorem Fits.routeOf_restrict (h : C.Fits t μ) (lt : t < L) (w : Word b) :
    (C.upTo L).routeOf z (fun _ => w) (C.restrict L μ) = C.edgeOf z w μ := by
  show ((C.upTo L).found z (C.restrict L μ)).bind _ = _
  rw [h.found_restrict lt.le, edgeOf]
  cases found : C.found z μ with
  | none => rfl
  | some p =>
    have state (g) : C.stateAt p ((C.upTo L).extend C.iv (fun _ => w) p) g = C.stateAt p w g := by
      by_cases root : p = []
      · simp only [Iteration.stateAt, ite_eq_left root]
      · exact congrArg (C.stateAt p · g) (dite_eq_left (mem_pathsUpTo_of_fits (h.update_prefix found (List.prefix_refl p) root) lt.le))
    have child (m) : p ++ [m] ∈ C.pathsUpTo L ↔ ¬C.Terminal p :=
      ⟨(C.upTo L).parent_not_terminal, fun inner => mem_pathsUpTo_of_fits (h.update_child found inner m) lt⟩
    refine Option.ext fun edge => ?_
    simp only [Option.bind_some, Iteration.edgeAt_eq_some, state]
    cases C.prim.point z <;> simp [Iteration.Follows, child]

variable (C) [Fintype Ω] [DecidableEq Ω] [Fintype G] [DecidableEq G]

/-- The measurement operator for the outcome `y`. -/
def decode (y : C.pathsUpTo L → Word b) (t : ℕ) : Matrix (C.upTo L).Memory (C.Memory t) ℂ :=
  of fun m μ => if m = C.restrict L μ then C.amplitude y μ else 0

omit [Inhabited G] in
theorem sum_normSq_decode (le : t ≤ L) (ψ : Ket (C.Memory t)) :
    ∑ y : C.pathsUpTo L → Word b, normSq (C.decode y t *ᵥ ψ) = normSq ψ := by
  have inj : Injective fun μ : C.Memory t => (fun p : C.pathsUpTo L => (μ.val.1 p).1, C.restrict L μ) := fun _ _ e =>
    C.memory_ext le (fun p => congrArg (fun x => (x.1 p, x.2.1 p)) e) (congrArg (·.2.2) e)
  exact sum_normSq_measure ((isReflection_hadamardWord b).tensorPi (I := C.pathsUpTo L)).isUnitary inj (fun _ _ _ => rfl) ψ

omit [Inhabited G] in
theorem vecMul_decode [Fintype Q] [DecidableEq Q] (y : C.pathsUpTo L → Word b) (F : Q × (C.upTo L).Memory → ℂ) (x : Q × C.Memory t) :
    (F ᵥ* (1 : Op Q) ⊗ₖ C.decode y t) x = C.amplitude y x.2 * F (x.1, C.restrict L x.2) := by
  rw [← controlled_const, vecMul_controlled]
  simp [decode, mul_comm]

variable {C} (H : Hash Msg) (y : C.pathsUpTo L → Word b)

omit [Inhabited G] [DecidableEq Ω] in
/-- Reading the hidden bits of a path gives `y p`. -/
theorem row_hidden [Fintype R] [DecidableEq R] [Add R] (p : C.pathsUpTo L) (fits : ∀ c, C.Fits t (update μ.1 p c, μ.2))
    (U : Op (Option G)) (v : Word b × Option G → R) (F : R → (C.upTo L).Memory → ℂ) (r : R) :
    C.row t (atPath p (readOp (hadamardWord b ⊗ₖ U) v)) (fun r' μ' => C.amplitude y μ' * F r' (C.restrict L μ')) r μ =
      C.amplitude y μ * through U (fun j g => F (r + v (y p, j)) (update (C.restrict L μ).1 p g, μ.2)) (μ.1 p).2 := by
  have other {q : C.pathsUpTo L} (ne : q ≠ p) (c) : update μ.1 p c q = μ.1 q := update_of_ne (fun e => ne (Subtype.ext e)) _ _
  obtain ⟨rest, split⟩ : ∃ rest, ∀ c, C.amplitude y (update μ.1 p c, μ.2) = rest * hadamardWord b (y p) c.1 :=
    ⟨∏ q ∈ univ.erase p, hadamardWord b (y q) (μ.1 q).1, fun c => (prod_erase_mul _ _ (mem_univ p)).symm.trans
      (congrArg₂ _ (prod_congr rfl fun q hq => by simp only [other (ne_of_mem_erase hq)]) (by simp))⟩
  have restricted (c) : C.restrict L (update μ.1 p c, μ.2) = (update (C.restrict L μ).1 p c.2, μ.2) :=
    Prod.ext (funext fun q => by by_cases e : q = p <;> simp [restrict, e]) rfl
  have before : C.amplitude y μ = rest * hadamardWord b (y p) (μ.1 p).1 := by simpa only [update_eq_self] using split (μ.1 p)
  simp only [row_atPath fits, split, restricted, before, mul_assoc, through_mul]
  exact congrArg _ (through_basis (isReflection_hadamardWord b).mul_self (y p)
    (fun j g => F (r + v j) (update (C.restrict L μ).1 p g, μ.2)) _)

omit [DecidableEq Ω] in
theorem Fits.row_fetch (h : C.Fits t μ) (le : t ≤ L) (F : Word b → (C.upTo L).Memory → ℂ) (w : Word b) :
    C.row t (C.fetch H (C.found z μ)) (fun w' μ' => C.amplitude y μ' * F w' (C.restrict L μ')) w μ =
      C.amplitude y μ * F (w + fetched ((C.upTo L).extend C.iv (C.oracleOn H y)) (C.found z μ)) (C.restrict L μ) := by
  rcases found : C.found z μ with _ | _ | ⟨a, p⟩
  · exact row_addConstant h 0
  · exact row_addConstant h 0
  · have fits := h.update_prefix found (List.prefix_refl _) (List.cons_ne_nil a p)
    have mem := mem_pathsUpTo_of_fits fits le
    refine (row_hidden y ⟨_, mem⟩ fits _ _ F w).trans ?_
    rw [through_one, fetched, Setting.extend, dite_eq_left mem]
    exact congrArg (fun g => C.amplitude y μ * F _ (g, μ.2)) (update_eq_self ⟨_, mem⟩ (C.restrict L μ).1)

variable [Fintype A] [DecidableEq A] [AddCommGroup A] (shown : Word b → A)

theorem Fits.row_respond (h : C.Fits t μ) (lt : t < L) (F : A → (C.upTo L).Memory → ℂ) (w : Word b) (a : A) :
    C.row (t + 1) (C.respond shown H z (C.edgeOf z w μ)) (fun a' μ' => C.amplitude y μ' * F a' (C.restrict L μ')) a μ =
      C.amplitude y μ * through ((C.upTo L).unpackOn z (C.edgeOf z w μ))
        (fun j => F (a + ((C.upTo L).answerOn z (C.oracleOn H y) j (C.edgeOf z w μ)).elim 0 shown)) (C.restrict L μ) := by
  cases route : C.edgeOf z w μ with
  | none =>
    have same {I J} (ne : C.prim.compress z I J ≠ 0) : C.prim.forget z I = C.prim.forget z J :=
      by_contra fun no => ne (compressAlong_apply_of_ne (C.prim.forget_forget z) no)
    rw [respond, row_atDatabase fun _ _ hJ hI => h.update_database ((same hI).trans (same hJ)), Setting.unpackOn,
      through_one_kronecker, ← through_mul]
    rfl
  | some edge =>
    simp only [respond, Setting.unpackOn, Setting.answerOn, through_kronecker_one, Setting.openCell]
    by_cases root : Iteration.source (C.prim.point z) edge = []
    · rw [ite_eq_left root, row_addConstant h.succ, dite_eq_right fun mem => (C.upTo L).nil_notMem (root ▸ mem), through_one,
        Iteration.stateAt, ite_eq_left root]
      rfl
    · have fits := h.update_source route root
      have mem := mem_pathsUpTo_of_fits fits lt
      rw [ite_eq_right root, row_hidden y ⟨_, mem⟩ fits, dite_eq_left mem, through_onCell]
      simp only [Setting.extend, dite_eq_left mem, update_self]
      rfl

variable (C) [Fintype Z] [DecidableEq Z]

theorem decode_fetchStep (le : t ≤ L) : (1 : Op ((Z × A) × Word b)) ⊗ₖ C.decode y t * C.fetchStep H t =
    (C.upTo L).fetchOp (C.oracleOn H y) * (1 : Op ((Z × A) × Word b)) ⊗ₖ C.decode y t := by
  refine ext_iff_vecMul.2 fun F => funext fun ⟨⟨q, w⟩, μ⟩ => ?_
  rw [← vecMul_vecMul, ← vecMul_vecMul, Setting.fetchOp, vecMul_decode, vecMul_basisMap]
  simp only [μ.2.found_restrict le]
  rw [← μ.2.row_fetch H y le fun w' m => F ((q, w'), m), vecMul, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_eq_single q fun _ ne => by simp [fetchStep, ne]]
  simp only [vecMul_decode, fetchStep, of_apply, ite_true, row]

theorem decode_respondStep (lt : t < L) : (1 : Op ((Z × A) × Word b)) ⊗ₖ C.decode y (t + 1) * C.respondStep shown H t =
    (C.upTo L).respondOp shown (C.oracleOn H y) * (1 : Op ((Z × A) × Word b)) ⊗ₖ C.decode y t := by
  refine ext_iff_vecMul.2 fun F => funext fun ⟨⟨⟨z, a⟩, w⟩, μ⟩ => ?_
  rw [← vecMul_vecMul, ← vecMul_vecMul, vecMul_decode, Setting.vecMul_respondOp, μ.2.routeOf_restrict lt,
    ← μ.2.row_respond H y shown lt fun a' m => F (((z, a'), w), m), vecMul, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type,
    sum_comm, Fintype.sum_eq_single w fun _ ne => by simp [respondStep, ne], Fintype.sum_prod_type,
    Fintype.sum_eq_single z fun _ ne => by simp [respondStep, ne]]
  simp only [vecMul_decode, respondStep, of_apply, and_self, ite_true, row]

/-- All three steps, with the work register ending in `w`. -/
theorem decode_steps (lt : t < L) (q : Z × A) (w : Word b) (x : (Z × A) × C.Memory t) (m : (C.upTo L).Memory) :
    (C.decode y (t + 1) *ᵥ fun μ => (C.fetchStep (A := A) H (t + 1) * C.respondStep shown H t * C.fetchStep (A := A) H t)
      ((q, w), μ) (C.clean x)) m =
      if w = 0 then (Reading.query ((C.upTo L).reading shown (C.oracleOn H y)) * (1 : Op (Z × A)) ⊗ₖ C.decode y t) (q, m) x else 0 := by
  have start : (1 : Op ((Z × A) × Word b)) ⊗ₖ C.decode y t * basisMap (C.clean (A := A) (t := t)) =
      basisMap ((C.upTo L).clean (A := A)) * (1 : Op (Z × A)) ⊗ₖ C.decode y t :=
    ext_iff_vecMul.2 fun F => funext fun x => by simp only [← vecMul_vecMul, vecMul_decode, vecMul_basisMap]; rfl
  have all : (1 : Op ((Z × A) × Word b)) ⊗ₖ C.decode y (t + 1) *
      (C.fetchStep (A := A) H (t + 1) * C.respondStep shown H t * C.fetchStep (A := A) H t) * basisMap (C.clean (A := A) (t := t)) =
      basisMap ((C.upTo L).clean (A := A)) *
        (Reading.query ((C.upTo L).reading shown (C.oracleOn H y)) * (1 : Op (Z × A)) ⊗ₖ C.decode y t) := by
    simp only [← Matrix.mul_assoc, ← (C.upTo L).algorithm_eq shown ZModModule.add_self, C.decode_fetchStep H y lt]
    rw [Matrix.mul_assoc _ _ (C.respondStep shown H t), C.decode_respondStep H y shown lt, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ _ (C.fetchStep H t), C.decode_fetchStep H y lt.le]
    simp only [Matrix.mul_assoc, start]
  rw [mul_basisMap] at all
  refine ((one_kronecker_mulVec _ _ ((q, w), m)).symm.trans (congrFun₂ all ((q, w), m) x)).trans ?_
  rw [Matrix.mul_apply, Fintype.sum_eq_single (q, m)
    fun j ne => mul_eq_zero_of_left (ite_eq_right fun e => ne (congrArg (fun x => (x.1.1, x.2)) e).symm) _]
  simp [basisMap_apply, Setting.clean]

theorem decode_call (lt : t < L) : (1 : Op (Z × A)) ⊗ₖ C.decode y (t + 1) * C.call shown H t =
    Reading.query ((C.upTo L).reading shown (C.oracleOn H y)) * (1 : Op (Z × A)) ⊗ₖ C.decode y t := by
  ext ⟨q, m⟩ x
  exact (one_kronecker_mulVec _ (C.call shown H t · x) (q, m)).trans ((C.decode_steps H y shown lt q 0 x m).trans (ite_eq_left rfl))

/-- A call leaves its work register clean. -/
theorem steps_mul_clean (t : ℕ) :
    C.fetchStep (A := A) H (t + 1) * C.respondStep shown H t * C.fetchStep (A := A) H t * basisMap (C.clean (A := A) (t := t)) =
      basisMap (C.clean (A := A) (t := t + 1)) * C.call shown H t := by
  ext ⟨⟨q, w⟩, μ⟩ x
  rw [mul_basisMap, Matrix.mul_apply, Fintype.sum_eq_single (q, μ)
    fun j ne => mul_eq_zero_of_left (ite_eq_right fun e => ne (congrArg (fun x => (x.1.1, x.2)) e).symm) _]
  by_cases zero : w = 0
  · simp [basisMap_apply, clean, call, zero]
  · refine (congrFun (normSq_eq_zero.1 ((C.sum_normSq_decode le_rfl _).symm.trans (sum_eq_zero fun y _ => normSq_eq_zero.2
      (funext fun m => (C.decode_steps H y shown t.lt_succ_self q w x m).trans (ite_eq_right zero))))) μ).trans ?_
    simp [basisMap_apply, clean, zero]

end Scheme

end QuantumSponge
