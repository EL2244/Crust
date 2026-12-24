import QuantumIdealCipher.Equivalence.PlainModels
import QuantumIdealCipher.Background.Forms

/-! # Classical computations with queries

A function that is put together from queries and polynomial-time steps has a reversible circuit, which erases each
intermediate value by computing it again. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Complexity
set_option linter.unusedSectionVars false

section
variable {α : Type} {e : α → Complexity.Tree} {F X Y Z Z' : α → Type} [∀ a, Coded (Z a)] [∀ a, Coded (Z' a)]
  [∀ a, Fintype (Z a)] [∀ a, DecidableEq (Z a)] [∀ a, Fintype (Z' a)] [∀ a, DecidableEq (Z' a)]
  {quantum : Prop} {q : α → ℕ}

/-- A classical computation, on data that it finds in another form. -/
theorem EfficientOp.recoded {O : ∀ a, F a → QGate} {g : ∀ a, F a → Z a → Z a}
    (h : EfficientOp e O quantum (fun a f => basisMap (g a f)) q) {g' : ∀ a, F a → Z' a → Z' a} {i : ∀ a, Z' a → Z a}
    (embeds : PEmbedding e i) (hZ' : Stored e Z') (commutes : ∀ a f z, g a f (i a z) = i a (g' a f z)) :
    EfficientOp e O quantum (fun a f => basisMap (g' a f)) q := by
  refine h.restrict embeds embeds hZ' hZ' (fun a f y' y => ?_) fun a f z y nonzero => ⟨g' a f y, ?_⟩
  · simp only [basisMap_apply, commutes, (embeds.injective a).eq_iff]
  · simpa [basisMap_apply, commutes, eq_comm] using nonzero

/-- One query, at a point that is computed from the data. -/
theorem EfficientOp.ask [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Layout (X a)]
    [∀ a, Coded (Y a)] [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] [∀ a, Layout (Y a)] [∀ a, AddCommGroup (Y a)]
    (hX : PLayout e X) (hY : PLayout e Y) (hZ : Stored e Z) (point : ∀ a, Z a → X a)
    (hpoint : PTime (ext e Z) fun p => point p.1 p.2) :
    EfficientOp e (fun a (f : X a → Y a) => queryGate f) quantum
      (fun a f => basisMap fun p : Z a × Y a => (p.1, p.2 + f (point a p.1))) fun _ => 1 :=
  recoded (g := fun a f (p : (X a × Y a) × Z a) => ((p.1.1, p.1.2 + f p.1.1), p.2))
    (i := fun a p => ((point a p.1, p.2), p.1))
    (((query (hX.prod hY)).kronecker_one hZ).congr (fun _ _ => by rw [standardOracle, basisMap_beside]) fun _ => rfl)
    (.of_inverse (fun _ p => (p.2, p.1.2)) fun _ _ => rfl) (hZ.prod hY.stored) fun _ _ _ => rfl

end

namespace IdealModel
variable {A : IdealModel} {Z Z' Z'' : ℕ → Type} [∀ n, Coded (Z n)] [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)]
  [∀ n, Coded (Z' n)] [∀ n, Fintype (Z' n)] [∀ n, DecidableEq (Z' n)]
  [∀ n, Coded (Z'' n)] [∀ n, Fintype (Z'' n)] [∀ n, DecidableEq (Z'' n)]

/-! ## Computations in place -/

variable (A) in
/-- An efficient classical circuit with queries to `f` applies `g n f` in place. -/
def InPlace (g : ∀ n, (A.Point n → A.Answer n) → Z n → Z n) : Prop :=
  ∃ q, EfficientOp enc (fun _ f => queryGate f) False (fun n f => basisMap (g n f)) q

namespace InPlace
variable {g g' : ∀ n, (A.Point n → A.Answer n) → Z n → Z n}

theorem comp : A.InPlace g' → A.InPlace g → A.InPlace fun n f z => g' n f (g n f z)
  | ⟨_, h'⟩, ⟨_, h⟩ => ⟨_, (h.comp h').congr (fun _ _ => (basisMap_mul_basisMap ..).symm) fun _ => rfl⟩

theorem beside (h : A.InPlace g) (hZ' : Stored enc Z') : A.InPlace fun n f (p : Z n × Z' n) => (g n f p.1, p.2) :=
  h.imp fun _ h => (h.kronecker_one hZ').congr (fun _ _ => (basisMap_beside _).symm) fun _ => rfl

/-- A register that starts and ends at zero can be hidden. -/
theorem clean [∀ n, Zero (Z' n)] {G : ∀ n, (A.Point n → A.Answer n) → (Z n × Z' n) × Z'' n → (Z n × Z' n) × Z'' n}
    (h : A.InPlace G) {g : ∀ n, (A.Point n → A.Answer n) → Z n × Z'' n → Z n × Z'' n}
    (stored : Stored enc fun n => Z n × Z'' n) (zero : PTime enc fun n => (0 : Z' n))
    (same : ∀ n f z, G n f ((z.1, 0), z.2) = (((g n f z).1, 0), (g n f z).2)) : A.InPlace g :=
  h.imp fun _ h =>
    h.recoded (i := fun _ z => ((z.1, 0), z.2)) (.of_inverse (fun _ z => (z.1.1, z.2)) fun _ _ => rfl) stored same

end InPlace

/-! ## Evaluating a function -/

variable [∀ n, AddCommGroup (Z' n)] [∀ n, AddCommGroup (Z'' n)]

variable (A) in
/-- An efficient classical circuit with queries to `f` adds `g n f z` to another register. -/
def Evaluates (g : ∀ n, (A.Point n → A.Answer n) → Z n → Z' n) : Prop :=
  A.InPlace fun n f (p : Z n × Z' n) => (p.1, p.2 + g n f p.1)

namespace Evaluates
variable {g g' : ∀ n, (A.Point n → A.Answer n) → Z n → Z' n}

theorem congr (h : A.Evaluates g) (same : ∀ n f z, g n f z = g' n f z) : A.Evaluates g' := funext₃ same ▸ h

theorem query [∀ n, Coded (A.Point n)] [∀ n, Coded (A.Answer n)] [plain : A.Plain] (point : ∀ n, Z n → A.Point n)
    (hZ : Stored enc Z := by model_polytime) (hpoint : PTime (ext enc Z) fun p => point p.1 p.2 := by model_polytime) :
    A.Evaluates fun n f z => f (point n z) :=
  ⟨_, .ask plain.point.playout plain.answer.playout hZ point hpoint⟩

variable [∀ n, Module F2 (Z' n)]

theorem pure (g : ∀ n, Z n → Z' n) (stored : Stored enc fun n => Z n × Z' n := by model_polytime)
    (add : PAdd enc Z' := by model_polytime) (hg : PTime (ext enc Z) fun p => g p.1 p.2 := by model_polytime) :
    A.Evaluates fun n _ => g n :=
  ⟨_, .classical (.of_inverse (fun n p => (p.1, p.2 + g n p.1)) (by simp [add_add_cancel_right])) stored stored⟩

/-- Computes `g`, uses its value, and erases it. -/
theorem bind {next : ∀ n, (A.Point n → A.Answer n) → Z n × Z' n → Z'' n} (first : A.Evaluates g)
    (second : A.Evaluates next) (hZ : Stored enc Z := by model_polytime) (hZ'' : Stored enc Z'' := by model_polytime)
    (zero : PTime enc fun n => (0 : Z' n) := by model_polytime) : A.Evaluates fun n f z => next n f (z, g n f z) :=
  have compute := InPlace.beside first hZ''
  (compute.comp (InPlace.comp second compute)).clean (hZ.prod hZ'') zero fun _ _ _ => by
    simp only [zero_add, ZModModule.add_self]

/-- Goes on with a polynomial-time step. -/
theorem map [∀ n, Module F2 (Z'' n)] (first : A.Evaluates g) (post : ∀ n, Z n → Z' n → Z'' n)
    (hZ : Stored enc Z := by model_polytime) (hZ' : Stored enc Z' := by model_polytime)
    (hZ'' : Stored enc Z'' := by model_polytime) (add : PAdd enc Z' := by model_polytime)
    (add' : PAdd enc Z'' := by model_polytime)
    (hpost : PTime (ext enc fun n => Z n × Z' n) fun p => post p.1 p.2.1 p.2.2 := by model_polytime) :
    A.Evaluates fun n f z => post n z (g n f z) :=
  first.bind (pure (fun n p => post n p.1 p.2) ((hZ.prod hZ').prod hZ'') add' hpost) hZ hZ'' add.zero

/-- Goes on with a second function, at an argument that is computed from the data, and keeps both values. -/
theorem call {X : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Module F2 (Z'' n)]
    {next : ∀ n, (A.Point n → A.Answer n) → X n → Z'' n} (first : A.Evaluates g) (second : A.Evaluates next)
    (arg : ∀ n, Z n → Z' n → X n) (hZ : Stored enc Z := by model_polytime) (hZ' : Stored enc Z' := by model_polytime)
    (hZ'' : Stored enc Z'' := by model_polytime) (add : PAdd enc Z' := by model_polytime)
    (add' : PAdd enc Z'' := by model_polytime)
    (harg : PTime (ext enc fun n => Z n × Z' n) fun p => arg p.1 p.2.1 p.2.2 := by model_polytime) :
    A.Evaluates fun n f z => (g n f z, next n f (arg n z (g n f z))) := by
  have called : A.Evaluates fun n f (p : Z n × Z' n) => next n f (arg n p.1 p.2) := by
    obtain ⟨q, h⟩ := InPlace.beside second (hZ.prod hZ')
    obtain ⟨x, hx, same⟩ : ∃ x : ∀ n, Z n × Z' n → X n, (PTime (ext enc fun n => Z n × Z' n) fun p => x p.1 p.2) ∧
      ∀ n p, x n p = arg n p.1 p.2 := ⟨_, harg, fun _ _ => rfl⟩
    exact ⟨q, h.recoded (i := fun n p => ((x n p.1, p.2), p.1)) (.of_inverse (fun _ p => (p.2, p.1.2)) fun _ _ => rfl)
      ((hZ.prod hZ').prod hZ'') (by simp [same])⟩
  exact first.bind (called.map (fun _ p y => (p.2, y)) (hZ.prod hZ') hZ'' (hZ'.prod hZ'') add' (add.prod add')) hZ
    (hZ'.prod hZ'') add.zero

/-- A construction that can be evaluated has the circuits that the definition asks for. -/
theorem computed {B : IdealModel} [∀ n, Coded (B.Point n)] [∀ n, Coded (B.Answer n)] [A.OnStrings] [B.Plain]
    {build : A.Map B} (h : A.Evaluates build) : A.Computed B build := by
  obtain ⟨q, h⟩ := h
  have format := B.isString_query.playout.format
  obtain ⟨code, size, hcode, hsize, spec⟩ := h.written format format
  refine ⟨fun n => (code n, size n), PTime.polyTime (by ptime), fun n f => ?_⟩
  obtain ⟨-, gates, carries⟩ := spec n
  refine (Code.computes_iff (A.full n) (B.full n)).2
    ⟨fun g hg i hi => (gates g hg i hi).resolve_right fun hadamard => hadamard.2, ?_⟩
  have injective := (B.full n).injective_clean (size n)
  specialize carries f (width (B.Query n) + size n) (Nat.le_add_left ..)
  simp only [Code.Carries, pad_ofFn] at carries
  rw [mul_basisMap] at carries
  exact .of_entries injective (Code.isUnitary_matrix (isUnitary_queryGate (A.full n).1 f) _)
    (isUnitary_standardOracle _) fun a b =>
      (congrFun₂ carries _ b).trans (basisMap_mulVec_image injective (standardOracle (build n f) · b) a)

end Evaluates
end IdealModel
end QuantumIdealCipher
