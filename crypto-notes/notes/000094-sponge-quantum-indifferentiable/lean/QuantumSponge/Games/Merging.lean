import QuantumSponge.Definitions.Games
import QuantumSponge.Parties.Inlining
import QuantumSponge.Worlds.Hybrid

/-! # Two experiments that are one distinguisher in two worlds

A challenger and an adversary together form a distinguisher. This file has the rules by which that is shown, step by step. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum Distinguisher
open scoped Kronecker

/-- The renaming of registers by which a message `Q` passes from the holder of `W` to the holder of `V`. -/
def handOverEquiv (Q W V : Type) : (Q × W) × V ≃ (Q × V) × W :=
  ⟨fun x => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2), fun _ => rfl, fun _ => rfl⟩

/-- A real world for each `φ : Φ`, and an ideal world for each `k : K`. -/
structure TwoWorlds (Φ K F : Type) {Kind : Type} (R : Kind → Type) : Type 1 where
  primitive : Φ → Op F
  realHash : Φ → ∀ κ, Op (R κ)
  simulator : Party K F
  idealHash : K → ∀ κ, Op (R κ)
  price : Kind → ℕ

namespace TwoWorlds
variable {Φ K F Kind V W W' : Type} {R : Kind → Type} [Fintype F] [∀ κ, Fintype (R κ)] [Fintype V] [Fintype W] [Fintype W']

/-- After `t` calls, one distinguisher within the budget accepts with the probability `real` in the real world and `ideal` in the
ideal world. Both are functions of the present state. -/
def Realizes (E : TwoWorlds Φ K F R) (t budget : ℕ) (real : Φ → Ket W → ℝ) (ideal : K → Ket (W × E.simulator.Memory t) → ℝ) : Prop :=
  ∃ D : Distinguisher F R W, D.cost 1 E.price ≤ budget ∧
    (∀ φ (ψ : Ket (W × Unit)),
      D.probFrom (.fixed () fun φ _ => E.primitive φ ⊗ₖ (1 : Op Unit)) φ (E.realHash φ) true t ψ = real φ fun w => ψ (w, ())) ∧
    ∀ k ψ, D.probFrom E.simulator k (E.idealHash k) true t ψ = ideal k ψ

namespace Realizes
variable {E : TwoWorlds Φ K F R} {t n n' : ℕ}

theorem congr {real real' : Φ → Ket W → ℝ} {ideal ideal'} (h : E.Realizes t n real ideal) (le : n ≤ n')
    (e : ∀ φ ψ, real' φ ψ = real φ ψ) (e' : ∀ k ψ, ideal' k ψ = ideal k ψ) : E.Realizes t n' real' ideal' :=
  h.imp fun _ h => ⟨h.1.trans le, fun φ ψ => (h.2.1 φ ψ).trans (e φ _).symm, fun k ψ => (h.2.2 k ψ).trans (e' k ψ).symm⟩

theorem output (b : Bool) : E.Realizes (W := W) t n (fun _ ψ => if b then normSq ψ else 0) fun _ ψ => if b then normSq ψ else 0 :=
  ⟨.output b, n.zero_le, fun _ ψ => congrArg (if b then · else 0) ((normSq_eq_sum_snd ψ).trans (Fintype.sum_unique _)), fun _ _ => rfl⟩

theorem rename (e : W ≃ W') {real : Φ → Ket W' → ℝ} {ideal} (h : E.Realizes t n real ideal) :
    E.Realizes t n (fun φ ψ => real φ fun w => ψ (e.symm w)) fun k ψ => ideal k fun x => ψ (e.symm x.1, x.2) := by
  classical
  obtain ⟨D, cost, hReal, hIdeal⟩ := h
  exact ⟨.rename e D, (cost_isometry _ _ _).trans_le cost, fun φ ψ => (probFrom_rename e D _).trans (hReal φ _),
    fun k ψ => (probFrom_rename e D _).trans (hIdeal k _)⟩

/-- A measurement of the first of two registers. -/
theorem measure {ι : Type} [Fintype ι] {M : ι → Matrix W' W ℂ} (complete : ∀ ψ, ∑ i, normSq (M i *ᵥ ψ) = normSq ψ)
    {real : ι → Φ → Ket (W' × V) → ℝ} {ideal : ι → _} (h : ∀ i, E.Realizes t n (real i) (ideal i)) :
    E.Realizes t n (fun φ ψ => ∑ i, real i φ (applyFirst (M i) ψ))
      fun k ψ => ∑ i, ideal i k fun x => applyFirst (M i) (fun w => ψ (w, x.2)) x.1 := by
  classical
  choose D cost hReal hIdeal using h
  have first (i) (ψ : Ket (W × V)) : M i ⊗ₖ (1 : Op V) *ᵥ ψ = applyFirst (M i) ψ := funext (kronecker_one_mulVec _ ψ)
  refine ⟨.measure _ (sum_normSq_kronecker (T := V) complete) D, ?_, fun φ ψ => ?_, fun k ψ => ?_⟩
  · rw [Distinguisher.cost]; exact Finset.sup_le fun i _ => cost i
  · rw [probFrom]
    exact sum_congr rfl fun i _ => (hReal i φ _).trans
      (congrArg (real i φ) (funext fun x => (kronecker_one_mulVec _ _ _).trans (congrFun (first i _) _)))
  · rw [probFrom]
    exact sum_congr rfl fun i _ => (hIdeal i k _).trans
      (congrArg (ideal i k) (funext fun x => (kronecker_one_mulVec _ _ _).trans (congrFun (first i _) _)))

/-- The holder of the first register queries the primitive. -/
theorem call {real : Φ → Ket ((F × V) × W) → ℝ} {ideal} (h : E.Realizes (t + 1) n real ideal) :
    E.Realizes t (1 + n) (fun φ ψ => real φ (applyQuery (E.primitive φ) ψ))
      fun k ψ => ideal k fun x => applyOuter (E.simulator.call k t) (fun y => ψ ((y.1, x.1.2), y.2)) (x.1.1, x.2) := by
  classical
  obtain ⟨D, cost, hReal, hIdeal⟩ := h.rename (Equiv.prodAssoc F V W).symm
  refine ⟨.rename (.prodAssoc F V W) (.call D), (cost_isometry _ _ _).trans_le (Nat.add_le_add_left cost 1),
    fun φ ψ => (probFrom_rename _ _ _).trans ((hReal φ _).trans (congrArg (real φ) (funext fun x => ?_))),
    fun k ψ => (probFrom_rename _ _ _).trans (hIdeal k _)⟩
  exact kronecker_one_mulVec (E.primitive φ) _ _

/-- It makes a hash query. -/
theorem hash (κ : Kind) {real : Φ → Ket ((R κ × V) × W) → ℝ} {ideal} (h : E.Realizes t n real ideal) :
    E.Realizes t (E.price κ + n) (fun φ ψ => real φ (applyQuery (E.realHash φ κ) ψ))
      fun k ψ => ideal k fun x => applyQuery (E.idealHash k κ) (fun w => ψ (w, x.2)) x.1 := by
  classical
  obtain ⟨D, cost, hReal, hIdeal⟩ := h.rename (Equiv.prodAssoc (R κ) V W).symm
  refine ⟨.rename (.prodAssoc (R κ) V W) (.hash κ D), (cost_isometry _ _ _).trans_le (Nat.add_le_add_left cost _),
    fun φ ψ => (probFrom_rename _ _ _).trans ((hReal φ _).trans (congrArg (real φ) (funext fun x => ?_))),
    fun k ψ => (probFrom_rename _ _ _).trans ((hIdeal k _).trans (congrArg (ideal k) (funext fun x => ?_)))⟩
  exacts [kronecker_one_mulVec (E.realHash φ κ) _ _, kronecker_one_mulVec (E.idealHash k κ) _ _]

/-- It runs a script. -/
theorem script [DecidableEq V] (P : Script F V) {real : Φ → Ket (V × W) → ℝ} {ideal} (h : E.Realizes (P.after t) n real ideal) :
    E.Realizes t (P.queries + n) (fun φ ψ => real φ (applyFirst (P.op (E.primitive φ)) ψ))
      fun k ψ => ideal k (applyOuter (P.run E.simulator k t) ψ) := by
  classical
  obtain ⟨D, cost, hReal, hIdeal⟩ := h
  refine ⟨P.andThen D, (P.cost_andThen D).trans_le (Nat.add_le_add_left cost _),
    fun φ ψ => (P.probFrom_andThen D t _).trans ((hReal φ _).trans (congrArg (real φ) (funext fun x => ?_))),
    fun k ψ => (P.probFrom_andThen D t _).trans (hIdeal k _)⟩
  exact (congrArg (fun U : Op (V × Unit) => applyOuter U ψ (x, ())) (P.run_memoryless E.primitive φ t)).trans
    (kronecker_one_mulVec (P.op (E.primitive φ)) _ _)

end Realizes

variable {Z Msg : Type} {b : ℕ} [Fintype Z] [DecidableEq Z] [DecidableEq Msg]

/-- The two worlds of indifferentiability. -/
@[reducible] def of (answer : Φ → Z → Word b) (C : Mode Φ Msg) (S : Simulator (Z × Word b) C.length) :
    TwoWorlds Φ (Hash Msg) (Z × Word b) (HashRegister (Msg := Msg)) :=
  ⟨fun φ => standardOracle (answer φ), fun φ => hashQuery C.length (C.hash φ), S.toParty, hashQuery C.length, C.cost⟩

/-- Two such experiments, started in a basis state, are within the bounds. -/
theorem Realizes.withinBounds [Finite Φ] [Nonempty Φ] [DecidableEq W] {answer : Φ → Z → Word b} {C : Mode Φ Msg} {S} {c n q : ℕ}
    {real : Φ → Ket W → ℝ} {ideal} (h : (of answer C S).Realizes 0 q real ideal) (hS : Simulates answer C S c n) (w : W) :
    WithinBounds c q ((unif Φ).ex fun φ => real φ (ket w)) (∫ H, ideal H (ket (w, S.start)) ∂randomOracle Msg) := by
  obtain ⟨D, cost, hReal, hIdeal⟩ := h
  have start {K : Type} (P : Party K (Z × Word b)) (k O) :
      (isometry (basisMap fun _ : Unit => w) (isIsometry_basisMap fun _ _ _ => rfl) D).acceptance P k O =
        D.probFrom P k O true 0 (ket (w, P.start)) := by
    rw [acceptance, probFrom_isometry, ← tensor_ket, ← tensor_ket]
    exact congrArg _ (funext fun x => by simp [mulVec, dotProduct, basisMap_apply, ket_def])
  have bounds := hS.2 q (isometry (basisMap fun _ : Unit => w) (isIsometry_basisMap fun _ _ _ => rfl) D)
    ((cost_isometry _ _ _).trans_le cost)
  have realStart : (fun v => ket (w, ()) (v, ())) = ket w := funext fun v => by simp [ket_def]
  rwa [pReal, pIdeal, funext fun φ => (start (.oracle answer) φ _).trans ((hReal φ _).trans (congrArg _ realStart)),
    funext fun H => (start S.toParty H _).trans (hIdeal H _)] at bounds

end TwoWorlds

end QuantumSponge
