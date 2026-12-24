import QuantumSponge.Filing.Matching
import QuantumSponge.Worlds.Purification
import Shared.Quantum.Queries.Basic

/-! # The two experiments, purified

In the real world the primitive is kept in a register in uniform superposition, and in the ideal world the oracle is. The
distinguisher cannot tell, and Γ acts between these registers. -/

noncomputable section
namespace QuantumSponge
open Matrix Shared.Quantum
open scoped Kronecker

/-- Reading a purified oracle is querying it. -/
theorem givenOracle_plain {K N T Z A : Type} [Fintype N] [DecidableEq N] [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]
    [Fintype A] [DecidableEq A] [AddCommGroup A] (e : K × N ≃ T) (v : Z → T → A) (H : K → Z → A) (h : ∀ z k m, v z (e (k, m)) = H k z)
    (k : K) (ψ : Ket ((Z × A) × T)) :
    givenOracle e k (Reading.query (fun z => .plain (v z)) *ᵥ ψ) = standardOracle (H k) ⊗ₖ (1 : Op N) *ᵥ givenOracle e k ψ := by
  funext x
  simp only [givenOracle, Reading.query_mulVec, Reading.plain_select, memoryAt, h, kronecker_one_mulVec, standardOracle_mulVec]

/-- A reading that is controlled by the purified oracle is the reading for that oracle. -/
theorem givenOracle_controlled {K N Z A : Type} [Fintype K] [DecidableEq K] [Fintype N] [DecidableEq N] [Fintype Z] [DecidableEq Z]
    [Fintype A] [DecidableEq A] [AddCommGroup A] (r : K → Z → Reading N A) (k : K) (ψ : Ket ((Z × A) × K × N)) :
    givenOracle (.refl (K × N)) k (Reading.query (fun z => ⟨controlled fun k => (r k z).unpack, fun x => (r x.1 z).value x.2⟩) *ᵥ ψ) =
      Reading.query (r k) *ᵥ givenOracle (.refl (K × N)) k ψ := by
  funext ⟨x, μ⟩
  simp only [givenOracle, Equiv.refl_apply, Reading.query_mulVec, Reading.select, controlled_mulVec]
  rfl

namespace Setting
variable {Φ Z M Ω X G A Kind : Type} {U B : Kind → Type} (S : Setting Φ Z M Ω X G)
  [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M] [Fintype Ω] [DecidableEq Ω]
  [Fintype X] [DecidableEq X] [Nonempty X] [Fintype G] [DecidableEq G] [Inhabited G] [Fintype A] [DecidableEq A] [AddCommGroup A]
  [∀ κ, Fintype (U κ)] [∀ κ, DecidableEq (U κ)] [∀ κ, Fintype (B κ)] [∀ κ, DecidableEq (B κ)] [∀ κ, AddCommGroup (B κ)]
  (shown : X → A) (xorA : ∀ a : A, a + a = 0) (xorB : ∀ κ (b : B κ), b + b = 0) (γ : ∀ κ, U κ → (List M → X) → B κ)
  (D : Distinguisher (Z × A) (fun κ => U κ × B κ) Unit)

theorem isReflection_idealReading (z : Z) : IsReflection (S.idealReading shown z).unpack :=
  ⟨by simp only [idealReading, conjTranspose_controlled, (S.isReflection_unpack shown _ z).hermitian],
    by simp only [idealReading, controlled_mul, (S.isReflection_unpack shown _ z).mul_self, controlled_one]⟩

def realWorld : World (Z × A) (fun κ => U κ × B κ) Φ :=
  .ofReadings xorA xorB (fun z => .plain fun φ => shown (S.prim.answer φ z)) (fun _ => isReflection_one)
    fun κ u φ => γ κ u (S.walk (S.prim.eval φ))

def idealWorld : World (Z × A) (fun κ => U κ × B κ) S.Ideal :=
  .ofReadings xorA xorB (S.idealReading shown) (S.isReflection_idealReading shown) fun κ u k => γ κ u (S.extend S.iv k.1)

theorem realWorld_prob : (S.realWorld shown xorA xorB γ).prob true D (fun x => uniformKet Φ x.2) =
    (unif Φ).ex fun φ => D.acceptance (.oracle fun φ z => shown (S.prim.answer φ z)) φ
      fun κ => standardOracle fun u => γ κ u (S.walk (S.prim.eval φ)) := by
  refine World.prob_eq_mean _ (Equiv.prodPUnit Φ) () _ _ ?_ (fun κ => ?_) (uniformKet Φ) (by simp [uniformKet, ket_apply]) D
  all_goals
    dsimp only [realWorld, World.ofReadings]
    exact givenOracle_plain _ _ _ fun _ _ _ => rfl

theorem idealWorld_prob : (S.idealWorld shown xorA xorB γ).prob true D (fun x => S.idealStart x.2) =
    (unif (S.paths → X)).ex fun f => D.acceptance (S.simulator shown) f fun κ => standardOracle fun u => γ κ u (S.extend S.iv f) := by
  refine World.prob_eq_mean _ (Equiv.refl S.Ideal) (fun _ => none, ∅) _ _ ?_ (fun κ => ?_) S.idealStart (fun _ _ => rfl) D
  all_goals dsimp only [idealWorld, World.ofReadings]
  · exact givenOracle_controlled (S.reading shown)
  · exact givenOracle_plain _ _ _ fun _ _ _ => rfl

end Setting

end QuantumSponge
