import WorstCaseEquivalence.Circuits.Model
import Shared.Cryptography.Monotonic

/-! Boolean circuits with coins, and quantum circuits, are both kinds of circuit in the sense of `CircuitModel`. -/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Shared.Quantum

variable {X Y Z : Type} [Bits X] [Bits Y] [Bits Z] {f : X → Law Y} {s t : ℕ}

/-- The coins may have any names. -/
theorem hasRandomCirc_of_coins {ι : Type} [Fintype ι] {g : X × (ι → F2) → Y} (circuit : HasCirc g s) (few : Fintype.card ι ≤ s)
    (eq : ∀ x, f x = ((unif F2).iid ι).map fun ρ => g (x, ρ)) : HasRandomCirc f s := by
  refine ⟨_, few, _, circuit.comp_proj (f := fun p : X × Str _ => (p.1, fun i => p.2 (Fintype.equivFin ι i))) (by fun_prop),
    fun x => ?_⟩
  rw [eq, ← unif_fun]
  exact (law_comp (law_coordinates (Fintype.equivFin ι).injective) _).symm

theorem hasRandomCirc_pure {g : X → Y} (h : HasCirc g s) : HasRandomCirc (fun x => .pure (g x)) s :=
  ⟨0, s.zero_le, _, h.comp_proj IsProj.id.fst, fun x => (law_const (g x)).symm⟩

theorem hasRandomCirc_andThen {g : X × Y → Law Z} (hf : HasRandomCirc f s) (hg : HasRandomCirc g t) :
    HasRandomCirc (fun x => (f x).bind fun y => g (x, y)) (s + t) := by
  obtain ⟨r, hr, F, hF, eqF⟩ := hf
  obtain ⟨r', hr', G, hG, eqG⟩ := hg
  have first := hF.comp_proj (f := fun p : X × (Fin r ⊕ Fin r' → F2) => (p.1, fun i => p.2 (.inl i))) (by fun_prop)
  have second := hG.comp_proj (f := fun p : (X × (Fin r ⊕ Fin r' → F2)) × Y => ((p.1.1, p.2), fun i => p.1.2 (.inr i)))
    (by fun_prop)
  refine hasRandomCirc_of_coins (first.share second) (by simp; omega) fun x => ?_
  rw [Law.iid, Law.pi_sumElim]
  simp only [eqF, eqG, law, unif_fun]
  rfl

theorem hasRandomCirc_comp {g : Z → X} (hf : HasRandomCirc f s) (hg : HasCirc g t) : HasRandomCirc (fun z => f (g z)) (s + t) :=
  let ⟨r, hr, _, hF, eq⟩ := hf
  ⟨r, by omega, _, hF.comp ((hg.comp_proj IsProj.id.fst).prodMk (t := 0) IsProj.id.snd.hasCirc), fun z => eq (g z)⟩

theorem hasRandomCirc_copies (ι : Type) [Fintype ι] (hf : HasRandomCirc f s) :
    HasRandomCirc (fun x : ι → X => Law.pi fun i => f (x i)) (Fintype.card ι * s) := by
  obtain ⟨r, hr, F, hF, eq⟩ := hf
  refine hasRandomCirc_of_coins (ι := ι × Fin r) (g := fun p i => F (p.1 i, fun j => p.2 (i, j)))
    (.pi_const fun i => hF.comp_proj (by fun_prop)) (by simpa using Nat.mul_le_mul_left _ hr) fun x => ?_
  rw [Law.iid, Law.pi_uncurry]
  simp only [eq, law, unif_fun, Law.pi_map]
  rfl

/-- Boolean circuits with fair coins. -/
def classicalCircuits : CircuitModel where
  Has := HasRandomCirc
  mono := HasRandomCirc.mono
  ofClassical h := h.mono (by omega)
  bind hf hg := (hasRandomCirc_andThen hf (hasRandomCirc_comp (t := 0) hg IsProj.id.snd.hasCirc)).mono (by omega)
  andThen hf hg := (hasRandomCirc_andThen hf hg).mono (by omega)
  copies ι _ h := (hasRandomCirc_copies ι h).mono (Nat.mul_le_mul_left _ (by omega))

/-- Quantum circuits. Each copy of a circuit has its own copy of the advice. -/
def quantumCircuits {gates : Set QGate} (universal : toffoliHadamard ⊆ gates) (advice : Advice) : CircuitModel where
  Has := HasQCirc gates advice
  mono := HasQCirc.mono
  ofClassical := HasRandomCirc.hasQCirc universal
  bind := HasQCirc.bind universal
  andThen := HasQCirc.bind_withInput universal
  copies ι _ h := by simpa using HasQCirc.piMap universal fun _ : ι => h

end WorstCaseEquivalence
