import AnyHardCode.Advice.Derivation.Claims
import AnyHardCode.Calculus.Hybrids
import AnyHardCode.Protocol.Sessions

/-! # Whoever reads the first line can tell two copies apart

The first line is a conjunction of claims about cosets. By a hybrid argument, an eavesdropper who reads it can read the alphabet
of one of them. This gives a test that sees only the orbit of an object under the group of that coset, and yet tells `x` from
one of its copies. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv Finset PermGroups

variable {V X : Type} [Fintype V] [DecidableEq V] [Coded V] [MulAction (Perm V) X] [Finite X] [Coded X]

/-- The claims of cosets that are not empty, with their alphabets written out. -/
@[efficient] abbrev firstLine (x : X) (𝓔 : Finset (Set (Perm V))) : Line F2 :=
  ⋀ E : 𝓔, literal F2 (groupOf E.1) x ((pick E.1)⁻¹ • x)

open Classical in
/-- The test for the coset `E` and the secret `v`. It plants `y` in the alphabet of `E`, and simulates a session around it. -/
@[efficient] def plant (x : X) (𝓔 : Finset (Set (Perm V))) (simulate : (firstLine x 𝓔).Data → Law (List Word × F2))
    (E : Set (Perm V)) (v : F2) (y : X) : Law (List Word × F2) :=
  if mem : E ∈ 𝓔 then
    (hybrid (fun E : 𝓔 => groupOf E.1) (.all F2 𝓔) (fun _ => x) (fun E => (pick E.1)⁻¹ • x) univ ⟨E, mem⟩ y v).bind simulate
  else .pure ([], 0)

variable {x : X} {𝓔 : Finset (Set (Perm V))} {simulate : (firstLine x 𝓔).Data → Law (List Word × F2)}

theorem firstLine_eq (nonempty : ∀ E ∈ 𝓔, E.Nonempty) : firstLine x 𝓔 = claims x 𝓔 :=
  congrArg Line.all (funext fun E => (claim_eq x (nonempty _ E.2)).symm)

theorem plant_smul {E : Set (Perm V)} {k : Perm V} (mask : k ∈ groupOf E) (v : F2) (y : X) :
    plant x 𝓔 simulate E v (k • y) = plant x 𝓔 simulate E v y :=
  dite_congr rfl (fun _ => congrArg (Law.bind · simulate) (hybrid_copy (by exact ⟨⟨k, mask⟩, rfl⟩) v)) fun _ => rfl

/-- If Eve reads the first line, whose cosets lie in `H`, then some test is not constant on the orbit of `x` under `H`. -/
theorem exists_gap {H : Subgroup (Perm V)} (inside : ∀ E ∈ 𝓔, pick E ∈ H) {eve : Eve} {ε : ℝ} (nonneg : 0 ≤ ε)
    (reads : 2 * #𝓔 * ε <
      eve.success (((firstLine x 𝓔).write 1).bind simulate) - eve.success (((firstLine x 𝓔).write 0).bind simulate)) :
    ∃ E ∈ 𝓔, ∃ v, ∃ g ∈ H, ∃ h ∈ H,
      ε ≤ eve.success (plant x 𝓔 simulate E v (g • x)) - eve.success (plant x 𝓔 simulate E v (h • x)) := by
  obtain ⟨⟨E, mem⟩, -, v, noticed⟩ := exists_noticed (K := univ) (Gate.shares_all.2 fun _ => rfl) (by simp) nonneg
    (fun μ => eve.success (μ.bind simulate)) (by rwa [Fintype.card_coe])
  have copy := H.inv_mem (inside E mem)
  refine ⟨E, mem, v, ?_⟩
  simp only [plant, dite_eq_left mem]
  rcases le_abs.1 noticed with gap | gap
  · exact ⟨_, copy, 1, H.one_mem, by rwa [one_smul]⟩
  · exact ⟨1, H.one_mem, _, copy, by rwa [one_smul, ← neg_sub]⟩

end AnyHardCode.Advice
