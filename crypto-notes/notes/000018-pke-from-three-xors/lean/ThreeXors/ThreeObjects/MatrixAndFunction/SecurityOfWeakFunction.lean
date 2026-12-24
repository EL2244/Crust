import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.IndependentFactors.RunningTime.RelabeledSetSystems
import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThinTables.RunningTime.ListingTreePaths
import ThreeXors.ThreeObjects.MatrixAndFunction.DepthOfWeakFunction
import ThreeXors.ThreeObjects.MatrixAndFunction.GeneralizedWeakPseudorandomFunction

/-! # The security of the weak pseudorandom function

From the proof of Theorem 17.2(b). The evaluation point of an address lists the pointers and function indices of that
output in each of the ν composed generators. So the values of `lookupPrf` at these points are the outputs of the sum of
the generators, which look uniform. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.LocalGenerators
open Pke.WeakPrfs

/-- If the sum of ν composed generators is pseudorandom given their public indices, then `lookupPrf` is a generalized
weak PRF. Its coins are the public indices. The evaluation points do not depend on the key, and the reduction computes
them with νc gates. -/
theorem lookupPrf_secure {K La b ν κ π n p c s s' : ℕ} {ε : ℝ} {G : ComposedMap (Fin p) (Fin K) (Fin La) b n}
    (hH : HasCirc G.pointersAndIndices c)
    (secure : Pseudorandom s ε fun ω : (Fin ν → V p) × (Fin ν → V b → F2) => (ω.1, G.sumOfCopies ω.1 ω.2))
    (hs : s' + ν * c ≤ s) (e₁ : Fin ν × V b ≃ Fin κ) (e₂ : Fin ν × (Fin K × V b ⊕ Fin La) ≃ Fin π) :
    Helped (V n) (lookupPrf G.Φ e₁ e₂) s' ε := by
  -- The evaluation points rearrange the pointers and function indices of the copies.
  let arrange (H : Fin ν → (V n → Fin K → V b → F2) × (V n → V La)) (x : V n) (j : Fin π) : F2 :=
    Sum.elim (fun q => (H (e₂.symm j).1).1 x q.1 q.2) ((H (e₂.symm j).1).2 x) (e₂.symm j).2
  let points (w : Fin ν → V p) := arrange fun i => G.pointersAndIndices (w i)
  have arrange_proj : IsProj arrange := .pi fun x => .pi fun j => by
    rcases (e₂.symm j).2 with q | l <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have copy (i : Fin ν) : HasCirc (fun y : (Fin ν → V p) × (V n → F2) => G.pointersAndIndices (y.1 i)) c :=
    hH.comp_proj (by fun_prop)
  have copies : HasCirc (fun (y : (Fin ν → V p) × (V n → F2)) i => G.pointersAndIndices (y.1 i)) (ν * c) :=
    (HasCirc.pi_const copy).mono (by simp)
  have points_circ : HasCirc (fun y : (Fin ν → V p) × (V n → F2) => (points y.1, y.2)) (ν * c) :=
    ((arrange_proj.comp_circ copies).prodMk (IsProj.id.snd.hasCirc (s := 0)) :)
  -- At these points the function takes the values of the sum.
  have values (w : Fin ν → V p) (k : V κ) (x : V n) :
      lookupPrf G.Φ e₁ e₂ k (points w x) = G.sumOfCopies w (fun i c => k (e₁ (i, c))) x := by
    simp [lookupPrf, points, arrange, ComposedMap.pointersAndIndices, ComposedMap.sumOfCopies, ComposedMap.outputBits,
      inner_indicatorVec]
  -- A uniform key consists of uniform seeds, and on the uniform side it is not used.
  have seeds : (law fun (k : V κ) i c => k (e₁ (i, c))) = unif _ :=
    law_bijective ((e₁.symm.arrowCongr (.refl F2)).trans (Equiv.curry ..)).bijective
  have unused : (law fun q : ((Fin ν → V p) × V κ) × (V n → F2) => (q.1.1, q.2)) = unif _ :=
    law_pair_unif ((law_fst fun w : Fin ν → V p => w).trans law_id) fun _ => law_id
  have close := (secure.comp_key (law_pair_unif law_id fun _ => seeds)).coins_circ points_circ hs
  rw [← law_comp unused fun y => (points y.1, y.2)] at close
  refine ⟨Fin ν → V p, inferInstance, inferInstance, fun w _ => points w, fun w => IsShift.const _, ?_⟩
  simp only [values]
  exact close

end Pke.LocalGenerators
