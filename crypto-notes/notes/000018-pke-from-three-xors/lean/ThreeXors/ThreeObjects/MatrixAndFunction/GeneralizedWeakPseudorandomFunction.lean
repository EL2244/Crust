import ThreeXors.Background.Library
import ThreeXors.IndependentFactors.ShallowCircuit.LabelAndFunctionCircuits
import ThreeXors.ThreeObjects.HintProblem.ReductionsBetweenHintProblems

/-! # Generalized weak pseudorandom functions

Definition 12.31 (`Helped`) and Lemma 12.32(a) and (b). The values of such a function look uniform at a published list
of evaluation points, one for each address. The points need not be uniform, and they may even depend on the key, as long
as each of their bits depends on at most one bit of it.

`HardCircuit` is the hardness of a circuit pair (Definition 16.12), which joins such a function with a hard generalized
hint problem. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs
open Pke.Keys Pke.IndependentFactors

/-- **Definition 12.31.** The function f of a key and an evaluation point is an (A; s, ε)-generalized weak PRF. The
point of the address a is `P ω k a`, which for fixed coins ω is a 1-local function of the key k. Given all the points,
the values of f at them look uniform. -/
def Helped (A : Type) [Finite A] {κ π : ℕ} (f : V κ → V π → F2) (s : ℕ) (ε : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (P : Ω → V κ → A → V π), (∀ ω, IsShift (P ω)) ∧
    (law fun p : Ω × V κ => (P p.1 p.2, fun a => f p.2 (P p.1 p.2 a))) ≈[s, ε]
      law fun p : (Ω × V κ) × (A → F2) => (P p.1.1 p.1.2, p.2)

variable {A A' : Type} [Finite A] [Finite A'] {κ π κ' π' s s' : ℕ} {ε ε' : ℝ} {f : V κ → V π → F2}

/-- The size can be decreased and the advantage increased (Lemma 12.32(a)). -/
theorem Helped.mono (h : Helped A f s ε) (hs : s' ≤ s) (hε : ε ≤ ε') : Helped A f s' ε' :=
  let ⟨Ω, _, _, P, oneLocal, secure⟩ := h
  ⟨Ω, inferInstance, inferInstance, P, oneLocal, secure.mono hs hε⟩

/-- The bound on the advantage is not negative. -/
theorem Helped.nonneg (h : Helped A f s ε) : 0 ≤ ε :=
  let ⟨_, _, _, _, _, secure⟩ := h
  secure.nonneg

/-- Addresses can be dropped: only those in the image of e are kept. -/
theorem Helped.restrict (h : Helped A f s ε) {e : A' → A} (he : Function.Injective e) : Helped A' f s ε := by
  obtain ⟨Ω, _, _, P, oneLocal, secure⟩ := h
  refine ⟨Ω, inferInstance, inferInstance, fun ω k a => P ω k (e a),
    fun ω => .pi fun a => (IsShift.apply (e a)).comp (oneLocal ω), ?_⟩
  -- Drop the other addresses on both sides. What is left of the uniform values is uniform.
  have dropped := secure.map_proj (f := fun y : (A → V π) × (A → F2) => (fun a => y.1 (e a), fun a => y.2 (e a)))
    (by fun_prop)
  rw [law_map, law_map] at dropped
  rwa [← law_comp_snd (fun _ => law_restrict he) fun p : (Ω × V κ) × (A' → F2) => (fun a => P p.1.1 p.1.2 (e a), p.2)]

/-- The addresses can be replaced by any set that is no larger (Lemma 12.32(a)). -/
theorem Helped.of_card_le (h : Helped A f s ε) (le : Nat.card A' ≤ Nat.card A) : Helped A' f s ε :=
  h.restrict <| (Finite.equivFin A).symm.injective.comp <| (Fin.castLE_injective le).comp (Finite.equivFin A').injective

/-- The security in **Lemma 12.32(b).** The key may be read from a longer one by a projection that sends uniform strings
to uniform strings, and the evaluation points may be padded with bits that are ignored. -/
theorem Helped.cast (h : Helped A f s ε) {key : V κ' → V κ} (hkey : IsProj key) (ukey : law key = unif _)
    (hπ : π ≤ π') : Helped A (fun (k : V κ') (x : V π') => f (key k) fun i => x (i.castLE hπ)) s ε := by
  obtain ⟨Ω, _, _, P, oneLocal, secure⟩ := h
  -- The new points are the old ones, padded with zeros.
  let pad (x : V π) : V π' := Function.extend (Fin.castLE hπ) x 0
  have pad_proj : IsProj pad := by unfold pad; fun_prop
  have unpad (x : V π) : (fun i => pad x (i.castLE hπ)) = x := funext fun i => (Fin.castLE_injective hπ).extend_apply ..
  refine ⟨Ω, inferInstance, inferInstance, fun ω k a => pad (P ω (key k) a),
    fun ω => .pi fun a => pad_proj.isShift.comp ((IsShift.apply a).comp ((oneLocal ω).comp hkey.isShift)), ?_⟩
  have padded := secure.map_proj (f := fun y : (A → V π) × (A → F2) => (fun a => pad (y.1 a), y.2))
    (.prodMk (.pi fun a => pad_proj.comp (by fun_prop)) (by fun_prop))
  -- On both sides, the uniform key may just as well be read from a longer one.
  have real : (law fun p : Ω × V κ' => (p.1, key p.2)) = unif _ := law_pair_unif law_id fun _ => ukey
  have ideal : (law fun p : (Ω × V κ') × (A → F2) => ((p.1.1, key p.1.2), p.2)) = unif _ :=
    law_pair_unif real fun _ => law_id
  rw [law_map, law_map, ← law_comp real, ← law_comp ideal] at padded
  simp only [unpad]
  exact padded

/-- The circuit pair Γ is (q; s, ε)-hard, as in **Definition 16.12.** Its pad circuit computes a generalized weak PRF
with q addresses, and the generalized hint problem of its label circuit is not solved. -/
structure HardCircuit {R : ℕ} (Γ : Pass.Circuits R) (q s : ℕ) (ε : ℝ) : Prop where
  pads : Helped (Fin q) (fun k x => Γ.pad.val x k Γ.d Γ.top) s ε
  hints : ¬Solved (fun (p : V Γ.r × V Γ.v) i o => Γ.labels.val p.1 p.2 Γ.e₀ (Γ.out i o)) Γ.v₀ s ε

/-- The size can be decreased and the advantage increased. -/
theorem HardCircuit.mono {R q : ℕ} {Γ : Pass.Circuits R} (h : HardCircuit Γ q s ε) (hs : s' ≤ s) (hε : ε ≤ ε') :
    HardCircuit Γ q s' ε' :=
  ⟨h.pads.mono hs hε, fun solved => h.hints (solved.mono hs hε)⟩

end Pke.WeakPrfs
