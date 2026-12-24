import ThreeXors.Background.Garbling.ChainsOfKeys
import ThreeXors.Background.Garbling.CostOfGarbling

/-! # The cost of garbling with chains of keys

The sizes in Steps 1 and 2 of the proof of Lemma 14.4. The garbling has small branching programs if the generator does,
however long the chains are (`hasProgs_chainGarble`). Evaluation, which follows the chains, has a circuit of polynomial
size (`hasCirc_chainEvaluate`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Garble

variable {n L c : ℕ} {α X I Γ O : Type} {G : V n → V n × F2} {χ : V L → Pads n Γ} [Finite X] [Finite I]

/-- If the generator has branching programs of size c, then the links and the garbling have programs of size 4c + 63.
Each link and each bit of a pad uses one value of the generator, at a key from one of two chains. -/
theorem hasProgs_chainGarble [Bits α] [Finite Γ] [Finite O] (hG : HasProgs G c) (hχ : IsProj χ) (N : Net X I Γ O)
    {κ : α → Chains n L Γ} {x : α → X → F2} {T : α → I → F2 → Pads n Γ} (hκ : IsProj κ) (hx : IsProj x)
    (hT : IsProj T) : HasProgs (fun p => chainGarble G χ N (κ p) (x p) (T p)) (4 * c + 63) := by
  have value (g a t) : HasProgs (fun p => G ((κ p g).2 a t)) (c + 1) := (hG.comp_affine (by fun_prop)).mono c.le_succ
  have select (g) (b : F2) : HasProgs (fun p => b + (κ p g).1) 1 := IsAffine.hasProgs (by fun_prop)
  refine .prodMk (.pi fun g => .pi fun b => ?_) ?_
  -- The links with a given select bit come from one of two chains, as the permute bit decides.
  · refine (HasProgs.cases (f := fun a p => links G ((κ p g).2 a)) (select g b) fun a => .pi fun t =>
      (IsProj.id.fst.comp_progs (value g a t.castSucc) (by omega)).add
        (IsAffine.hasProgs (f := fun p => (κ p g).2 a t.succ) (by fun_prop))).mono ?_
    simp only [ZMod.card, len_F2]
    omega
  -- So do the pads, whose bits are single output bits of the generator at the keys of the chain.
  · have pads (g b) := HasProgs.cases (f := fun a p => χ fun t => (G ((κ p g).2 a t.castSucc)).2) (select g b)
      fun a => hχ.comp_progs (.pi fun t => IsProj.id.snd.comp_progs (value g a t.castSucc) (by omega)) (by omega)
    simp only [← shiftedStream_links] at pads
    refine (hasProgs_garble_of_merges (fun _ => merges_merge N _) pads (by unfold firstKeys; fun_prop) hx hT).mono ?_
    simp only [ZMod.card, len_F2]
    omega

omit [Finite X] [Finite I] in
/-- The size of a circuit for evaluation. A pad costs L(c + n) gates, for L steps along its chain. -/
theorem hasCirc_chainEvaluate [Fintype Γ] [Fintype O] (hc : HasCirc G c) (hχ : IsProj χ) (N : Net X I Γ O)
    (y : I → F2) (act : I → Pads n Γ) : HasCirc (chainEvaluate G χ N y act)
      (Fintype.card Γ * (Fintype.card Γ * (1 + n) * (8 * (L * (c + n)) + 24)) + Fintype.card O) := by
  refine hasCirc_evaluate_of_input (localCirc_merge N (pads := fun (E : Links n L Γ × Garbled n Γ O) g b k =>
    χ (shiftedStream G L (E.1 g b) k)) fun g b => HasCirc.localCirc ?_) N y act IsProj.id.snd
  simpa using hχ.comp_circ ((hasCirc_shiftedStream hc).comp_proj
    (f := fun p : (Links n L Γ × Garbled n Γ O) × V n => (p.1.1 g b, p.2)) (by fun_prop))

end Pke.Garble
