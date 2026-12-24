import ThreeXors.Background.Garbling.PointAndPermute
import Foundations.Circuit.Local
import Foundations.Prob.KeyChain
import Foundations.Program.Vectors

/-! # Garbling with a generator that stretches by one bit

Steps 1 and 2 in the proof of Lemma 14.4. Iterating the generator would give long pads, but deep ones. Instead each
label starts a chain of independent keys, and each key gives one bit of the pad. Public links lead from each key to the
next, so the evaluator can follow the chain, while each bit of the garbling stays simple in the coins.

Evaluation is correct, and the garblings of two hidden inputs with the same output are indistinguishable
(`chainGarble_indist`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Garble

/-- The coins: each gate has a permute bit and, for each of its two values, a chain of L + 1 keys. -/
abbrev Chains (n L : ℕ) (Γ : Type) : Type := Γ → F2 × (F2 → Fin (L + 1) → V n)

/-- The public links Λ: L strings for each gate and select bit. -/
abbrev Links (n L : ℕ) (Γ : Type) : Type := Γ → F2 → Fin L → V n

variable {n L c s s' : ℕ} {ε : ℝ} {α X I Γ O : Type} (G : V n → V n × F2) (χ : V L → Pads n Γ) (N : Net X I Γ O)

/-- The coins of the underlying garbling: the permute bits, and the first key of each chain. -/
def firstKeys (κ : Chains n L Γ) : Coins n Γ := fun g => ((κ g).1, fun v => (κ g).2 v 0)

/-- The links of the chains, ordered by select bit. A link is the sum of the next key and the first n output bits of the
generator on the present one. -/
def linksOf (κ : Chains n L Γ) : Links n L Γ := fun g b => links G ((κ g).2 (b + (κ g).1))

/-- The pads that a key yields by following the links. The map χ arranges L bits as pads. -/
def linkedPad (Λ : Links n L Γ) : V n → Pads n Γ := merge N fun g b k => χ (shiftedStream G L (Λ g b) k)

/-- The links, together with the garbling under the pads that they define. -/
def chainGarble (κ : Chains n L Γ) (x : X → F2) (T : I → F2 → Pads n Γ) : Links n L Γ × Garbled n Γ O :=
  (linksOf G κ, garble (linkedPad G χ N (linksOf G κ)) N (firstKeys κ) x T)

/-- Evaluation, with the pads obtained from the keys and the links. -/
def chainEvaluate [Fintype Γ] (y : I → F2) (act : I → Pads n Γ) (E : Links n L Γ × Garbled n Γ O) : O → F2 :=
  evaluate (linkedPad G χ N E.1) N y act E.2

/-- The garbling of a circuit whose public input is fixed to zero. The pads of the public inputs are zero for the value
0, and are further coins for the value 1. -/
def idleGarble (x : X → F2) (q : Chains n L Γ × (I → F2 → Pads n Γ)) : Links n L Γ × Garbled n Γ O :=
  chainGarble G χ N q.1 x fun i v => if v = 0 then 0 else q.2 i v

variable {N} {f : (X → F2) → (I → F2) → O → F2}

/-- Evaluation gives the output of the programmable circuit. -/
theorem chainEvaluate_chainGarble [Fintype Γ] (h : N.Computes f) (y : I → F2) (κ : Chains n L Γ) (x : X → F2)
    (T : I → F2 → Pads n Γ) : chainEvaluate G χ N y (fun i => T i (y i)) (chainGarble G χ N κ x T) = f x y :=
  evaluate_garble _ y h ..

/-- The same for the public input zero. -/
theorem chainEvaluate_idleGarble [Fintype Γ] (h : N.Computes f) (x : X → F2) (q : Chains n L Γ × (I → F2 → Pads n Γ)) :
    chainEvaluate G χ N 0 0 (idleGarble G χ N x q) = f x 0 :=
  chainEvaluate_chainGarble G χ h 0 q.1 x fun i v => if v = 0 then 0 else q.2 i v

/-- The chains are in bijection with the pairs of their first keys and their links, so these are uniform and
independent. -/
private theorem law_linksOf_firstKeys [Finite Γ] :
    (law fun κ : Chains n L Γ => (linksOf G κ, firstKeys κ)) = unif _ := by
  refine law_bijective ((Nat.bijective_iff_injective_and_card _).2 ⟨fun κ κ' same => funext fun g => ?_, ?_⟩)
  · have first := congrFun (congrArg Prod.snd same) g
    have mask : (κ g).1 = (κ' g).1 := (Prod.ext_iff.1 first).1
    refine Prod.ext mask (funext fun v => eq_of_links_eq (G := G) (congrFun (Prod.ext_iff.1 first).2 v) ?_)
    simpa only [linksOf, mask, LinearBits.add_add_cancel_right] using
      congrFun (congrFun (congrArg Prod.fst same) g) (v + (κ' g).1)
  · simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    ring

variable {G χ}

/-- The garblings of two inputs with equal output are indistinguishable, since the pads are pseudorandom once
the links are fixed. -/
theorem chainGarble_indist [Finite I] [Fintype Γ] [Finite O] (h : N.Computes f) (secure : Pseudorandom s ε G)
    (hc : HasCirc G c) (hs : s' + L * (c + n) ≤ s) (hχ : IsProj χ) (onto : law χ = unif _) (y : I → F2)
    (act : I → Pads n Γ) {x x' : X → F2} (same : f x y = f x' y) :
    (law fun q : Chains n L Γ × (I → F2 → Pads n Γ) =>
      chainGarble G χ N q.1 x fun i v => if v = y i then act i else q.2 i v) ≈[s', (2 * Fintype.card Γ * L : ℕ) * ε]
      law fun q : Chains n L Γ × (I → F2 → Pads n Γ) =>
        chainGarble G χ N q.1 x' fun i v => if v = y i then act i else q.2 i v := by
  classical
  let E (x : X → F2) (q : (Links n L Γ × Coins n Γ) × (I → F2 → Pads n Γ)) :=
    (q.1.1, garble (linkedPad G χ N q.1.1) N q.1.2 x fun i v => if v = y i then act i else q.2 i v)
  have coins (x) := (law_comp_fst (fun _ => law_linksOf_firstKeys G) (E x)).trans
    (law_equiv (Equiv.prodAssoc ..).symm (E x)).symm
  refine (coins x).symm ▸ (coins x').symm ▸ Indist.law_prod fun Λ => ?_
  have simulate (x) := (merges_merge N _).garble_indist y act h (fun g b =>
    (secure.shiftedStream hc (s' := s') (by simpa using hs) (Λ g b)).map_proj hχ onto) x
  refine (((simulate x).trans (same ▸ (simulate x').symm)).map_proj (f := (Λ, ·)) (by fun_prop)).mono le_rfl ?_
  push_cast
  linarith

/-- The same indistinguishability for the public input zero, after renaming the coins and the garbling. -/
theorem idleGarble_indist [Finite I] [Fintype Γ] [Finite O] (h : N.Computes f) (secure : Pseudorandom s ε G)
    (hc : HasCirc G c) (hs : s' + L * (c + n) ≤ s) {χ : V L ≃ Pads n Γ} (hχ : IsProj χ) {r k : ℕ}
    (φ : V r ≃ Chains n L Γ × (I → F2 → Pads n Γ)) {ψ : Links n L Γ × Garbled n Γ O → V k} (hψ : IsProj ψ)
    {x x' : X → F2} (same : f x 0 = f x' 0) :
    (law fun ρ => ψ (idleGarble G χ N x (φ ρ))) ≈[s', (2 * Fintype.card Γ * L : ℕ) * ε]
      law fun ρ => ψ (idleGarble G χ N x' (φ ρ)) := by
  rw [law_equiv φ fun q => ψ (idleGarble G χ N x q), law_equiv φ fun q => ψ (idleGarble G χ N x' q)]
  exact (chainGarble_indist h secure hc hs hχ (law_bijective χ.bijective) 0 0 same).map_proj hψ

end Pke.Garble
