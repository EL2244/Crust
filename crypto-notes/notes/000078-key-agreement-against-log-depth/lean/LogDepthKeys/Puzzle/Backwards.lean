import LogDepthKeys.Puzzle.Chain
import LogDepthKeys.Chain.Links
import Shared.Probability.Basic

/-!
# Solving the puzzle computes the hard function (Section 2.4)

The reduction makes the puzzle backwards. It describes the secret as a label, describes a preimage of it by one step of
garbling, and picks the published string at random, which describes the output before. It ends at labels of linear
forms, which it can compute.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Matrix

variable {Z : Type} {ℓ m u n r : ℕ}

/-- Renaming the entries of both lists. -/
theorem IsLink.reindex {ι ι' κ κ' : Type} [Finite ι] [Finite ι'] [Finite κ] [Finite κ'] {ψ : ι → Z → F2}
    {φ : κ → Z → F2} {d : (κ → F2) → ι → F2} (h : IsLink ψ φ d) (e : ι' ≃ ι) (e' : κ' ≃ κ) :
    IsLink (ψ ∘ e) (φ ∘ e') fun x => d (x ∘ e'.symm) ∘ e := by
  obtain ⟨preimage, uniform, garble⟩ := h
  refine ⟨fun a => (preimage (a ∘ e.symm)).map (· ∘ e'), ?_, fun pairs => ?_⟩
  · rw [← law_equiv (e'.symm.arrowCongr (.refl F2)), ← law_bijective (e.symm.arrowCongr (.refl F2)).bijective]
    simpa [Equiv.arrowCongr, Function.comp_def] using congrArg (Law.map · fun s => (s.1 ∘ e, s.2 ∘ e')) uniform
  · obtain ⟨ν, hν⟩ := garble (pairs ∘ e.symm)
    refine ⟨ν.map (· ∘ e'), fun z => ?_⟩
    have old : labels (ψ ∘ e) pairs z ∘ e.symm = labels ψ (pairs ∘ e.symm) z := funext fun _ => by simp [labels]
    simp only [old, ← hν, Law.map_map]
    rfl

variable [Fintype Z]

namespace Chain

/-- The secret is uniform, and the puzzle can be drawn afterwards from `given`. If the secret is described as labels of
the `ψ j`, that can be done with no knowledge of `z`, by drawing an affine function of `z`. -/
def SamplesBackwards (C : Chain m) (ψ : Fin m → (Z → F2) → F2) : Prop :=
  ∃ given : Str m → Law (Str C.length),
    (law fun x => (C.secret x, C.publish x)) = ((unif (Str m)).bind fun a => (given a).map (a, ·)) ∧
    ∀ pairs, ∃ ν : Law (Fin C.length → (Z → F2) × F2),
      ∀ z, (ν.map fun A i => (A i).1 ⬝ᵥ z + (A i).2) = given (labels ψ pairs z)

variable {C : Chain ℓ} {ψ : Fin ℓ → (Z → F2) → F2} {ψ' : Fin m → (Z → F2) → F2}

/-- Labels of linear forms can be published as they are. -/
theorem samplesBackwards_first (linear : ∀ j, ∃ c : Z → F2, ∀ z, ψ j z = c ⬝ᵥ z) :
    (first ℓ id).SamplesBackwards ψ := by
  choose c hc using linear
  exact ⟨Law.pure, rfl, fun pairs => ⟨.pure fun j => ((pairs j).1 • c j, (pairs j).2), fun z =>
    congrArg Law.pure (funext fun j => by simp [labels, hc])⟩⟩

/-- One step back along the chain. -/
theorem SamplesBackwards.link (h : C.SamplesBackwards ψ) {d : Str ℓ → Str m} (hd : IsLink ψ' ψ d) :
    (link ℓ C d).SamplesBackwards ψ' := by
  obtain ⟨given, joint, affine⟩ := h
  obtain ⟨preimage, uniform, garble⟩ := hd
  -- Given the new string `x`, pick the published string `p` at random. This forces the old secret to be `x + p`.
  let rest (x : Str ℓ) := (unif (Str ℓ)).bind fun p => (given (x + p)).map (Fin.append · p)
  have forced (x : Str ℓ) : (law fun old => Fin.append (C.publish old) (x + C.secret old)) = rest x :=
    calc _ = (unif (Str ℓ)).bind fun a => (given a).map (Fin.append · (x + a)) :=
          congrArg (Law.map · fun s => Fin.append s.2 (x + s.1)) joint
      _ = _ := by
        conv_lhs => rw [← law_add_left x]
        simp only [law_bind, add_add_cancel_left, rest]
  refine ⟨fun a => (preimage a).bind rest, ?_, fun pairs => ?_⟩
  · refine Eq.trans ?_ (congrArg (Law.bind · fun s => (rest s.2).map (s.1, ·)) uniform)
    rw [← law_equiv (Fin.appendEquiv C.length ℓ), law_prod', law_bind]
    refine Law.bind_congr _ fun x => ?_
    refine Eq.trans (congrArg law (funext fun old => ?_)) (congrArg (Law.map · (d x, ·)) (forced x))
    exact Prod.ext (secret_link C d old x) (publish_link C d old x)
  · choose ν hν using affine
    obtain ⟨newPairs, h⟩ := garble pairs
    -- A label plus a known bit is still a label.
    have shifted (q z p) : labels ψ q z + p = labels ψ (fun j => ((q j).1, (q j).2 + p j)) z :=
      funext fun j => by simp only [labels, Pi.add_apply, add_assoc]
    refine ⟨newPairs.bind fun q => (unif (Str ℓ)).bind fun p =>
      (ν fun j => ((q j).1, (q j).2 + p j)).map (Fin.append · fun j => (0, p j)), fun z => ?_⟩
    simp only [← h z, Law.bind_map, Law.map_bind, rest, shifted, ← hν, Law.map_map]
    refine Law.bind_congr _ fun q => Law.bind_congr _ fun p => Law.map_congr _ fun A => ?_
    exact funext (Fin.addCases (by simp) (by simp))

/-- The reduction declares the secret to be `f z + γ`. The result is distributed exactly as an honest puzzle. -/
theorem SamplesBackwards.disguises {C : Chain 1} {f : (Z → F2) → F2} (h : C.SamplesBackwards fun _ => f) :
    Disguises C.puzzle f 0 := by
  obtain ⟨given, joint, affine⟩ := h
  choose ν hν using affine
  refine ⟨(unif (Str 1)).bind fun γ => (ν fun j => (1, γ j)).map fun A =>
    (of fun i => (A i).1, fun i => (A i).2, γ 0), fun z => .of_eq ?_ le_rfl⟩
  refine Eq.trans ?_ (congrArg (Law.map · fun s => (s.2, s.1 0)) joint).symm
  have label (γ : Str 1) : (fun _ => f z) + γ = labels (fun _ => f) (fun j => (1, γ j)) z :=
    funext fun _ => by simp [labels]
  conv_rhs => rw [← law_add_left (Ω := Str 1) fun _ => f z]
  simp only [law_bind, Law.bind_map]
  refine Law.bind_congr _ fun γ => ?_
  rw [congrArg given (label γ), ← hν]
  rfl

end Chain

/-- The decoders of the companion note 000121 make a puzzle. We put one more link in front, whose decoder is the identity. -/
theorem HasChain.exists_chain {J : Type} [Fintype J] {ψ : J → (Z → F2) → F2} (h : HasChain 1 u n r ψ) (e : Fin m ≃ J) :
    ∃ C : Chain m, C.links = r + 1 ∧ C.length ≤ (r + 1) * 2 ^ n ∧ C.Shallow u ∧ C.SamplesBackwards (ψ ∘ e) := by
  induction h generalizing m with
  | linear few linear =>
    exact ⟨.first m id, rfl, by simpa [← Fintype.card_congr e] using few, .coord,
      Chain.samplesBackwards_first fun j => linear (e j)⟩
  | @link r J κ _ _ ψ φ d _ link decoder chain ih =>
    have few : Fintype.card κ ≤ 2 ^ n := by cases chain <;> assumption
    let e' := (Fintype.equivFin κ).symm
    obtain ⟨C, links, length, shallow, backwards⟩ := ih e'
    exact ⟨.link _ C fun x j => d (x ∘ e'.symm) (e j, 0), congrArg (· + 1) links,
      (Nat.add_le_add length few).trans_eq (Nat.succ_mul ..).symm,
      ⟨shallow, fun j => (decoder _).comap _ (Set.forall_mem_range.2 fun i => ⟨e'.symm i, rfl⟩)⟩,
      backwards.link (link.reindex (e.trans (Equiv.prodUnique J _).symm) e')⟩

end LogDepthKeys
