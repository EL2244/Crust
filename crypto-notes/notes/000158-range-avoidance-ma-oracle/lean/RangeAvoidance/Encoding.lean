import RangeAvoidance.Encoding.LocalRule
import RangeAvoidance.Fields.Field

/-!
# The encoding (Lemma 8.8)

Whatever can be computed in layers has an encoding that is itself computed in layers, and from which Arthur can read the
result without trusting Merlin. The history of the computation obeys a local rule, and every table that obeys this rule
is the history of some input. So the proof of proximity for local rules applies.

The paper proves this for the power sums alone. It also shows that a string decodes to at most one labeling, which the
search turns out not to need.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

/-- The powers of the root are a basis of the field of an irreducible polynomial. -/
theorem independent_root_pow {r : ℕ} (f : Modulus r) : Independent (fun i => Residue.root f.1 ^ i) r :=
  linearIndependent_iff_injective_fintypeLinearCombination.2 (ofCoordinates_bijective f.1).1

variable {α : Type} {e : α → Tree} {h : α → ℕ} {β γ : α → Type} [∀ p, Coded (β p)] [∀ p, Coded (γ p)]

theorem arithmetic_root_pow {r : α → ℕ} {f : ∀ p, Modulus (r p)} (hr : PTime e r) (hf : PTime e f) :
    Arithmetic e fun p i => Residue.root (f p).1 ^ i :=
  ⟨padd_residue hf.subtypeVal, pmul_residue hf.subtypeVal, GF.ptime_inv hf.weaken .var,
    .pow (pmul_residue hf.subtypeVal.weaken) (ptime_residue_root hf.subtypeVal fun p => (f p).pos).weaken .var,
    r, fun _ => Residue.bits, fun p => Residue.ofBits (f p).1, hr, ptime_residue_bits .var, ptime_residue_ofBits .var,
    fun _ => Residue.ofBits_bits⟩

/-- All the layers of a computation, side by side, are computed in layers. -/
theorem Layers.Efficient.history {L : ∀ p, Layers (h p) (β p)} (hL : Layers.Efficient e L) (hh : PTime e h) :
    InLayers e fun p T a (l : Fin ((L p).depth + 1)) => (L p).run T l.val a :=
  have each := hL.pull (e' := ext e fun p => Fin ((L p).depth + 1)) Sigma.fst ptree_ext
  .pi (F := fun p (l : Fin ((L p).depth + 1)) T => (L p).run T l.val)
    (Layers.Efficient.inLayers (L := fun x : Σ p, Fin ((L p).depth + 1) => { L x.1 with depth := x.2.val })
      ⟨each.width, by dsimp only; ptime, each.start, each.rule⟩) hh (.fin hL.depth.succ)

/-- **The proof of proximity.** A map that is computed in layers has an encoding. -/
theorem InLayers.encodable {F : ∀ p, (Str (h p) → β p) → Str (h p) → γ p} {fields : ∀ p, Moduli (h p + 8)}
    (hF : InLayers e F) (hh : PTime e h) (hfields : PTime e fields) (hβ : Packed e β) : Encodable e F := by
  obtain ⟨L, finish, hL, hfinish, right⟩ := hF
  have ⟨_, _, _, _⟩ := hL
  have (p : α) : Nonempty (β p) := hβ.exists_ptime.elim fun x _ => ⟨x p⟩
  have field : PTime e fun p => fields p ⟨h p + 2, by omega⟩ := .app fields _ hfields (by ptime)
  refine encodable_of_rule (arithmetic_root_pow (r := fun p => h p + 3) (by ptime) field) hh
    (fun _ => independent_root_pow _) (by ptime) ((InLayers.id hh hβ).pair (hL.history hh) hh)
    (fun p a v => (v none).2 0 = (L p).start (v none).1 ∧
      ∀ l : Fin (L p).depth, (v none).2 l.succ = (L p).rule l.val a fun j => (v j).2 l.castSucc)
    (fun p x => finish p (x.2 (Fin.last _))) (by ptime) (by ptime)
    (fun p T a => by rw [around_none]; exact ⟨rfl, fun _ => rfl⟩) right fun p u obeys => ⟨fun a => (u a).1, fun a => ?_⟩
  simp only [around_none] at obeys
  have history (l : Fin ((L p).depth + 1)) : ∀ a, (u a).2 l = (L p).run (fun a => (u a).1) l.val a := by
    induction l using Fin.induction with
    | zero => exact fun a => (obeys a).1
    | succ l ih => exact fun a => ((obeys a).2 l).trans (congrArg _ (funext fun _ => ih _))
  rw [history, ← right]
  rfl

end RangeAvoidance
