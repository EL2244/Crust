import Vrf.Vole.Statement.Tests
import Vrf.Vole.QuantumHide.Tests
/-! # Tests beside free hints: a key of 128 bits with a hinted inverse -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Fintype Witness
theorem testsOwn : TestsOwn := fun S R Z G V RG wit s δ wires hw own one => by
  simp only [Wits.answer, Functor.map_map]
  refine Nizk.map_congr_leaves (Nizk.leaves_via (Nizk.leaves_and (hw s).2 own) _) fun y hy => ?_
  rcases y with _ | ⟨w, say⟩
  · rfl
  have h : R.Holds (s, say) w := (hy.1 _ rfl).1
  have fill : wires say (S.cut w) = w := hy.2 _ rfl
  have me : S.cut (wires say (S.cut w)) = S.cut w ∧ R.Holds (s, say) (wires say (S.cut w)) := by rw [fill]; exact ⟨rfl, h⟩
  simp only [Option.bind_some, Option.map_some]
  split
  · next e => subst e; rw [if_pos me, fill]
  · next e => rw [if_neg fun c => e (one _ _ _ me c)]

namespace QHide
/-- The key s, a hint (false) and the inverse t (true) of the first bit x of the key, with t = hint · x and x t = x. -/
def hintQuad {W : Type} (key : Fin 128 → W) (wire : Bool → W) (s : Key) : Bool ⊕ Fin 128 → (W → G.K) → G.K
  | .inl false, x => x (wire true) - x (wire false) * x (key 0)
  | .inl true, x => x (key 0) * x (wire true) - x (key 0)
  | .inr k, x => x (key k) - algebraMap F2 G.K (s k)
abbrev hinted {W : Type} (key : Fin 128 → W) (wire : Bool → W) : Rel G.K W Empty :=
  plain (St := Key) (NH := Empty) (hintQuad key wire) fun _ => nofun
theorem hinted_holds {W : Type} (key : Fin 128 → W) (wire : Bool → W) (s : Key) (a) (w : Bits W) : (hinted key wire).Holds (s, a) w ↔
    w (wire true) = w (wire false) * w (key 0) ∧ w (key 0) * w (wire true) = w (key 0) ∧ w ∘ key = s := by
  have inj := (algebraMap F2 G.K).injective
  refine ⟨fun h => ⟨inj ((sub_eq_zero.1 ((h nofun).1 (.inl false))).trans (map_mul ..).symm),
    inj ((map_mul ..).trans (sub_eq_zero.1 ((h nofun).1 (.inl true)))), funext fun k => inj (sub_eq_zero.1 ((h nofun).1 (.inr k)))⟩,
    fun ⟨a, b, c⟩ _ => ⟨fun
      | .inl false => sub_eq_zero.2 ((congrArg _ a).trans (map_mul ..))
      | .inl true => sub_eq_zero.2 ((map_mul ..).symm.trans (congrArg _ b))
      | .inr k => sub_eq_zero.2 (congrArg (algebraMap F2 G.K) (congrFun c k)), fun _ _ => nofun⟩⟩
abbrev slimHints := G.lean (Fin 128) Bool Empty (Bits (Fin 136)) 8 4
abbrev single := G.whole (Fin 128 ⊕ Bool) Empty Key (Bits (Fin 256)) 8 4
/-- The prover's wires: hint and inverse are the first bit. -/
def fill (δ : Key) : Bits (Fin 128 ⊕ Bool) := Sum.elim δ fun _ => δ 0
/-- The premises of TestsOwn at the statement s, with the prover's witness own, whose cut fits. A test then gives the wires that fit. -/
def OwnMet (S : Shape) (R : Rel S.K S.Wit S.Pad) (own : R.St → Bits S.Wit) (say : R.Say) (wires : Bits S.Label → Bits S.Wit)
    (z s : R.St) : Prop :=
  let wit : Wits R fun _ : Empty => Unit := fun s => pure (if s = z then none else some (own s, say))
  let fits a δ := S.cut (wires δ) = δ ∧ R.Holds (s, a) (wires δ)
  wit.Valid ∧ Leaves (fun y => ∀ x ∈ y, wires (S.cut x.1) = x.1) (wit s) ∧ (∀ a δ δ', fits a δ → fits a δ' → δ = δ') ∧
    fits say (S.cut (own s)) ∧ ∀ δ, wit.answer (V := fun _ : Empty => Unit) (.test s δ) =
      (·.bind fun a => if fits a δ then some (wires δ) else none) <$> wit.answer (.said s)
theorem ownMet {S R own say wires z s} (h : let wit : Wits R fun _ : Empty => Unit := fun s => pure (if s = z then none else some (own s, say))
    let fits a δ := S.cut (wires δ) = δ ∧ R.Holds (s, a) (wires δ)
    wit.Valid ∧ Leaves (fun y => ∀ x ∈ y, wires (S.cut x.1) = x.1) (wit s) ∧ (∀ a δ δ', fits a δ → fits a δ' → δ = δ') ∧
      fits say (S.cut (own s))) : OwnMet S R own say wires z s :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun δ => testsOwn _ _ _ _ _ _ _ s δ (fun _ => wires) h.1 h.2.1 h.2.2.1⟩
/-- At each nonzero key the premises of TestsOwn hold, in the slim proof and on one tree. If the first bit is zero the hint is free, and
the premises of TestsPublic fail in both. -/
def HintsMet : Prop := ∀ s : Key, s ≠ 0 →
  let R := hinted (W := slimHints.Wit) .inl .inr; let R' := hinted (W := single.Wit) (.inr ∘ .inl) (.inr ∘ .inr)
  OwnMet slimHints R fill ((), fun _ _ => ()) fill (0 : Key) s ∧
  OwnMet single R' (fun s => Sum.elim nofun (fill s)) ((), fun _ _ => ()) (fun δ => Sum.elim nofun (fill (δ ∘ .inl))) (0 : Key) s ∧
  (s 0 = 0 → (∀ wires : R.Say → Key → Bits slimHints.Wit, ¬ ∀ a w, R.Holds (s, a) w → wires a (slimHints.cut w) = w) ∧
    ¬ ∀ a w w', R'.Holds (s, a) w → R'.Holds (s, a) w' → single.cut w = single.cut w')
theorem hints_met : HintsMet := fun s hs => by
  have sq (x : F2) : x * x = x := by revert x; decide
  have H (s : Key) a : (hinted (W := slimHints.Wit) .inl .inr).Holds (s, a) (fill s) := (hinted_holds ..).2 ⟨(sq _).symm, sq _, rfl⟩
  have H' (s : Key) a : (hinted (W := single.Wit) (.inr ∘ .inl) (.inr ∘ .inr)).Holds (s, a) (Sum.elim nofun (fill s)) :=
    (hinted_holds ..).2 ⟨(sq _).symm, sq _, rfl⟩
  refine ⟨ownMet ⟨fun s => ⟨trivial, fun y hy => ?_⟩, fun y hy => ?_, fun a δ δ' h h' => ?_, rfl, H s _⟩,
    ownMet ⟨fun s => ⟨trivial, fun y hy => ?_⟩, fun y hy => ?_, fun a δ δ' h h' => ?_, rfl, H' s _⟩, fun z => ⟨fun wires all => ?_, fun all => ?_⟩⟩
  · obtain ⟨n, e⟩ := Option.ite_none_left_eq_some.1 hy
    cases e; exact ⟨H s _, fun _ => n⟩
  · obtain ⟨n, e⟩ := Option.ite_none_left_eq_some.1 hy
    cases e; rfl
  · exact ((hinted_holds ..).1 h.2).2.2.trans ((hinted_holds ..).1 h'.2).2.2.symm
  · obtain ⟨n, e⟩ := Option.ite_none_left_eq_some.1 hy
    cases e; exact ⟨H' s _, fun _ e => n (funext fun k => congrFun e (.inl k))⟩
  · obtain ⟨n, e⟩ := Option.ite_none_left_eq_some.1 hy
    cases e; rfl
  · have e : δ ∘ .inl = δ' ∘ .inl := ((hinted_holds ..).1 h.2).2.2.trans ((hinted_holds ..).1 h'.2).2.2.symm
    exact h.1.symm.trans ((congrArg (fun k => single.cut (Sum.elim nofun (fill k))) e).trans h'.1)
  · have other (b : F2) : (hinted (W := slimHints.Wit) .inl .inr).Holds (s, (), fun _ _ => ()) (Sum.elim s (cond · 0 b)) :=
      (hinted_holds ..).2 ⟨by show (0 : F2) = b * s 0; rw [z, mul_zero], by show s 0 * 0 = s 0; rw [z, mul_zero], rfl⟩
    exact zero_ne_one (congrFun ((all _ _ (other 0)).symm.trans (show wires _ s = _ from all _ _ (other 1))) (.inr false))
  · have other (b : F2) : (hinted (W := single.Wit) (.inr ∘ .inl) (.inr ∘ .inr)).Holds (s, (), fun _ _ => ())
        (Sum.elim nofun (Sum.elim s (cond · 0 b))) :=
      (hinted_holds ..).2 ⟨by show (0 : F2) = b * s 0; rw [z, mul_zero], by show s 0 * 0 = s 0; rw [z, mul_zero], rfl⟩
    exact zero_ne_one (congrFun (all _ _ _ (other 0) (other 1)) (.inr false))
end QHide
end Vrf.Vole
