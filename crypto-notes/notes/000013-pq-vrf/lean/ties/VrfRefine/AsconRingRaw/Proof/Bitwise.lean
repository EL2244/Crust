import VrfRefine.AsconRingRaw.Proof.Cells
/-! # A cutter that only moves bits

The cases are those of AsconRingHash.cut, with the spare bits named. -/
noncomputable section
namespace VrfRefine.AsconRingRaw
open Aeneas Aeneas.Std Classical ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Core
open Common hiding Out
open VrfRefine.AsconRing hiding Family Owns Asks truth AnyKey Honest Secret tables logged reaches Unbiased
open VrfRefine.AsconRingHash hiding tables table back cut
open VrfRefine.AsconRingHash (tables)
open VrfRefine.Raw (Mean Under)
open Vrf.Vole (val val_map val_each)
def Moves (b : Hash) : Prop := ∃ (U E : Type) (_ : Fintype U) (_ : Fintype E) (_ : Nonempty U) (_ : Nonempty E)
  (s : (Fin b.calls → U) ≃ b.Read × E) (e : ∀ j x, use b j = some x → (Fin 76992 → Bool) ≃ U), (Hit b → ∀ F fill t,
    (∀ j x h, t j = e j x h (bits (F x.string))) → (s t).1 = val (AsconRingHash.table F .Shake fill) b.model) ∧
  ∀ (x : Fin b.calls → Use) (h : ∀ j, use b j = some (x j)), ∃ (I J : Type) (p : I → Fin b.calls × Fin 76992)
    (q : J → Fin b.calls × Fin 76992) (u : b.Read ≃ (I → Bool)) (v : E ≃ (J → Bool)), ∀ f : _ → _ → Bool,
      let y := s fun j => e j (x j) (h j) (f j); (u y.1 = fun i => f (p i).1 (p i).2) ∧ v y.2 = fun i => f (q i).1 (q i).2
theorem moves_of {b : Hash} (x : Fin b.calls → Use) (hx : ∀ j, use b j = some (x j)) {B : Type} {p : B → Fin b.calls × Fin 76992}
    (hp : Function.Injective p) (e : (B → Bool) ≃ b.Read)
    (h : ∀ F fill, val (AsconRingHash.table F .Shake fill) b.model = e fun i => sb (F (x (p i).1).string) (p i).2) : Moves b :=
  ⟨Fin 76992 → Bool, {i // i ∉ Set.range p} → Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    (Equiv.curry ..).symm.trans ((Equiv.piEquivPiSubtypeProd (· ∈ Set.range p) _).trans
      (.prodCongr (((Equiv.ofInjective p hp).arrowCongr (.refl _)).symm.trans e) (.refl _))), fun _ _ _ => .refl _,
    fun _ F fill _ ht => (congrArg e (funext fun _ => congrFun (ht _ _ (hx _)) _)).trans (h F fill).symm,
    fun _ _ => ⟨_, _, p, Subtype.val, e.symm, .refl _, fun _ => ⟨e.symm_apply_apply _, rfl⟩⟩⟩
theorem moves_one {b : Hash} (j : Fin b.calls) (x : Use) (hx : ∀ j, use b j = some x) {r : ℕ → b.Read} {a c k} (h : Picks r a c)
    (hk : c ≤ 8 * k) (hk' : c ≤ 76992) (e : ∀ F fill, val (AsconRingHash.table F .Shake fill) b.model = r (lead (F x.string) k)) : Moves b :=
  let ⟨_, p, e', hp, hr, h⟩ := h
  moves_of (p := fun i => (j, ⟨p i, (hr i).2.trans_le hk'⟩)) (fun _ => x) hx (fun _ _ h => hp (congrArg (·.2.val) h)) e'
    fun F fill => by rw [e, h]; exact congrArg e' (funext fun i => lead_bit _ ((hr i).2.trans_le hk))
theorem moves_none {b : Hash} (j : Fin b.calls) (s : (Fin b.calls → b.Read) ≃ b.Read) (hx : ∀ j, use b j = none) (h : ¬ Hit b) : Moves b :=
  ⟨b.Read, Unit, inferInstance, inferInstance, inferInstance, inferInstance, s.trans (Equiv.prodPUnit _).symm,
    fun j _ e => (nomatch (hx j).symm.trans e), fun c => absurd c h, fun _ e => nomatch (hx j).symm.trans (e j)⟩
theorem moves (b : Hash) : Moves b := by
  have dig := picks_word 0 256
  rcases b with (R | ⟨j, σ, l⟩) | ⟨⟨x, m, v, r⟩ | ⟨σ, c, γ⟩, d⟩ |
    ⟨_ | _ | _ | ⟨σ, p, s⟩ | ⟨σ, i, j, s⟩ | ⟨σ, _ | _, e, l⟩ | _ | _ | _ | _ | d | _ | d | ⟨d, c⟩ | _, hz⟩
  case inner.inl | inner.inr | outer.inl | outer.inr | rest.second | rest.third =>
    exact moves_one (k := 32) (0 : Fin 1) _ (fun _ => rfl) dig le_rfl (by decide) fun _ _ => rfl
  case rest.node =>
    by_cases c : p < 22528
    · exact moves_one (k := 32) (0 : Fin 1) _ (fun _ => dif_pos c) picks_node le_rfl (by decide) fun _ _ => dif_pos c
    · exact moves_none (0 : Fin 1) (.funUnique (Fin 1) _) (fun _ => dif_neg c) fun h => c (h _ rfl)
  case rest.leaf => exact moves_one (k := 208) (0 : Fin 1) _ (fun _ => rfl) picks_leaf le_rfl (by decide) fun _ _ => rfl
  case rest.label.none => exact moves_one (k := 8) (0 : Fin 1) _ (fun _ => rfl) picks_label (by decide) (by decide) fun _ _ => rfl
  case rest.label.some => exact moves_none (0 : Fin 1) (.funUnique (Fin 1) _) (fun _ => rfl) fun h => nomatch h _ rfl
  case rest.one =>
    obtain ⟨B, p, e, hp, h⟩ := eight_bits (k := 16 * 4812) picks_matrix (by decide) (by decide)
    exact moves_of (fun j => .challenge false j d) (fun _ => rfl) hp e fun F _ => h fun j => F (Use.challenge false j d).string
  case rest.chi =>
    obtain ⟨B, p, e, hp, h⟩ := eight_bits (k := 16 * 2544) picks_weights (by decide) (by decide)
    exact moves_of (fun j => .challenge true j d) (fun _ => rfl) hp e fun F _ => h fun j => F (Use.challenge true j d).string
  case rest.grind =>
    exact moves_one (k := 24) (0 : Fin 1) _ (fun _ => rfl) ((picks_chal.prod (picks_fin 121 16) (by decide) (by decide)).map
      (.prodComm ..)) (by decide) (by decide) fun _ _ => rfl
  case rest.delta =>
    exact ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance, (Equiv.ofUnique (Fin 0 → Unit) Unit).trans (Equiv.prodPUnit _).symm,
      fun j => j.elim0, fun _ _ _ _ _ => rfl, fun _ _ => ⟨Empty, Empty, nofun, nofun, .ofUnique Unit _, .ofUnique _ _,
        fun _ => ⟨Subsingleton.elim .., Subsingleton.elim ..⟩⟩⟩
  all_goals exact moves_none (0 : Fin 1) (.funUnique (Fin 1) _) (fun _ => rfl) fun h => h _ rfl
theorem bitwise : ∃ κ : Cutter, κ.Bitwise := by
  choose U E _ _ _ _ s e h k using moves
  refine ⟨⟨⟨U, E, s⟩, e, fun F t ht => ?_⟩, k⟩
  let β := blocks ⟨U, E, s⟩
  let fill : (z : Point) → z.Ans := fun z => if h : ∀ τ, δ.ι.e τ ≠ z then val t (β.run (.rest ⟨z, h⟩)) else Classical.arbitrary _
  refine ⟨fill, funext fun z => congrArg (val · (δ.run z)) (funext fun y => ?_)⟩
  by_cases c : Hit y
  · rw [Blocks.run, val_map, val_each]
    exact (read_model _ y).symm.trans (congrArg (β.read y) (h _ (hit_home c) F fill _ (ht _)).symm)
  · obtain ⟨⟨z, hz⟩, rfl, k⟩ : ∃ z, y = .rest z ∧ ¬ Called z.1 := by simpa using c
    exact (separates.2.2 F .Shake fill z k).trans (dif_pos hz)
end VrfRefine.AsconRingRaw
