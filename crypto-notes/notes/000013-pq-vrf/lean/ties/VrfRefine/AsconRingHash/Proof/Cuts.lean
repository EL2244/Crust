import VrfRefine.AsconRingHash.Proof.Reads
/-! # The tables at the calls of Setup.called -/
noncomputable section
namespace VrfRefine.AsconRingHash
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math VrfRefine.AsconRing
open Common (Bytes)
open Refine.Mldsa (read)
abbrev Hit (b : Hash) : Prop := ∀ z, b = .rest z → Called z.1
theorem back_use {b j x} (h : use b j = some x) : ∃ k, back (x, 121) = .inr (.inr ⟨b, k⟩) := by
  rcases b with (R | ⟨j, σ, l⟩) | ⟨⟨x, m, v, r⟩ | ⟨σ, c, γ⟩, d⟩ |
    ⟨_ | _ | _ | ⟨σ, p, s⟩ | ⟨σ, i, j, s⟩ | ⟨σ, _ | _, e, l⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _, hz⟩
  case outer.inl =>
    obtain ⟨d, rfl⟩ : ∃ d', d = fun _ => d' := ⟨d (0 : Fin 1), funext fun i : Fin 1 => congrArg d (Subsingleton.elim (α := Fin 1) _ _)⟩
    cases h; exact ⟨_, rfl⟩
  case rest.node =>
    by_cases c : p < 22528
    · cases (dif_pos c).symm.trans h; exact ⟨_, dif_pos c⟩
    · cases (dif_neg c).symm.trans h
  case rest.leaf =>
    cases h; exact ⟨_, (dif_neg (spotOf_bounds _).1.not_gt).trans (congrArg (leafCall σ s) (leafAt_spotOf ⟨i, _⟩))⟩
  all_goals cases h
  all_goals exact ⟨_, rfl⟩
theorem use_inj (c c' : Σ b : Hash, Fin b.calls) (x) (h : use c.1 c.2 = some x) (h' : use c'.1 c'.2 = some x) : c = c' := by
  obtain ⟨b, j⟩ := c
  obtain ⟨b', j'⟩ := c'
  obtain ⟨_, e⟩ := back_use h
  obtain ⟨_, e'⟩ := back_use h'
  obtain rfl : b = b' := by simpa using e.symm.trans e'
  congr 1
  rcases b with _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, hz⟩
  case rest.one | rest.chi => cases h; cases h'; rfl
  case rest.delta => exact j.elim0
  all_goals exact Subsingleton.elim (α := Fin 1) _ _
/-- Bits at distinct places, and the others. -/
theorem split_bits {I B A : Type} [Fintype I] {p : B → I} (hp : Function.Injective p) (e : (B → Bool) ≃ A) :
    ∃ s : (I → Bool) ≃ A × ({i // i ∉ Set.range p} → Bool), ∀ f, (s f).1 = e (f ∘ p) :=
  ⟨(Equiv.piEquivPiSubtypeProd (· ∈ Set.range p) _).trans
    (.prodCongr (((Equiv.ofInjective p hp).arrowCongr (.refl _)).symm.trans e) (.refl _)), fun _ => rfl⟩
def Cut (b : Hash) : Prop := ∃ (U E : Type) (_ : Fintype U) (_ : Fintype E) (_ : Nonempty U) (_ : Nonempty E)
  (s : (Fin b.calls → U) ≃ b.Read × E) (e : ∀ j x, use b j = some x → (Fin 76992 → Bool) ≃ U), Hit b → ∀ F fill t,
    (∀ j x h, t j = e j x h fun i => sb (F x.string) i) → (s t).1 = Vrf.Vole.val (table F .Shake fill) b.model
theorem cut_of {b : Hash} (x : Fin b.calls → Use) (hx : ∀ j, use b j = some (x j)) {B : Type} {p : B → Fin b.calls × Fin 76992}
    (hp : Function.Injective p) (e : (B → Bool) ≃ b.Read)
    (h : ∀ F fill, Vrf.Vole.val (table F .Shake fill) b.model = e fun i => sb (F (x (p i).1).string) (p i).2) : Cut b :=
  let ⟨s, hs⟩ := split_bits hp e
  ⟨Fin 76992 → Bool, _, inferInstance, inferInstance, inferInstance, inferInstance, (Equiv.curry ..).symm.trans s,
    fun _ _ _ => .refl _, fun _ F fill _ ht => (hs _).trans <| (congrArg e (funext fun _ => congrFun (ht _ _ (hx _)) _)).trans (h F fill).symm⟩
theorem cut_one {b : Hash} (j : Fin b.calls) (x : Use) (hx : ∀ j, use b j = some x) {r : ℕ → b.Read} {a c k} (h : Picks r a c)
    (hk : c ≤ 8 * k) (hk' : c ≤ 76992) (e : ∀ F fill, Vrf.Vole.val (table F .Shake fill) b.model = r (lead (F x.string) k)) : Cut b :=
  let ⟨_, p, e', hp, hr, h⟩ := h
  cut_of (p := fun i => (j, ⟨p i, (hr i).2.trans_le hk'⟩)) (fun _ => x) hx (fun _ _ h => hp (congrArg (·.2.val) h)) e'
    fun F fill => by rw [e, h]; exact congrArg e' (funext fun i => lead_bit _ ((hr i).2.trans_le hk))
theorem eight_bits {A : Type} {r : ℕ → A} {a c k} (h : Picks r a c) (hk : c ≤ 8 * k) (hk' : c ≤ 8 * 76992) :
    ∃ (B : Type) (p : B → Fin 8 × Fin 76992) (e : (B → Bool) ≃ A), Function.Injective p ∧
      ∀ f, r (lead (dealt f) k) = e fun i => sb (f (p i).1) (p i).2 := by
  obtain ⟨B, p, e, hp, hr, h⟩ := h
  refine ⟨B, fun i => (.ofNat 8 (p i / 64), ⟨64 * (p i / 512) + p i % 64, by have := (hr i).2; omega⟩), e, fun i j h => hp ?_,
    fun f => (h _).trans (congrArg e (funext fun i => (lead_bit _ ((hr i).2.trans_le hk)).trans (sb_dealt ..)))⟩
  simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at h; omega
theorem cut_none {b : Hash} (s : (Fin b.calls → b.Read) ≃ b.Read) (hx : ∀ j, use b j = none) (h : ¬ Hit b) : Cut b :=
  ⟨b.Read, Unit, inferInstance, inferInstance, inferInstance, inferInstance, s.trans (Equiv.prodPUnit _).symm,
    fun j _ e => (nomatch (hx j).symm.trans e), fun c => absurd c h⟩
theorem cut (b : Hash) : Cut b := by
  have dig := picks_word 0 256
  rcases b with (R | ⟨j, σ, l⟩) | ⟨⟨x, m, v, r⟩ | ⟨σ, c, γ⟩, d⟩ |
    ⟨_ | _ | _ | ⟨σ, p, s⟩ | ⟨σ, i, j, s⟩ | ⟨σ, _ | _, e, l⟩ | _ | _ | _ | _ | d | _ | d | ⟨d, c⟩ | _, hz⟩
  case inner.inl | inner.inr | outer.inl | outer.inr | rest.second | rest.third =>
    exact cut_one (k := 32) (0 : Fin 1) _ (fun _ => rfl) dig le_rfl (by decide) fun _ _ => rfl
  case rest.node =>
    by_cases c : p < 22528
    · exact cut_one (k := 32) (0 : Fin 1) _ (fun _ => dif_pos c) picks_node le_rfl (by decide) fun _ _ => dif_pos c
    · exact cut_none (.funUnique (Fin 1) _) (fun _ => dif_neg c) fun h => c (h _ rfl)
  case rest.leaf => exact cut_one (k := 208) (0 : Fin 1) _ (fun _ => rfl) picks_leaf le_rfl (by decide) fun _ _ => rfl
  case rest.label.none => exact cut_one (k := 8) (0 : Fin 1) _ (fun _ => rfl) picks_label (by decide) (by decide) fun _ _ => rfl
  case rest.label.some => exact cut_none (.funUnique (Fin 1) _) (fun _ => rfl) fun h => nomatch h _ rfl
  case rest.one =>
    obtain ⟨B, p, e, hp, h⟩ := eight_bits (k := 16 * 4812) picks_matrix (by decide) (by decide)
    exact cut_of (fun j => .challenge false j d) (fun _ => rfl) hp e fun F _ => h fun j => F (Use.challenge false j d).string
  case rest.chi =>
    obtain ⟨B, p, e, hp, h⟩ := eight_bits (k := 16 * 2544) picks_weights (by decide) (by decide)
    exact cut_of (fun j => .challenge true j d) (fun _ => rfl) hp e fun F _ => h fun j => F (Use.challenge true j d).string
  case rest.grind =>
    exact cut_one (k := 24) (0 : Fin 1) _ (fun _ => rfl) ((picks_chal.prod (picks_fin 121 16) (by decide) (by decide)).map
      (.prodComm ..)) (by decide) (by decide) fun _ _ => rfl
  case rest.delta =>
    exact ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance, (Equiv.ofUnique (Fin 0 → Unit) Unit).trans (Equiv.prodPUnit _).symm,
      fun j => j.elim0, fun _ _ _ _ _ => rfl⟩
  all_goals exact cut_none (.funUnique (Fin 1) _) (fun _ => rfl) fun h => h _ rfl
theorem hit_home {y : Hash} (h : Hit y) : Hit y.home := by
  rcases y with _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, hz⟩
  case rest.delta => rintro _ ⟨⟩; trivial
  all_goals exact h
theorem read_model (g) (y : Hash) : y.read (Vrf.Vole.val g y.home.model) = g y := by
  rcases y with _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> rfl
theorem cuts : Cuts := by
  refine ⟨use_inj, fun b j x v => ⟨fun h => ?_, fun x h => ?_⟩, ?_⟩
  iterate 2 exact nomatch (back_use h).choose_spec
  choose U E _ _ _ _ s e h using cut
  refine ⟨⟨U, E, s⟩, e, fun F t ht => ?_⟩
  let β := setup.blocks lanes In Bytes ⟨U, E, s⟩
  let fill : (z : Point) → z.Ans := fun z => if h : ∀ τ, δ.ι.e τ ≠ z then Vrf.Vole.val t (β.run (.rest ⟨z, h⟩)) else Classical.arbitrary _
  refine ⟨fill, funext fun z => congrArg (Vrf.Vole.val · (δ.run z)) (funext fun y => ?_)⟩
  by_cases c : Hit y
  · rw [Blocks.run, val_map, val_each]
    exact (read_model _ y).symm.trans
      (congrArg (β.read y) (h _ (hit_home c) F fill _ (ht _)).symm)
  · obtain ⟨⟨z, hz⟩, rfl, k⟩ : ∃ z, y = .rest z ∧ ¬ Called z.1 := by simpa using c
    exact (separates.2.2 F .Shake fill z k).trans (dif_pos hz)
end VrfRefine.AsconRingHash
