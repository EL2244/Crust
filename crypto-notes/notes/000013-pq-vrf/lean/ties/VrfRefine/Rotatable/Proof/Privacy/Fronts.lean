import VrfRefine.Rotatable.Proof.Privacy.Backs
/-! # The game on bytes is the game of Theorem 2 at the reduction -/
noncomputable section
namespace VrfRefine.Rotatable.Play
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Common
open Vrf.Math (F320)
open Rust (bytes unbytes)
open Vrf.Nizk
open Vrf.Core (left)
variable {cap N D t c : ℕ} {long : Bool} (h : ∀ long, Builds long) (w : (c : WQ) → WR cap c)

def Kept (u : Books Octets F320 Pub N × Held N long) : Prop :=
  Fine u.2 ∧ ∃ k, u.2 u.1.gen = some k ∧ u.1.pub = k.2 ∧ ∀ e ∈ u.1.entries, e.2 = lbl w k e.1
/-- The invariant is kept, and the law on bytes is the image of the model's. -/
def Paired {γ : Type} (p : PMF (γ × Books Octets F320 Pub N × Held N long)) (p' : PMF (γ × Books Octets keys.Label Bytes N × Held N long)) : Prop :=
  (∀ r ∈ p.support, Kept w r.2) ∧ p.map (fun r => (r.1, books r.2.1, r.2.2)) = p'
theorem Paired.pure {γ : Type} {a : γ} {u} {s : Held N long} {x} (i : Kept w (u, s)) (e : (a, books u, s) = x) : Paired w (.pure (a, u, s)) (.pure x) :=
  ⟨fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ i, e ▸ PMF.pure_map ..⟩
theorem Paired.bind {γ δ : Type} (μ : PMF δ) {φ : δ → PMF (γ × Books Octets F320 Pub N × Held N long)} {ψ}
    (e : ∀ x ∈ μ.support, Paired w (φ x) (ψ x)) : Paired w (μ.bind φ) (μ.bind ψ) :=
  ⟨fun r m => let ⟨x, a, m⟩ := (PMF.mem_support_bind_iff ..).1 m; (e x a).1 r m, (PMF.map_bind ..).trans (bind_congr_support _ fun x a => (e x a).2)⟩
theorem fronts [NeZero N] (hc : 320 ≤ cap) {cut : Rows keys.Label → List (Rows keys.Label)} (cu : ∀ l, ∀ s ∈ cut l, s ⊆ l) (b) (A : Spy cap N) :
    fixed (tableOf w) (played (byModel (long := long) h D t c) cut b A) =
      fixed w ((Lab long).real (Sys h D t c long) (Prod.fst <$> run (recut cut) b (lift long A))) := by
  simp only [played, Labelling.real, run, lift, serve_via, serve_map, serve_seq, serve_call, serve_serve_pair, _root_.map_bind, Functor.map_map,
    mid, Labelling.realBack, bind_map_left, fixed_bind, fixed_map, ← key_eq w hc]
  refine bind_congr_support _ fun k m => ?_
  refine .trans (congrArg _ (fixed_abs w (tableOf w) (fun u : Books Octets F320 Pub N × Held N long => (books u.1, u.2)) (Inv := Kept w) ?_ A
    (s := (⟨0, false, k.2, [], [], [], [], none⟩, Function.update (fun _ => none) 0 (some k))) ⟨key_fine w (s := fun _ => none) nofun 0 k m, k, by simp, rfl, nofun⟩).symm) (PMF.map_comp ..)
  rintro x ⟨u, s⟩ inv
  have same {γ} (a : γ) : (∀ r ∈ (PMF.pure (a, u, s)).support, Kept w r.2) ∧ (PMF.pure (a, u, s)).map (fun r => (r.1, books r.2.1, r.2.2)) =
    .pure (a, books u, s) := ⟨fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ inv, PMF.pure_map ..⟩
  obtain ⟨f, k, e, pk, en⟩ := id inv
  dsimp only at f e pk en
  have fst : (books u).entries.map (·.1) = u.entries.map (·.1) := by simp [books]
  rcases x with ((_ | x) | z) | x | xs | _ | j | ⟨x, y⟩
  · exact same _
  · exact same _
  · simp only [serve_via, serve_call, front, serve_still, serve_map, Labelling.realBack, via_self, Functor.map_map, fixed_map,
      fixed_eq_val w (noDraw_patch z), PMF.pure_map]
    exact ⟨(same _).1, by erw [mid, fixed_map, fixed_eq_val _ (noDraw_call _), PMF.pure_map, PMF.pure_map]; rfl⟩
  · simp only [serve_map, serve_call, front, fst, show (books u).barred = u.barred from rfl]
    split
    · exact same _
    simp only [serve_map, serve_call, Functor.map_map, fixed_map, label_real h w e, show (books u).gen = u.gen from rfl, PMF.pure_map]
    erw [label_mid w hc e, PMF.pure_map]
    refine ⟨fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ ⟨f, k, e, pk, ?_⟩, by simp [books]⟩
    exact List.forall_mem_append.2 ⟨en, List.forall_mem_singleton.2 rfl⟩
  · simp only [serve_map, serve_call, front, show (books u).barred = u.barred from rfl]
    split
    · exact same _
    simp only [serve_map, serve_seq, serve_call, serve_pure, _root_.map_bind, map_pure, fixed_bind, show (books u).gen = u.gen from rfl]
    rw [serve_vals w (β := F320 × F320) (v := fun x => (w (.inl (.inr x)), lbl w k x)), serve_vals (tableOf w) (v := fun x => (x, unlab (lbl w k x))),
      PMF.pure_bind, PMF.pure_bind]
    · dsimp only
      erw [prove_real h w e e, prove_direct h w hc e (f _ k e).1, pk, PMF.bind_map, PMF.bind_map, PMF.bind_map]
      refine Paired.bind w _ fun π _ => .pure w ⟨f, k, e, rfl, en⟩ ?_
      simp only [Function.comp_def, List.map_map, Option.map_some, books, pk]; rfl
    · intro x
      erw [serve_seq, serve_call, mid, pure_bind, serve_seq, serve_call, fixed_bind, label_mid w hc e, PMF.pure_bind]; rfl
    · intro x
      rw [serve_seq, serve_call, Labelling.realBack, bind_map_left, fixed_bind_val w (noDraw_call _), serve_seq, serve_call, fixed_bind,
        label_real h w e, PMF.pure_bind]; rfl
  · simp only [serve_map, serve_call, front, show (books u).gen = u.gen from rfl]
    split
    swap; · exact same _
    next n =>
    simp only [serve_map, serve_seq, serve_call, serve_pure, _root_.map_bind, map_pure, fixed_bind]
    rw [Labelling.realBack, mid, fixed_map, fixed_map, ← key_eq w hc, PMF.bind_map, PMF.bind_map]
    refine Paired.bind w _ fun k' m => ?_
    have f' := key_fine w f ⟨_, n⟩ k' m
    have e₀ : Function.update s ⟨_, n⟩ (some k') u.gen = some k := by rw [Function.update_of_ne (by simp [Fin.ext_iff]), e]
    have e₁ : Function.update s ⟨_, n⟩ (some k') ⟨_, n⟩ = some k' := by rw [Function.update_self]
    let μ (rows : Rows keys.Label) := fixed (tableOf w) ((Sys h D t c long).prove (.rotate k.2 k'.2 (rows.map (Prod.map lab lab))) (k.1, k'.1))
    simp only [Function.comp_apply]
    rw [serve_vals w (v := fun x => (x.1, x.2, lbl w k' x.1)), serve_vals (tableOf w) (v := fun x => (x.1, x.2, unlab (lbl w k' x.1))),
      PMF.pure_bind, PMF.pure_bind]
    · dsimp only
      rw [recut, List.mapM_map, show List.map (·.2) (List.map (fun x : Octets × keys.Label => (x.1, x.2, unlab (lbl w k' x.1)))
        (books u).entries) = List.map (Prod.map unlab unlab) (List.map (·.2) (u.entries.map fun x => (x.1, x.2, lbl w k' x.1))) by simp [books]]
      generalize hl : List.map (Prod.map unlab unlab) _ = l
      have r : ∀ y ∈ l, ∃ x, y = (unlab (lbl w k x), unlab (lbl w k' x)) := by
        rw [← hl, List.map_map, List.map_map]
        exact List.forall_mem_map.2 fun x m => ⟨x.1, by simp [en x m]⟩
      rw [pk, serve_mapM w (μ := μ), serve_mapM (tableOf w) (μ := μ), PMF.bind_map, PMF.bind_map]
      rotate_left
      · intro rows m
        have := prove_rotate (D := D) (t := t) (c := c) h w e₀ e₁ f' rfl (writePub u.pub) (writePub k'.2) u.first.isSome fun y a => r y (cu _ _ m a)
        simp only [μ, serve_call, books]
        generalize byModel h D t c = pr at this ⊢
        generalize (Sys h D t c long).prove _ _ = q at this ⊢
        exact this
      · intro rows _
        simp only [μ, Function.comp_apply, serve_call]
        exact prove_real (D := D) (t := t) (c := c) h w e₀ e₁ _ _
      refine Paired.bind w _ fun π _ => .pure w ⟨f', k', e₁, rfl, ?_⟩ ?_
      · simp only [Function.comp_def, List.map_map]; exact List.forall_mem_map.2 fun _ _ => rfl
      · simp only [Function.comp_def, List.map_map, Option.map_some, books, ← hl]
    · intro x
      erw [serve_seq, serve_call, fixed_bind, label_mid w hc e₁, PMF.pure_bind]; rfl
    · intro x
      rw [serve_seq, serve_call, fixed_bind, label_real h w e₁, PMF.pure_bind]; rfl
  · simp only [serve_map, serve_call, front, show (books u).gen = u.gen from rfl, show (books u).first = u.first from rfl]
    split
    swap; · exact same _
    refine ⟨fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ ⟨f, k, e, pk, en⟩, (PMF.pure_map ..).trans (congrArg PMF.pure (Prod.ext ?_ rfl))⟩
    exact Option.map_map ..
  · simp only [serve_map, serve_call, front, fst, show (books u).barred = u.barred from rfl, show (books u).gen = u.gen from rfl,
      show (books u).looked = u.looked from rfl, show (books u).stolen = u.stolen from rfl]
    split
    · exact same _
    simp only [serve_map, serve_call, Functor.map_map, fixed_map, label_real h w e, PMF.pure_map]
    erw [label_mid w hc e, PMF.pure_map]
    refine ⟨fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ ⟨f, k, e, pk, ?_⟩, by simp [books]⟩
    exact List.forall_mem_append.2 ⟨en, List.forall_mem_singleton.2 rfl⟩
end VrfRefine.Rotatable.Play
