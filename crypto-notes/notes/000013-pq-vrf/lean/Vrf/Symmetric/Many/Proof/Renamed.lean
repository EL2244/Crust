import Vrf.Symmetric.Many.Proof.Simulated
import Vrf.Symmetric.Proof.Loose
/-! # Names cost nothing, for many owners -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Vrf.Core Function
open Vrf.Math hiding val
open Vole hiding fixed_map fixed_bind
open Common hiding right
open Nizk (World own Asker Ask)
open scoped ENNReal
variable {G Z W P P' K α : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {N : ℕ}
abbrev Held (N : ℕ) := (Fin N → F.PK) × (Fin N → F.D)
variable [Nonempty F.D] [Nonempty F.H] [Nonempty F.X]
theorem noDraw_swaps (pk : Fin N → F.PK) (d s) : NoDraw (swaps F pk d s) :=
  noDraw_map _ (noDraw_bind trivial fun _ => noDraw_bind (F.plain.2.1 ..) fun _ => noDraw_bind (F.plain.2.2.1 ..) fun _ => trivial)
theorem val_swaps (pk : Fin N → F.PK) (d g) : (fun s => val g (swaps F pk d s)) = flip Stmt.name fun s =>
    ⟨s.pk, s.x, s.y, (holder pk s.pk).elim (Classical.arbitrary _) d, val g (F.point s.pk s.x), val g (F.extra s.pk s.x s.y)⟩ :=
  funext fun _ => by simp only [swaps, Frame.flips, Frame.whole, val_map, val_bind]; rfl
variable {rel rel' : F.St → W → Prop} (Γ' : Nizk.System rel' V P' K) (Γ : Nizk.System rel V P K) (J : Subjects V F.St) (rc : P → P')
  (g : (c : G ⊕ Z) → Two RG V c)
/-- The two logs show the same early guesses. -/
structure Match (l' : (proving F N Γ').guessing.Log) (l : (proving F N Γ).guessing.Log) : Prop where
  acts : ∀ x y, (∃ π, ⟨.act (.inl x), (y, π)⟩ ∈ l') ↔ ∃ π, ⟨.act (.inl x), (y, π)⟩ ∈ l
  hits : ∀ x y m', ⟨.act (.inr (x, y)), ()⟩ :: m' <:+ l' → (∀ r, ⟨.act (.inl x), r⟩ ∉ m') →
    ∃ m, ⟨.act (.inr (x, y)), ()⟩ :: m <:+ l ∧ ∀ r, ⟨.act (.inl x), r⟩ ∉ m
omit [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] in
theorem left_proving {β} (p : World RG V β) (s) : (left p).serve (proving F N Γ).guessing.host s = (·, s) <$> p := by
  rw [left, serve_via]; exact (serve_still call p s).trans (by rw [via_self])
def Matched (pk : Fin N → F.PK) (k : Fin N → F.Key) (s : (proving F N Γ').guessing.State) (t : Held F N × (proving F N Γ).guessing.State) : Prop :=
  ∃ l' l, s = (pk, k, l') ∧ t = ((pk, datas F g pk), pk, k, l) ∧ Match F Γ' Γ l' l
omit [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] in
theorem data_holder (pk : Fin N → F.PK) (i d) : (holder pk (pk i)).elim d (datas F g pk) = F.data g (pk i) := by
  obtain ⟨j, e⟩ := holder_ex pk i; rw [e, Option.elim_some, datas, holder_some e]
theorem swapped_act {o} (hm : ∀ c, J.holds c → o c) (h : F.Renames Γ' Γ J rc) (pk k) (c : ∀ p, Law.Calls o (F.read p) 0) (x : Seat F N) :
    fixed g (((proving F N Γ').act pk x k).via (J.world (swaps F pk (datas F g pk)))) =
      (proofs F Γ g pk k x).map fun π => ((v F g pk k x, π.map rc), k) := by
  simp only [Frame.stmt, via_map, via_bind, Frame.left_world, F.quiet_world J hm (c _) (F.plain.1 _), via_pure, fixed_map, fixed_seq, value_eq,
    PMF.pure_bind, Frame.fixed_read, (fixed_left g _).trans (fixed_eq_val _ (F.plain.2.1 (pk x.1) x.2)),
    (fixed_left g _).trans (fixed_eq_val _ (F.plain.2.2.1 (pk x.1) x.2 (v F g pk k x))), fixed_pure, PMF.bind_bind, PMF.map_bind, PMF.pure_map]
  refine (congrArg (PMF.bind · _) (wt_eq F g pk k x)).trans ((PMF.pure_bind ..).trans ?_)
  have := h (fun s => val (fun c => g (.inl c)) (swaps F pk (datas F g pk) s)) (st F g pk k x) (wt F g pk k x)
    ((congrFun (val_swaps F _ _ _) _).trans ((flip_name (name := Stmt.name) (by exact fun _ => rfl) (fun _ => rfl) (st F g pk k x)).trans
      (congrArg (Stmt.mk _ _ _ · _ _) (data_holder F g pk x.1 _))))
  rw [F.fixed_world J g (noDraw_swaps F _ _)]
  refine (congrArg (fun p => (fixed _ p).bind _) this).trans ?_
  rw [proofs_eq', fixed_map, PMF.bind_map]
  exact congrArg (PMF.bind · _) (fixed_right ..).symm
theorem named_step {o} (hm : ∀ c, J.holds c → o c) (h : F.Renames Γ' Γ J rc) (pk k) (c : ∀ p, Law.Calls o (F.read p) 0) (a)
    (s : (proving F N Γ').guessing.State) (t : Held F N × (proving F N Γ).guessing.State) (j : Matched F Γ' Γ g pk k s t)
    (φ : _ × (proving F N Γ').guessing.State → ℝ≥0∞) (φ' : _ × Held F N × (proving F N Γ).guessing.State → ℝ≥0∞)
    (H : ∀ r s' t', Matched F Γ' Γ g pk k s' t' → φ (r, s') ≤ φ' (r, t')) :
    mean (β := _ × (proving F N Γ').guessing.State) (fixed g (((proving F N Γ').guessing.host a s).via (J.world (swaps F pk (datas F g pk))))) φ ≤
      mean (β := _ × Held F N × (proving F N Γ).guessing.State) (fixed g (Law.nest (renamer F N Γ Γ' J rc).host (proving F N Γ).guessing.host a t)) φ' := by
  obtain ⟨l', l, rfl, rfl, i⟩ := j
  have lp {β} := left_proving (β := β) (N := N) F Γ
  simp only [renamer]
  rcases a with c | x | (x | ⟨x, y⟩) | p
  · simp only [System.host, via_map, via_call, Law.nest, serve_map, lp, fixed_map, mean_map]
    exact mean_mono _ fun _ _ => H _ _ _ ⟨_, _, rfl, rfl, i⟩
  · refine (mean_pure ..).trans_le (.trans ?_ (mean_pure ..).ge)
    exact H _ _ _ ⟨_, _, rfl, rfl, by simpa using i.acts, fun x y m a => i.hits x y m ((List.suffix_cons_iff.1 a).resolve_left (by simp))⟩
  · have e := swapped_act F Γ' Γ J rc g hm h pk k c x
    refine ((congrArg (mean · φ) ((congrArg (fixed g) (via_map ..)).trans ((fixed_map ..).trans (congrArg _ e)))).trans
      ((mean_map ..).trans (mean_map ..))).trans_le ?_
    simp only [Law.nest, right, via_call, serve_map, serve_call, System.host, fixed_map, mean_map]
    refine .trans ?_ ((congrArg (mean · _) (F.fixed_act Γ g (pk x.1) (k x.1) x.2)).trans (mean_map ..)).ge
    refine mean_mono _ fun π _ => H _ _ _ ⟨_, _, rfl, rfl, fun x' y => ?_, fun x' y m a b => ?_⟩
    · simp only [List.mem_cons, exists_or, i.acts]
      refine or_congr_left ⟨?_, ?_⟩ <;> rintro ⟨_, ⟨⟩⟩ <;> exact ⟨_, rfl⟩
    · exact (i.hits x' y m ((List.suffix_cons_iff.1 a).resolve_left (by simp)) b).imp fun _ h => ⟨h.1.trans (List.suffix_cons ..), h.2⟩
  · refine (mean_pure ..).trans_le (.trans ?_ (mean_pure ..).ge)
    refine H _ _ _ ⟨_, _, rfl, rfl, by simpa using i.acts, fun x' y' m a b => ?_⟩
    rcases List.suffix_cons_iff.1 a with a | a
    · cases a; exact ⟨l, List.suffix_rfl, fun r c => let ⟨π, e⟩ := (i.acts x r.1).2 ⟨r.2, c⟩; b _ e⟩
    · exact (i.hits x' y' m a b).imp fun _ h => ⟨h.1.trans (List.suffix_cons ..), h.2⟩
  · exact p.elim
theorem named_le {o} (hm : ∀ c, J.holds c → o c) (h : F.Renames Γ' Γ J rc) (pk k) (c : ∀ p, Law.Calls o (F.read p) 0)
    (B : (proving F N Γ').guessing.Player (List (Seat F N))) :
    fixed g (((B pk).serve (proving F N Γ').guessing.host (pk, k, []) >>= fun r => shown F N Γ' r.1 r.2).via
      (J.world (swaps F pk (datas F g pk)))) True ≤
    fixed g (((renamer F N Γ Γ' J rc).run B pk).serve (proving F N Γ).guessing.host (pk, k, []) >>= fun r => shown F N Γ r.1 r.2) True := by
  have lp {β} (p : World RG V β) (s) : (left p).serve (proving F N Γ).guessing.host s = (·, s) <$> p := by
    rw [left, serve_via]; exact (serve_still call p s).trans (by rw [via_self])
  rw [Frame.run_nest, via_bind, via_serve, ← mean_ind_true, ← mean_ind_true]
  simp only [renamer, serve_map, lp, bind_map_left, LawfulMonad.bind_assoc, fixed_seq, fixed_reads, PMF.pure_bind, mean_bind, serve_pure, pure_bind,
    Qrom.Normal.fixed_serve]
  refine Qrom.Normal.run_le (Matched F Γ' Γ g pk k) (fun _ => False)
    (fun _ _ h => h.elim) ?_ (fun _ _ h => h.elim) ?_ _ ⟨_, _, rfl, rfl, by simp, by simp⟩
  · exact fun c s t j φ φ' H _ => named_step F Γ' Γ J rc g hm h pk k ‹_› c s t j φ φ' H
  · rintro w _ _ ⟨l', l, rfl, rfl, i⟩
    rw [F.quiet_world J (m := Sum.elim (fun _ => false) fun _ => true) (fun c h => by cases c; exacts [h, rfl]) (shown_calls F Γ' w _) ?_,
      fixed_shown, fixed_shown, mean_pure, mean_pure]
    · refine ind_mono (Or.imp_left fun ⟨x, y, m, a, b, c⟩ => ?_)
      obtain ⟨m, a, b⟩ := i.hits x y m a b
      exact ⟨x, y, m, a, b, c.imp_right (i.acts x y).1⟩
    refine noDraw_map _ ?_
    induction w with
    | nil => trivial
    | cons x w ih => rw [List.mapM_cons]; exact noDraw_bind (noDraw_map _ (F.plain_value ..)) fun _ => noDraw_bind ih fun _ => trivial
theorem renamed : Renamed := fun G Z W P P' K RG V F _ _ _ rel rel' Γ' Γ J rc N B E o hE hl h c₁ c₂ => by
  let p : World RG V (((Fin N → F.PK) × (Fin N → F.Key)) × (Fin N → F.D)) := (keys F N).keygen >>= fun y => (y, ·) <$> reads F N y.1
  let k (a : ((Fin N → F.PK) × (Fin N → F.Key)) × (Fin N → F.D)) :=
    (B a.1.1).serve (proving F N Γ').guessing.host (a.1.1, a.1.2, []) >>= fun r => shown F N Γ' r.1 r.2
  have e₁ : early F N Γ' E B = E.Pr (p >>= k) := hE.eq fun g => by
    simp only [p, k, Quantum.Code.run, System.game, fixed_seq, fixed_map, fixed_reads, PMF.pure_map, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]
  have e₂ := hl.2 _ _ p (fun a => swaps F a.1.1 a.2) k
    (Hop.calls_add (m := 0) (n := 0) (Law.calls_map.2 (Hop.calls_each (n := 0) fun _ => c₁)) fun _ => Law.calls_map.2 (Hop.calls_each (n := 0) fun _ => c₂ _))
    (fun a => noDraw_swaps F _ a.2) fun a g => by
      rw [val_swaps]; exact flip_flip (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  rw [e₁, Env.Pr, e₂]
  refine hE.pr_le fun g => ?_
  rw [← mean_ind_true, ← mean_ind_true]
  refine .trans ?_ ((congrArg (mean · ind) ((congrArg (fixed g) (bind_map_left ..)).trans (fixed_seq ..))).trans (mean_bind ..)).ge
  refine le_of_eq_of_le ((congrArg (mean · ind) ((congrArg (fixed g) (bind_assoc ..)).trans (fixed_seq ..))).trans (mean_bind ..))
    (mean_mono _ fun y _ => ?_)
  rw [fixed_seq, fixed_map, fixed_reads, PMF.pure_map, PMF.pure_bind]
  exact (mean_ind_true _).trans_le ((named_le F Γ' Γ J rc g hl.1 h y.1 y.2 c₂ B).trans (mean_ind_true _).ge)
end Vrf.Symmetric.Many
