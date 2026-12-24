import Vrf.Symmetric.Proof.Resalt
import Vrf.Symmetric.Proof.Simulated
import Vrf.Symmetric.Proof.Outer
import Vrf.Symmetric.Proof.Counts
/-! # Names cost nothing -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Function
open Vrf.Math hiding val
open Vole hiding fixed_map fixed_bind
open Common hiding right
open Nizk (World own)
open Quantum (Tabled)
open scoped ENNReal
variable {Q G Z Z₀ St W P P' K α β : Type} {RQ : Q → Type} {RG : G → Type} {V : Z → Type} {V₀ : Z₀ → Type}

/-- A program that calls no random point is a draw at fixed tables. -/
theorem fixed_aside_quiet (g : (x : Q) → RQ x) (ν : (z : Z₀) → PMF (V₀ z)) {p : Prog _ (Two RQ V₀) α} (c : Law.Calls Sum.isRight p 0)
    {k k' : α → Prog _ (Two RQ V₀) β} (h : ∀ a, fixed g (aside ν (k a)) = fixed g (aside ν (k' a))) :
    fixed g (aside ν (p >>= k)) = fixed g (aside ν (p >>= k')) := by
  induction p with
  | ret a => exact h a
  | draw d f ih => exact bind_congr_support _ fun b hb => ih b (c b hb)
  | ask x f ih =>
    rcases x with x | x
    exacts [ih _ (c.2 _), absurd c.1 (by simp)]
theorem loose_beside {E : Env Q RQ} (hE : Tabled E Qrom.all) {ν : (z : Z₀) → PMF (V₀ z)} {p : Prog _ (Two RQ V₀) α}
    (c : Law.Calls Sum.isRight p 0) {k : α → Prog _ (Two RQ V₀) β} {h : α → (x : Q ⊕ Z₀) → Prog _ (Two RQ V₀) (Two RQ V₀ x)}
    (e : ∀ a g, Via (beside (.fixed g) (.random ν)) (beside (.fixed g) (.random ν)) (h a)) :
    (beside E (.random ν)).law (p >>= k) = (beside E (.random ν)).law (p >>= fun a => (k a).via (h a)) := by
  rw [law_beside, law_beside]
  refine Qrom.Normal.mix_eq hE fun g => fixed_aside_quiet g ν c fun a => ?_
  rw [← Env.law_fixed, ← Env.law_fixed, ← law_beside, ← law_beside]; exact e a g _ _
/-- The environment that answers from the table `g` is `Tabled` at every call. -/
theorem tabled_fixed (g : (x : Q) → RQ x) : Tabled (Env.fixed g) Qrom.all := Proof.whole_tabled (Proof.whole_fixed g) _
theorem looseWorlds : LooseWorlds := fun G RG E hE => by
  refine ⟨fun Z St V J ν hν => ⟨fun c h => by cases c; exacts [absurd h (by simp [Subjects.holds]), rfl], fun α β p σ k c n inv => ?_⟩, fun _ _ _ => hashedSubjects_law,
    fun P hW => ⟨fun c h => by rcases c with c | c | c; exacts [h, rfl, absurd h (by simp [Subjects.holds, saltSubjects])], fun α β p σ k c n inv => ?_⟩⟩
  · rw [Via.rom, Via.rom, via_self, via_self]
    exact loose_beside hE c fun a g => (J.via (tabled_fixed g) hν (n a) (inv a)).congr fun c => by cases c <;> rfl
  · rw [via_hashLast, via_hashLast, via_bind, via_bind]
    have hc : Law.Calls Sum.isRight (p.via hashLast) 0 := by
      simpa only [one_mul] using Hop.calls_via (k := 1) (c' := Sum.isRight) (r := hashLast) c fun
        | .inl _ => Hop.calls_call _ le_rfl | .inr (.inl _) => Hop.calls_call _ le_rfl | .inr (.inr _) => Hop.calls_call _ le_rfl
    refine (loose_beside (Proof.whole_tabled (Proof.whole_beside hW (Proof.whole_beside (Proof.whole_table ..) (Proof.whole_table ..))) _) hc
      fun a g => cipherSubjects.via (tabled_fixed g) cipherSubjects_law (σ := fun s => left (σ a s))
        (fun s => Hop.noDraw_via (n a s) fun _ => Hop.noDraw_call _) fun g => by simpa only [left, val_via] using inv a _).trans ?_
    refine congrArg _ (bind_congr fun a => ?_)
    rw [via_via, via_via]
    refine congrArg (Prog.via · _) (funext fun c => ?_)
    rcases c with c | c | c
    · rfl
    · cases c <;> simp only [hashLast, via_call, Subjects.world, Subjects.relay, cipherSubjects, saltSubjects, Option.elim, via_bind, id_map,
        left, via_via]
    · rfl

namespace Frame
variable (F : Frame RG V W K) [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] (d : F.D)
theorem noDraw_swap (s) : NoDraw (F.flips (fun _ => pure d) s) :=
  noDraw_map _ (noDraw_bind trivial fun _ => noDraw_bind (F.plain.2.1 ..) fun _ => noDraw_bind (F.plain.2.2.1 ..) fun _ => trivial)
theorem val_swap (g) : (fun s => val g (F.flips (fun _ => pure d) s)) =
    flip Stmt.name fun s => ⟨s.pk, s.x, s.y, d, val g (F.point s.pk s.x), val g (F.extra s.pk s.x s.y)⟩ :=
  funext fun _ => by simp only [flips, whole, val_map, val_bind]; rfl
variable {rel rel' : F.St → W → Prop} (Γ' : Nizk.System rel' V P' K) (Γ : Nizk.System rel V P K) (J : Subjects V F.St) (rc : P → P')
  (g : (c : G ⊕ Z) → Two RG V c)
theorem left_world (σ) (p : Prog G RG α) : (left p).via (J.world σ) = left p := by rw [left, via_via]; simp only [via_call, Subjects.world]
theorem fixed_world {σ} (n : ∀ s, NoDraw (σ s)) (p : Prog Z V α) : fixed g ((own p).via (J.world σ)) =
    fixed (fun z => g (.inr z)) (p.via (J.relay (fun s => pure (val (fun x => g (.inl x)) (σ s))) call)) := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs _ l k ih => simp only [Nizk.own_bind, Nizk.own_sample, via_bind, via_sample, fixed_seq, ih, fixed_sample]
  | hc z k ih =>
    simp only [Nizk.own_bind, Nizk.own_call, via_bind, via_call, fixed_seq, ih, Subjects.world, Subjects.relay]
    cases J.get z
    · rfl
    · simp only [Option.elim_some, fixed_seq, fixed_left, fixed_eq_val _ (n _), PMF.pure_bind, pure_bind]; rfl
theorem quiet_world {σ} {m} (hm : ∀ c, J.holds c → m c) {p : World RG V α} (c : Law.Calls m p 0) (n : NoDraw p) : p.via (J.world σ) = p := by
  induction p with
  | ret a => rfl
  | draw => exact n.elim
  | ask x k ih =>
    have : J.world σ x = call x := by
      have : J.holds x = false := Bool.eq_false_iff.2 fun h => by simpa [hm x h] using c.1
      cases x; exacts [rfl, J.relay_none (u := fun z => call (R := Two RG V) (.inr z)) this]
    rw [Prog.via, this]; exact congrArg _ (funext fun r => ih r (by simpa using c.2 r) (n r))
/-- The two logs show the same early guesses. -/
structure Match (l' : (F.proving Γ').guessing.Log) (l : (F.proving Γ).guessing.Log) : Prop where
  acts : ∀ x y, (∃ π, ⟨.act (.inl x), (y, π)⟩ ∈ l') ↔ ∃ π, ⟨.act (.inl x), (y, π)⟩ ∈ l
  hits : ∀ x y m', ⟨.act (.inr (x, y)), ()⟩ :: m' <:+ l' → (∀ r, ⟨.act (.inl x), r⟩ ∉ m') →
    ∃ m, ⟨.act (.inr (x, y)), ()⟩ :: m <:+ l ∧ ∀ r, ⟨.act (.inl x), r⟩ ∉ m
theorem left_proving {β} (p : World RG V β) (s) : (left p).serve (F.proving Γ).guessing.host s = (·, s) <$> p := by
  rw [left, serve_via]; exact (serve_still call p s).trans (by rw [via_self])
def Matched (pk : F.PK) (k : F.Key) (s : (F.proving Γ').guessing.State) (t : F.D × (F.proving Γ).guessing.State) : Prop :=
  ∃ l' l, s = (pk, k, l') ∧ t = (F.data g pk, pk, k, l) ∧ F.Match Γ' Γ l' l
theorem named_step {m} (hm : ∀ c, J.holds c → m c) (h : F.Renames Γ' Γ J rc) (pk k) (c : Law.Calls m (F.read pk) 0) (a)
    (s : (F.proving Γ').guessing.State) (t : F.D × (F.proving Γ).guessing.State) (j : F.Matched Γ' Γ g pk k s t)
    (φ : _ × (F.proving Γ').guessing.State → ℝ≥0∞) (φ' : _ × F.D × (F.proving Γ).guessing.State → ℝ≥0∞)
    (H : ∀ r s' t', F.Matched Γ' Γ g pk k s' t' → φ (r, s') ≤ φ' (r, t')) :
    mean (β := _ × (F.proving Γ').guessing.State) (fixed g (((F.proving Γ').guessing.host a s).via (J.world (F.flips fun _ => pure (F.data g pk))))) φ ≤
      mean (β := _ × F.D × (F.proving Γ).guessing.State) (fixed g (Law.nest (F.renamer Γ' Γ J rc).host (F.proving Γ).guessing.host a t)) φ' := by
  obtain ⟨l', l, rfl, rfl, i⟩ := j
  have lp {β} := @left_proving _ _ _ _ _ _ _ F _ _ _ _ Γ β
  simp only [renamer]
  rcases a with c | x | (x | ⟨x, y⟩) | p
  · simp only [System.host, via_map, via_call, Law.nest, serve_map, lp, fixed_map, mean_map]
    exact mean_mono _ fun _ _ => H _ _ _ ⟨_, _, rfl, rfl, i⟩
  · refine (mean_pure ..).trans_le (.trans ?_ (mean_pure ..).ge)
    exact H _ _ _ ⟨_, _, rfl, rfl, by simpa using i.acts, fun x y m a => i.hits x y m ((List.suffix_cons_iff.1 a).resolve_left (by simp))⟩
  · have e : fixed g (((F.proving Γ').act pk x k).via (J.world (F.flips fun _ => pure (F.data g pk)))) =
        (F.proofs Γ g pk k x).map fun π => ((F.v g pk k x, π.map rc), k) := by
      simp only [stmt, via_bind, left_world, F.quiet_world J hm c (F.plain.1 pk), via_pure, fixed_seq, fixed_value, PMF.pure_bind,
        fixed_read, (fixed_left g _).trans (fixed_eq_val _ (F.plain.2.1 pk x)),
        (fixed_left g _).trans (fixed_eq_val _ (F.plain.2.2.1 pk x (F.v g pk k x))), fixed_pure, PMF.bind_bind]
      refine (congrArg (PMF.bind · _) (F.fixed_wt g pk k x)).trans ((PMF.pure_bind ..).trans ?_)
      have := h (fun s => val (fun c => g (.inl c)) (F.flips (fun _ => pure (F.data g pk)) s)) (F.st g pk k x) (F.wt g pk k x)
        ((congrFun (F.val_swap _ _) _).trans (flip_name (name := Stmt.name) (by exact fun _ => rfl) (fun _ => rfl) (F.st g pk k x)))
      rw [F.fixed_world J g (F.noDraw_swap _)]
      refine (congrArg (fun p => (fixed _ p).bind _) this).trans ?_
      rw [proofs_eq, fixed_map, PMF.bind_map]
      exact congrArg (PMF.bind · _) (fixed_right ..).symm
    refine ((congrArg (mean · φ) ((congrArg (fixed g) (via_map ..)).trans ((fixed_map ..).trans (congrArg _ e)))).trans
      ((mean_map ..).trans (mean_map ..))).trans_le ?_
    simp only [Law.nest, right, via_call, serve_map, serve_call, System.host, fixed_map, mean_map]
    refine .trans ?_ ((congrArg (mean · _) (F.fixed_act Γ g pk k x)).trans (mean_map ..)).ge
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
theorem named_le {m} (hm : ∀ c, J.holds c → m c) (h : F.Renames Γ' Γ J rc) (pk k) (c : Law.Calls m (F.read pk) 0)
    (B : (F.proving Γ').guessing.Player (List F.In)) :
    fixed g (((B pk).serve (F.proving Γ').guessing.host (pk, k, []) >>= fun r => F.shown Γ' r.1 r.2).via
      (J.world (F.flips fun _ => pure (F.data g pk)))) True ≤
    fixed g (((F.renamer Γ' Γ J rc).run B pk).serve (F.proving Γ).guessing.host (pk, k, []) >>= fun r => F.shown Γ r.1 r.2) True := by
  have lp {β} (p : World RG V β) (s) : (left p).serve (F.proving Γ).guessing.host s = (·, s) <$> p := by
    rw [left, serve_via]; exact (serve_still call p s).trans (by rw [via_self])
  rw [run_nest, via_bind, via_serve, ← mean_ind_true, ← mean_ind_true]
  simp only [renamer, serve_map, lp, bind_map_left, LawfulMonad.bind_assoc, fixed_seq, fixed_read, PMF.pure_bind, mean_bind, serve_pure, pure_bind,
    Qrom.Normal.fixed_serve]
  refine Qrom.Normal.run_le (F.Matched Γ' Γ g pk k) (fun _ => False)
    (fun _ _ h => h.elim) ?_ (fun _ _ h => h.elim) ?_ _ ⟨_, _, rfl, rfl, by simp, by simp⟩
  · exact fun c s t j φ φ' H _ => F.named_step Γ' Γ J rc g hm h pk k ‹_› c s t j φ φ' H
  · rintro w _ _ ⟨l', l, rfl, rfl, i⟩
    rw [F.quiet_world J (m := Sum.elim (fun _ => false) fun _ => true) (fun c h => by cases c; exacts [h, rfl]) (F.shown_calls Γ' w _) ?_,
      fixed_shown, fixed_shown, mean_pure, mean_pure]
    · refine ind_mono fun ⟨x, y, m, a, b, c⟩ => ?_
      obtain ⟨m, a, b⟩ := i.hits x y m a b
      exact ⟨x, y, m, a, b, c.imp_right (i.acts x y).1⟩
    refine noDraw_map _ ?_
    induction w with
    | nil => trivial
    | cons x w ih => rw [List.mapM_cons]; exact noDraw_bind (noDraw_map _ (F.plain_value ..)) fun _ => noDraw_bind ih fun _ => trivial
theorem early_named {E m} (hE : Steady E) (hl : J.Loose m E) (h : F.Renames Γ' Γ J rc) (c₁ : Law.Calls m F.keygen 0)
    (c₂ : ∀ pk, Law.Calls m (F.read pk) 0) (B) : F.early Γ' E B ≤ F.early Γ E ((F.renamer Γ' Γ J rc).run B) := by
  let p : World RG V ((F.PK × F.Key) × F.D) := F.keygen >>= fun y => (y, ·) <$> F.read y.1
  let k (a : (F.PK × F.Key) × F.D) := (B a.1.1).serve (F.proving Γ').guessing.host (a.1.1, a.1.2, []) >>= fun r => F.shown Γ' r.1 r.2
  have e₁ : F.early Γ' E B = E.Pr (p >>= k) := hE.eq fun g => by
    simp only [p, k, Quantum.Code.run, System.game, fixed_seq, fixed_map, fixed_read, PMF.pure_map, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]
  have e₂ := hl.2 _ _ p (fun a => F.flips fun _ => pure a.2) k (Hop.calls_add (m := 0) (n := 0) c₁ fun _ => Law.calls_map.2 (c₂ _))
    (fun a => F.noDraw_swap a.2) fun a g => by
      rw [val_swap]; exact flip_flip (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  rw [e₁, Env.Pr, e₂]
  refine hE.pr_le fun g => ?_
  rw [← mean_ind_true, ← mean_ind_true]
  simp only [p, Quantum.Code.run.eq_def (System.game ..), System.game, fixed_seq g F.keygen, fixed_seq g (_ <$> _), LawfulMonad.bind_assoc, fixed_map,
    fixed_read, PMF.pure_map, mean_bind, mean_map, PMF.pure_bind]
  refine .trans ?_ ((congrArg (mean · ind) ((congrArg (fixed g) (bind_map_left ..)).trans (fixed_seq ..))).trans (mean_bind ..)).ge
  exact mean_mono _ fun (y : F.PK × F.Key) _ => (mean_ind_true _).trans_le ((F.named_le Γ' Γ J rc g hl.1 h y.1 y.2 (c₂ _) B).trans (mean_ind_true _).ge)
theorem renamer_step (o' : (G ⊕ Z) ⊕ (F.proving Γ).guessing.Ask → Bool) (n : (G ⊕ Z) ⊕ (F.proving Γ').guessing.Ask → ℕ) (d) (h₁ : ∀ c, Law.Calls (o' ∘ .inl) (J.world (F.flips fun _ => pure d) c) (n (.inl c)))
    (h₂ : ∀ x, (o' (.inr (.act (.inl x)))).toNat ≤ n (.inr (.act (.inl x)))) (h₃ : ∀ y, (o' (.inr (.act (.inr y)))).toNat ≤ n (.inr (.act (.inr y)))) (c) :
    Law.Calls o' ((F.renamer Γ' Γ J rc).host c d) (n c) := by
  rcases c with c | x | (x | y) | p
  exacts [Law.calls_map.2 (calls_left (h₁ c)), trivial, Law.calls_map.2 (Hop.calls_call _ (h₂ x)), Law.calls_map.2 (Hop.calls_call _ (h₃ y)), p.elim]
end Frame
theorem renamed : Renamed := fun G Z W P P' K RG V F _ _ _ rel rel' Γ' Γ J rc B => by
  have run {o o' n b k} (h : ∀ k, Law.Calls o (B k) n) (hb : Law.Calls (o' ∘ .inl) (F.read k) b)
      (step : ∀ c d, Law.Calls o' ((F.renamer Γ' Γ J rc).host c d) (o c).toNat) : Law.Calls o' ((F.renamer Γ' Γ J rc).run B k) (n + b) :=
    Hop.calls_le (Law.calls_map.2 (calls_left hb)) (fun _ => Hop.calls_add (m := 0) (Nizk.calls_serve_le step (h _) _) fun _ => trivial) (by omega)
  refine ⟨fun E m hE hl h c₁ c₂ => F.early_named Γ' Γ J rc hE hl h c₁ c₂ B,
    fun n h k => run (b := 0) h (calls_none _ fun _ => rfl) fun c d => F.renamer_step Γ' Γ J rc _ (fun c => (onAct c).toNat) d
      (fun _ => calls_none _ fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) c,
    fun n h k => run (b := 0) h (calls_none _ fun _ => rfl) fun c d => F.renamer_step Γ' Γ J rc _ (fun c => (onGuess c).toNat) d
      (fun _ => calls_none _ fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) c,
    fun l h k => Ends.then _ fun y => ((h _).served _ _).bind fun _ h => h,
    fun u b hb h k => run h (hb k) fun c d => F.renamer_step Γ' Γ J rc _ (fun c => (onOracle Sum.isRight c).toNat) d (fun c => ?_)
      (fun _ => le_rfl) (fun _ => le_rfl) c,
    fun o r u a b c d e hc h h' k => ?b⟩
  · rcases c with c | z
    · exact Hop.calls_call _ le_rfl
    simp only [Subjects.world, Subjects.relay]
    cases J.get z
    · exact Hop.calls_call _ le_rfl
    · exact Hop.calls_le (n := 0) (calls_left (calls_none _ fun _ => rfl)) (fun _ => Law.calls_map.2 (Hop.calls_call _ le_rfl)) le_rfl
  refine Hop.calls_le (Law.calls_map.2 (calls_left (hc.read k))) (fun y => Hop.calls_add (m := 0)
    (calls_two (k₁ := 1) (k₂ := c + d) (fun x s => F.renamer_step Γ' Γ J rc _
      (fun x => 1 * (onOracle (Sum.elim o fun _ => false) x).toNat + (c + d) * (onOracle J.holds x).toNat) s (fun x => ?_) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) x)
      (h _) (h' _) _) fun _ => trivial) (by ring_nf; omega)
  rcases x with x | z
  · exact Hop.calls_call _ (by simp [onOracle])
  simp only [Subjects.world, Subjects.relay, onOracle, Subjects.holds, Sum.elim_inr]
  cases J.get z
  · exact Hop.calls_call _ (Nat.zero_le _)
  · refine Hop.calls_le (m := 0) (calls_left (Law.calls_map.2 (Hop.calls_add (n := 0) trivial fun _ => claim_calls F hc ..)))
      (fun _ => Law.calls_map.2 (Hop.calls_call _ le_rfl)) (by simp)
theorem hidden : Hidden := fun G Z W P P' K RG V F _ _ _ rel rel' Γ' Γ J rc E m T good once y₀ ε hE hl hr c₁ c₂ hh hq h0 hs o o' hε Y μ A u n a b
    ha hb hu hn => by
  have s := spyCounts _ _ _ _ _ _ _ F _ Γ' Y μ A
  have r := renamed _ _ _ _ _ _ _ _ F _ _ Γ' Γ J rc ((F.spy Γ' μ).run A)
  have f := (askerCounts _ _ _ _ _ _ _ F _ Γ good once _ n (r.2.1 n fun k => (s k).2.2.1 n hn)).2 _ a b ha hb
    (r.2.2.2.2.1 u b hb fun k => (s k).1 _ u hu)
  have := hε _ _ _ f
  rw [show u + b + a + b = u + a + 2 * b by ring] at this
  have := simulated _ _ _ _ _ _ _ F _ Γ E hE T good once y₀ ((F.renamer Γ' Γ J rc).run ((F.spy Γ' μ).run A)) hh hq h0 hs o o'
  have := outer _ _ _ _ _ _ _ F _ Γ' E hE Y μ A
  have := r.1 E m hE hl hr c₁ c₂
  unfold Frame.reduction
  linarith
theorem reductionCounts : ReductionCounts := fun G Z W P P' K RG V F _ _ _ rel rel' Γ' Γ J rc T once y₀ Y μ A u n l h b pk hb hu hn hl hh => by
  have s := spyCounts _ _ _ _ _ _ _ F _ Γ' Y μ A
  have r := renamed _ _ _ _ _ _ _ _ F _ _ Γ' Γ J rc ((F.spy Γ' μ).run A)
  have u' := r.2.2.2.2.1 u b hb fun k => (s k).1 _ u hu
  have c := listerCounts _ _ _ _ _ _ _ F _ Γ T once y₀ _ n pk (r.2.1 n fun k => (s k).2.2.1 n hn)
  refine ⟨c.1 l (r.2.2.2.1 l fun k => (s k).2.2.2.1 l hl), fun j hj => (c.2.2 _ u').1 h j hj (r.2.2.1 h fun k => (s k).2.1 h hh),
    (c.2.2 _ u').2, fun a ns na ha h₁ h₂ => Law.calls_mono (c.2.1 _ _ _ _ _ _ _ ns na ⟨ha, hb, fun _ _ => calls_none _ fun _ => rfl,
      fun _ _ _ => calls_none _ fun _ => rfl, fun _ _ => calls_none _ fun _ => rfl⟩ h₁ h₂ u') (le_of_eq (by ring)), fun o v a b' c' d e hc hv => ?_⟩
  refine Law.calls_mono (c.2.1 _ _ _ _ _ _ _ 0 0 hc (fun _ _ => calls_none _ fun _ => rfl) (fun _ _ => calls_none _ fun _ => rfl)
    (r.2.2.2.2.2 o v u a b' c' d e hc (fun k => (s k).1 _ v hv) fun k => (s k).1 _ u fun k => ?_)) (le_of_eq (by ring))
  refine via_self (A k) ▸ Nizk.calls_via_one (fun c => Hop.calls_call _ ?_) (hu k)
  rcases c with ((c | c) | c) | c <;> simp [below, Subjects.holds, Bool.toNat_le]
end Vrf.Symmetric
