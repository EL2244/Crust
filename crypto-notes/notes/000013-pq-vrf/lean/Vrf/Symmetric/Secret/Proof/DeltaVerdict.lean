import Vrf.Symmetric.Secret.Proof.DeltaHold
import Vrf.Symmetric.Proof.Loose
/-! # A verdict passes through the renamer, the asker and the lister -/
noncomputable section
namespace Vrf.Symmetric.Frame
open Classical Vrf.Core Function
open Vrf.Math hiding val
open Vole hiding fixed_map fixed_bind
open Common hiding right
open Nizk (World own Asker Ask)
open Quantum (Code)
open scoped ENNReal
variable {G Z W P P' K : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {rel rel' : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (T : Watch V F.St P) (g : (c : G ⊕ Z) → Two RG V c) (good : F.Key → Prop) (once : Prop) (y₀ : F.Val)
  (φ : Prop → Prop)
def asker₂ : Code F.PK (Two (Two RG V) (F.proving Γ).guessing.Reply) (Prop × List F.In) Unit (Ask.Reply (S := F.St) (W := W) RG V P) Prop :=
  { F.asker Γ good once with last := fun w s => (φ w.1 ∨ ·) <$> (F.asker Γ good once).last w.2 s }
def lister₂ : Code F.PK (Two (Two RG V) (F.proving Γ).guessing.Reply) (Prop × List F.In) F.PK
    (Two (Two RG V) F.keyed.values.guessing.Reply) (Prop × List K) :=
  { F.lister Γ T once y₀ with last := fun w s => (w.1, ·) <$> (F.lister Γ T once y₀).last w.2 s }
variable (B : (F.proving Γ).guessing.Player (Prop × List F.In))
theorem verdict_real (h : F.Honest Γ good) (same : ∀ s s', Γ.same s s' → s.x = s'.x) (o : once → ∀ g s w, ∃ π, fixed g (Γ.prove s w) = .pure π) :
    fixed g (((F.proving Γ).guessing.game (F.verdict Γ φ)).run B ()) True ≤ fixed g (Γ.real ((F.asker₂ Γ good once φ).run B ())) True := by
  have e : Γ.real ((F.asker₂ Γ good once φ).run B ()) = F.keygen >>= fun y => F.read y.1 >>= fun d =>
      (B y.1).serve (Law.nest (F.asker Γ good once).host Γ.realHost) (((d, fun _ => none), y.1, y.2, []), []) >>= fun r =>
        (fun e => φ r.1.1 ∨ e ∨ ¬ good r.2.1.2.2.1) <$> F.shown Γ r.1.2 r.2.1.2 := by
    rw [Nizk.System.real, run_nest]
    simp only [asker₂, asker, serve_seq, up_real, bind_map_left, serve_pure, LawfulMonad.bind_assoc, pure_bind, serve_map, Functor.map_map,
      _root_.map_bind]
  rw [e, ← mean_ind_true, ← mean_ind_true]
  simp only [Quantum.Code.run, System.game, fixed_seq, fixed_map, mean_bind, mean_map, fixed_read, mean_pure]
  refine mean_mono _ fun y hy => ?_
  by_cases hk : good y.2
  · have := congrArg (mean · ind) (F.real_run Γ g y.1 y.2 good once (.of h same hy hk) o (B y.1) fun w s => fixed g (F.verdict Γ φ w s))
    simp only [mean_bind] at this
    refine this.trans_le (mean_mono _ fun _ _ => ?_)
    rw [verdict, fixed_map, mean_map]; exact mean_mono _ fun _ _ => ind_mono (Or.imp_right .inl)
  refine (mean_le_one fun _ => mean_le_one ind_le_one).trans (one_le_mean fun r hr => one_le_mean fun _ _ => (ind_pos (.inr (.inr ?_))).ge)
  erw [Law.serve_serve, fixed_map] at hr
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have := fixed_leaves g (Nizk.leaves_served (Nizk.leaves_serve (Inv := fun s => s.2.2.1 = y.2)
    (fun c s e => Nizk.leaves_mono (F.asker_key Γ good once c s) fun _ e' => e'.trans e) (B y.1) rfl) _ _) r' hr'
  exact this ▸ hk
/-- The verdict meets φ, or the listing game is won. -/
def either : F.keyed.values.guessing.Goal (Prop × List K) := fun w s => (φ w.1 ∨ ·) <$> F.keyed.lists w.2 s
theorem verdict_ideal (h : F.Honest Γ good) (q : F.Quiet Γ T) (h0 : ∀ z, Γ.set Γ.start z = none) (same : ∀ s s', Γ.same s s' → s.x = s'.x)
    (o : ¬ once → ∀ z, T.salted z = []) :
    fixed g (Prod.fst <$> Γ.ideal true (Γ.orGuessed (T.run ((F.asker₂ Γ good once φ).run B ())))) True ≤
      fixed g ((F.keyed.values.guessing.game (F.either φ)).run ((F.lister₂ Γ T once y₀).run B) ()) True +
        fixed g ((¬ good ·.2) <$> F.keygen) True := by
  obtain ⟨loud, q, q₁, q₂⟩ := q
  rw [ideal_eq, run_nest, ← mean_ind_true, ← mean_ind_true, ← mean_ind_true]
  simp only [Quantum.Code.run, System.game, fixed_seq, fixed_map, mean_bind, mean_map]
  rw [← mean_add]
  simp only [← Quantum.Code.run.eq_def]
  refine le_of_eq_of_le (by simp only [asker₂, asker, serve_seq, fixed_seq, mean_bind]; rfl)
    (F.up_sim Γ T g q₁ _ (fun z h => ⟨h0 z, q z h⟩) fun y hy a j => ?_)
  by_cases hk : good y.2
  swap
  · exact (mean_le_one fun _ => mean_le_one fun _ => mean_le_one fun _ => mean_le_one fun _ => ind_le_one _).trans (le_add_left (ind_pos hk).ge)
  have f := Fine.of h same hy hk
  refine le_add_right ((F.up_sim Γ T g (q₂ y.1) _ (fun z h => ⟨h0 z, q z h⟩) (ψ := fun _ => _) fun d hd b j' => ?_).trans (mean_const ..).le)
  rw [fixed_read] at hd
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hd
  have e : fixed g (((F.lister₂ Γ T once y₀).first y.1).serve F.keyed.values.guessing.host (y.1, y.2, [])) =
      .pure ((y.1, y.1, F.data g y.1, fun _ => none, Γ.start, []), y.1, y.2, []) := by
    simp only [lister₂, lister, serve_seq, left_values, bind_map_left, fixed_seq, fixed_read, PMF.pure_bind]; rfl
  refine (mean_pure ..).trans_le (.trans ?_ (congrArg (fun p => mean (fixed g p) _) (run_nest ..)).ge)
  rw [fixed_seq, e, PMF.pure_bind, fixed_seq, mean_bind, Qrom.Normal.fixed_serve, Qrom.Normal.fixed_serve]
  refine Qrom.Normal.run_le (h := F.asking Γ T g once good) (h' := F.listing Γ T g once y₀) (F.Tied Γ g y.1 y.2 once) (fun _ => False)
    (fun _ _ h => h.elim) (fun c s t j φ φ' H _ => F.ideal_step Γ T g _ _ once good y₀ f o c s t j φ φ' H) (fun _ _ h => h.elim)
    (fun w s t j => ?_) _
    ⟨_, _, _, _, _, _, _, _, rfl, rfl, fun u => (j' u).trans (j u), by simp [Served], by simp, by simp, by simp, by simp, by simp, False.elim⟩
  refine le_of_eq_of_le ((congrArg (fun p => mean (fixed g p) _) (serve_map ..)).trans ((congrArg (mean · _) (fixed_map ..)).trans (mean_map ..)))
    (le_of_le_of_eq ?_ ((congrArg (fun p => mean (fixed g p) _) (serve_map ..)).trans ((congrArg (mean · _) (fixed_map ..)).trans (mean_map ..))).symm)
  by_cases a : φ w.1
  · exact (mean_le_one fun _ => ind_le_one _).trans (one_le_mean fun _ _ => ((mean_pure ..).trans (ind_pos (.inl a))).ge)
  refine (mean_mono _ fun r _ => ind_mono ?_).trans ((F.ideal_last Γ T g good once y₀ _ _ f hk w.2 s t j).trans
    (mean_mono _ fun _ _ => (ind_mono .inr).trans (mean_pure ..).ge))
  exact Or.imp_left (Or.imp_left (·.resolve_left a))
theorem either_le (C : F.keyed.values.guessing.Player (Prop × List K)) :
    fixed g ((F.keyed.values.guessing.game (F.either φ)).run C ()) True ≤
      fixed g ((F.keyed.values.guessing.game fun w _ => pure (φ w.1)).run C ()) True +
      fixed g ((F.keyed.values.guessing.game F.keyed.lists).run (fun k => Prod.snd <$> C k) ()) True := by
  simp only [← mean_ind_true, Quantum.Code.run, System.game, fixed_seq, mean_bind, serve_map, fixed_map, mean_map, ← mean_add]
  exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => (mean_pure ..).trans_le ((ind_or_le ..).trans (add_le_add (mean_pure ..).ge (mean_pure ..).ge))
theorem snd_lister (k) : Prod.snd <$> (F.lister₂ Γ T once y₀).run B k = (F.lister Γ T once y₀).run (fun k => Prod.snd <$> B k) k := by
  simp only [Code.run, lister₂, _root_.map_bind, serve_map, bind_map_left, Functor.map_map, id_map']

variable [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] (Γ' : Nizk.System rel' V P' K) (J : Subjects V F.St) (rc : P → P')
def renamer₂ : Code F.PK (Two (Two RG V) (F.proving Γ').guessing.Reply) (Prop × List F.In) F.PK
    (Two (Two RG V) (F.proving Γ).guessing.Reply) (Prop × List F.In) := { F.renamer Γ' Γ J rc with last := fun w _ => pure w }
variable (B : (F.proving Γ').guessing.Player (Prop × List F.In))
theorem snd_renamer (k) : Prod.snd <$> (F.renamer₂ Γ Γ' J rc).run B k = (F.renamer Γ' Γ J rc).run (fun k => Prod.snd <$> B k) k := by
  simp only [Code.run, renamer₂, _root_.map_bind, serve_map, bind_map_left, map_pure]; rfl
theorem verdict_le {m} (hm : ∀ c, J.holds c → m c) (h : F.Renames Γ' Γ J rc) (pk k) (c : Law.Calls m (F.read pk) 0) :
    fixed g (((B pk).serve (F.proving Γ').guessing.host (pk, k, []) >>= fun r => F.verdict Γ' φ r.1 r.2).via
      (J.world (F.flips fun _ => pure (F.data g pk)))) True ≤
    fixed g (((F.renamer₂ Γ Γ' J rc).run B pk).serve (F.proving Γ).guessing.host (pk, k, []) >>= fun r => F.verdict Γ φ r.1 r.2) True := by
  have e : fixed g (((F.renamer₂ Γ Γ' J rc).first pk).serve (F.proving Γ).guessing.host (pk, k, [])) = .pure ((pk, F.data g pk), pk, k, []) := by
    simp only [renamer₂, renamer, serve_map, left_proving, fixed_map, fixed_read, PMF.pure_map]
  rw [run_nest, via_bind, via_serve, ← mean_ind_true, ← mean_ind_true, LawfulMonad.bind_assoc, fixed_seq, fixed_seq, e, PMF.pure_bind,
    LawfulMonad.bind_assoc, fixed_seq, mean_bind, mean_bind, Qrom.Normal.fixed_serve, Qrom.Normal.fixed_serve]
  refine Qrom.Normal.run_le (F.Matched Γ' Γ g pk k) (fun _ => False) (fun _ _ h => h.elim)
    (fun a s t j φ φ' H _ => F.named_step Γ' Γ J rc g hm h pk k c a s t j φ φ' H) (fun _ _ h => h.elim) ?_ _ ⟨_, _, rfl, rfl, by simp, by simp⟩
  rintro w _ _ ⟨l', l, rfl, rfl, i⟩
  change mean (fixed g ((F.verdict Γ' φ w (pk, k, l')).via _)) ind ≤ mean (fixed g (F.verdict Γ φ w (pk, k, l))) ind
  rw [verdict, via_map, F.quiet_world J (m := Sum.elim (fun _ => false) fun _ => true) (fun c h => by cases c; exacts [h, rfl]) (F.shown_calls Γ' _ _) ?_,
    verdict, fixed_map, fixed_map, fixed_shown, fixed_shown, PMF.pure_map, PMF.pure_map, mean_pure, mean_pure]
  · refine ind_mono (Or.imp_right fun ⟨x, y, m, a, b, c⟩ => ?_)
    obtain ⟨m, a, b⟩ := i.hits x y m a b
    exact ⟨x, y, m, a, b, c.imp_right (i.acts x y).1⟩
  refine noDraw_map _ ?_
  induction w.2 with
  | nil => trivial
  | cons x w ih => rw [List.mapM_cons]; exact noDraw_bind (noDraw_map _ (F.plain_value ..)) fun _ => noDraw_bind ih fun _ => trivial
theorem verdict_named {E m} (hE : Steady E) (hl : J.Loose m E) (h : F.Renames Γ' Γ J rc) (c₁ : Law.Calls m F.keygen 0)
    (c₂ : ∀ pk, Law.Calls m (F.read pk) 0) : (F.proving Γ').guessing.chance E (F.verdict Γ' φ) B ≤
      (F.proving Γ).guessing.chance E (F.verdict Γ φ) ((F.renamer₂ Γ Γ' J rc).run B) := by
  let p : World RG V ((F.PK × F.Key) × F.D) := F.keygen >>= fun y => (y, ·) <$> F.read y.1
  let k (a : (F.PK × F.Key) × F.D) := (B a.1.1).serve (F.proving Γ').guessing.host (a.1.1, a.1.2, []) >>= fun r => F.verdict Γ' φ r.1 r.2
  have e₁ : (F.proving Γ').guessing.chance E (F.verdict Γ' φ) B = E.Pr (p >>= k) := hE.eq fun g => by
    simp only [p, k, Quantum.Code.run, System.game, fixed_seq, fixed_map, fixed_read, PMF.pure_map, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]
  have e₂ := hl.2 _ _ p (fun a => F.flips fun _ => pure a.2) k (Hop.calls_add (m := 0) (n := 0) c₁ fun _ => Law.calls_map.2 (c₂ _))
    (fun a => F.noDraw_swap a.2) fun a g => by
      rw [val_swap]; exact flip_flip (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  rw [e₁, Env.Pr, e₂]
  refine hE.pr_le fun g => ?_
  rw [← mean_ind_true, ← mean_ind_true]
  simp only [p, System.game, fixed_seq g F.keygen, fixed_seq g (_ <$> _), LawfulMonad.bind_assoc, fixed_map,
    fixed_read, PMF.pure_map, mean_bind, mean_map, PMF.pure_bind]
  refine .trans ?_ ((congrArg (mean · ind) ((congrArg (fixed g) (bind_map_left ..)).trans (fixed_seq ..))).trans (mean_bind ..)).ge
  exact mean_mono _ fun (y : F.PK × F.Key) _ => (mean_ind_true _).trans_le
    ((F.verdict_le Γ g φ Γ' J rc B hl.1 h y.1 y.2 (c₂ _)).trans (mean_ind_true _).ge)
end Vrf.Symmetric.Frame
