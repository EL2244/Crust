import Vrf.Symmetric.Many.Proof.DeltaHold
import Vrf.Symmetric.Many.Proof.Renamed
/-! # A verdict passes through the renamer, the asker and the lister -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Vrf.Core Function
open Vrf.Math hiding val
open Vole hiding fixed_map fixed_bind
open Quantum (Code Tabled)
open Quantum.Borrow (past)
open Common hiding right
open Nizk (World own Asker Ask)
open scoped ENNReal
variable {G Z W P P' K : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {N : ℕ} {rel rel' : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (T : Watch V F.St P) (g : (c : G ⊕ Z) → Two RG V c) (good : F.Key → Prop) (once : Prop) (y₀ : F.Val)
  (φ : Prop → Prop)
def asker₂ : Code (Fin N → F.PK) (Two (Two RG V) (proving F N Γ).guessing.Reply) (Prop × List (Seat F N)) Unit (Ask.Reply (S := F.St) (W := W) RG V P) Prop :=
  { asker F N Γ good once with last := fun w s => (φ w.1 ∨ ·) <$> (asker F N Γ good once).last w.2 s }
def lister₂ : Code (Fin N → F.PK) (Two (Two RG V) (proving F N Γ).guessing.Reply) (Prop × List (Seat F N)) (Fin N → F.PK)
    (Two (Two RG V) (keys F N).values.guessing.Reply) (Prop × List (Fin N × K)) :=
  { lister F N Γ T once y₀ with last := fun w s => (w.1, ·) <$> (lister F N Γ T once y₀).last w.2 s }
variable (B : (proving F N Γ).guessing.Player (Prop × List (Seat F N)))
theorem verdict_real (h : F.Honest Γ good) (same : ∀ s s', Γ.same s s' → s.pk = s'.pk ∧ s.x = s'.x) (o : once → ∀ g s w, ∃ π, fixed g (Γ.prove s w) = .pure π) :
    fixed g (((proving F N Γ).guessing.game (verdict F Γ φ)).run B ()) True ≤ fixed g (Γ.real ((asker₂ F Γ good once φ).run B ())) True := by
  have e : Γ.real ((asker₂ F Γ good once φ).run B ()) = (keys F N).keygen >>= fun y => reads F N y.1 >>= fun d =>
      (B y.1).serve (Law.nest (asker F N Γ good once).host Γ.realHost) (((d, fun _ => none), y.1, y.2, []), []) >>= fun r =>
        (fun e => φ r.1.1 ∨ e ∨ ∃ i, ¬ good (r.2.1.2.2.1 i)) <$> shown F N Γ r.1.2 r.2.1.2 := by
    rw [Nizk.System.real, Frame.run_nest]
    simp only [asker₂, asker, serve_seq, Frame.up_real, bind_map_left, serve_pure, LawfulMonad.bind_assoc, pure_bind, serve_map, Functor.map_map,
      _root_.map_bind]
  rw [e, ← mean_ind_true, ← mean_ind_true]
  simp only [Quantum.Code.run, System.game, fixed_seq, fixed_map, mean_bind, mean_map, fixed_reads, mean_pure]
  refine mean_mono _ fun y hy => ?_
  obtain ⟨y, e, hz⟩ : ∃ u : (Fin N → F.PK) × (Fin N → F.Key), y = (fun i => (u.1 i, u.2 i)) ∧ ∀ i, (u.1 i, u.2 i) ∈ (fixed g F.keygen).support :=
    ⟨(_, _), rfl, mem_all hy⟩
  subst e
  by_cases hk' : (∃ i, ¬ good (y.2 i)) ∨ ¬ Injective y.1
  swap
  · have := congrArg (mean · ind) (real_run F Γ g y.1 y.2 good once (.of h same hz hk') o (B y.1) fun w s => fixed g (verdict F Γ φ w s))
    simp only [mean_bind] at this
    refine this.trans_le (mean_mono _ fun _ _ => ?_)
    rw [verdict, fixed_map, mean_map]; exact mean_mono _ fun _ _ => ind_mono (Or.imp_right .inl)
  refine (mean_le_one fun _ => mean_le_one ind_le_one).trans (one_le_mean fun r hr => ?_)
  erw [Law.serve_serve, fixed_map] at hr
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨a, b⟩ := fixed_leaves g (Nizk.leaves_served (Nizk.leaves_serve (Inv := fun s => s.2.1 = y.1 ∧ s.2.2.1 = y.2)
    (fun c s e => Nizk.leaves_mono (asker_key F Γ good once c s) fun _ e' => ⟨e'.1.trans e.1, e'.2.trans e.2⟩) (B y.1) ⟨rfl, rfl⟩) _ _) r' hr'
  refine ((congrArg (mean · _) (fixed_shown F Γ g ..)).trans (mean_pure ..)).ge.trans' (ind_pos (.inr ?_)).ge
  exact hk'.elim (fun c => .inr (b ▸ c)) fun c => .inl (.inr (a ▸ c))
/-- The verdict meets φ, or the listing game is won. -/
def either : (keys F N).values.guessing.Goal (Prop × List (Fin N × K)) := fun w s => (φ w.1 ∨ ·) <$> (F.keyed.listsAny N) w.2 s
theorem verdict_ideal (h : F.Honest Γ good) (q : F.Quiet Γ T) (h0 : ∀ z, Γ.set Γ.start z = none) (same : ∀ s s', Γ.same s s' → s.pk = s'.pk ∧ s.x = s'.x)
    (o : ¬ once → ∀ z, T.salted z = []) :
    fixed g (Prod.fst <$> Γ.ideal true (Γ.orGuessed (T.run ((asker₂ F Γ good once φ).run B ())))) True ≤
      fixed g (((keys F N).values.guessing.game (either F φ)).run ((lister₂ F Γ T once y₀).run B) ()) True +
        fixed g ((fun y => (∃ i, ¬ good (y.2 i)) ∨ ¬ Injective y.1) <$> (keys F N).keygen) True := by
  obtain ⟨loud, q, q₁, q₂⟩ := q
  have q₁ : Law.Calls (Sum.elim (fun _ => false) loud) (keys F N).keygen 0 := Law.calls_map.2 (Hop.calls_each (n := 0) fun _ => q₁)
  have q₂ (pk) : Law.Calls (Sum.elim (fun _ => false) loud) (reads F N pk) 0 := Hop.calls_each (n := 0) fun _ => q₂ _
  rw [Frame.ideal_eq, Frame.run_nest, ← mean_ind_true, ← mean_ind_true, ← mean_ind_true]
  have mem (y) (hy : y ∈ (fixed g (keys F N).keygen).support) (i) : (y.1 i, y.2 i) ∈ (fixed g F.keygen).support := by
    rw [fixed_map] at hy
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact mem_all hu i
  refine .trans ?_ (add_le_add (le_of_eq ((congrArg (mean · ind) ((congrArg (fixed g) (bind_map_left ..)).trans (fixed_seq ..))).trans
    (mean_bind ..)).symm) (le_of_eq ((congrArg (mean · ind) (fixed_map ..)).trans (mean_map ..)).symm))
  rw [← mean_add]
  refine le_of_eq_of_le ((congrArg (mean · _) ((fixed_map ..).trans (congrArg _ ((congrArg (fixed g) ((congrArg (· >>= _) (serve_seq ..)).trans
    (bind_assoc ..))).trans (fixed_seq ..))))).trans ((mean_map ..).trans (mean_bind ..)))
    (F.up_sim Γ T g q₁ _ (fun z h => ⟨h0 z, q z h⟩) fun y hy a j => ?_)
  by_cases hk : (∃ i, ¬ good (y.2 i)) ∨ ¬ Injective y.1
  · exact (mean_le_one fun _ => ind_le_one _).trans (le_add_left (ind_pos hk).ge)
  have f := Fine.of h same (mem y hy) hk
  simp only [fixed_seq, mean_bind]
  refine le_of_eq_of_le ((congrArg (mean · _) ((congrArg (fixed g) (serve_seq ..)).trans (fixed_seq ..))).trans (mean_bind ..)) (le_add_right ?_)
  refine ((F.up_sim Γ T g (q₂ y.1) _ (fun z h => ⟨h0 z, q z h⟩) (ψ := fun _ => _) fun d hd b j' => ?_).trans (mean_const ..).le)
  rw [fixed_reads] at hd
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hd
  have e : fixed g (((lister₂ F Γ T once y₀).first y.1).serve (keys F N).values.guessing.host (y.1, y.2, [])) =
      .pure ((y.1, y.1, datas F g y.1, fun _ => none, Γ.start, []), y.1, y.2, []) := by
    simp only [lister₂, lister, serve_seq, left_values, bind_map_left, fixed_seq, fixed_reads, PMF.pure_bind]; rfl
  refine (mean_pure ..).trans_le (.trans ?_ (congrArg (fun p => mean (fixed g p) _) (Frame.run_nest ..)).ge)
  simp only [System.game]
  rw [fixed_seq, e, PMF.pure_bind, fixed_seq, mean_bind, Qrom.Normal.fixed_serve, Qrom.Normal.fixed_serve]
  refine Qrom.Normal.run_le (h := asking F Γ T g once good) (h' := listing F Γ T g once y₀) (Tied F Γ g y.1 y.2 once) (fun _ => False)
    (fun _ _ h => h.elim) (fun c s t j φ φ' H _ => ideal_step F Γ T g _ _ once good y₀ f o c s t j φ φ' H) (fun _ _ h => h.elim)
    (fun w s t j => ?_) _
    ⟨_, _, _, _, _, _, _, _, rfl, rfl, fun u => (j' u).trans (j u), by simp [Served], by simp, by simp, by simp, by simp, by simp, False.elim⟩
  refine le_of_eq_of_le ((congrArg (fun p => mean (fixed g p) _) (serve_map ..)).trans ((congrArg (mean · _) (fixed_map ..)).trans (mean_map ..)))
    (le_of_le_of_eq ?_ ((congrArg (fun p => mean (fixed g p) _) (serve_map ..)).trans ((congrArg (mean · _) (fixed_map ..)).trans (mean_map ..))).symm)
  by_cases a : φ w.1
  · exact (mean_le_one fun _ => ind_le_one _).trans (one_le_mean fun _ _ => ((mean_pure ..).trans (ind_pos (.inl a))).ge)
  refine (mean_mono _ fun r _ => ind_mono ?_).trans ((ideal_last F Γ T g good once y₀ _ _ f (fun i => not_not.1 fun c => hk (.inl ⟨i, c⟩)) w.2 s t j).trans
    (mean_mono _ fun _ _ => (ind_mono .inr).trans (mean_pure ..).ge))
  exact Or.imp_left (Or.imp_left (·.resolve_left a))
theorem either_le (C : (keys F N).values.guessing.Player (Prop × List (Fin N × K))) :
    fixed g (((keys F N).values.guessing.game (either F φ)).run C ()) True ≤
      fixed g (((keys F N).values.guessing.game fun w _ => pure (φ w.1)).run C ()) True +
      fixed g (((keys F N).values.guessing.game (F.keyed.listsAny N)).run (fun k => Prod.snd <$> C k) ()) True := by
  simp only [← mean_ind_true, Quantum.Code.run, System.game, fixed_seq, mean_bind, serve_map, fixed_map, mean_map, ← mean_add]
  exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => (mean_pure ..).trans_le ((ind_or_le ..).trans (add_le_add (mean_pure ..).ge (mean_pure ..).ge))
theorem snd_lister (k) : Prod.snd <$> (lister₂ F Γ T once y₀).run B k = (lister F N Γ T once y₀).run (fun k => Prod.snd <$> B k) k := by
  simp only [Code.run, lister₂, _root_.map_bind, serve_map, bind_map_left, Functor.map_map, id_map']

variable [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] (Γ' : Nizk.System rel' V P' K) (J : Subjects V F.St) (rc : P → P')
def renamer₂ : Code (Fin N → F.PK) (Two (Two RG V) (proving F N Γ').guessing.Reply) (Prop × List (Seat F N)) (Fin N → F.PK)
    (Two (Two RG V) (proving F N Γ).guessing.Reply) (Prop × List (Seat F N)) := { renamer F N Γ Γ' J rc with last := fun w _ => pure w }
variable (B : (proving F N Γ').guessing.Player (Prop × List (Seat F N)))
theorem snd_renamer (k) : Prod.snd <$> (renamer₂ F Γ Γ' J rc).run B k = (renamer F N Γ Γ' J rc).run (fun k => Prod.snd <$> B k) k := by
  simp only [Code.run, renamer₂, _root_.map_bind, serve_map, bind_map_left, map_pure]; rfl
theorem verdict_le {m} (hm : ∀ c, J.holds c → m c) (h : F.Renames Γ' Γ J rc) (pk k) (c : ∀ p, Law.Calls m (F.read p) 0) :
    fixed g (((B pk).serve (proving F N Γ').guessing.host (pk, k, []) >>= fun r => verdict F Γ' φ r.1 r.2).via
      (J.world (swaps F pk (datas F g pk)))) True ≤
    fixed g (((renamer₂ F Γ Γ' J rc).run B pk).serve (proving F N Γ).guessing.host (pk, k, []) >>= fun r => verdict F Γ φ r.1 r.2) True := by
  have e : fixed g (((renamer₂ F Γ Γ' J rc).first pk).serve (proving F N Γ).guessing.host (pk, k, [])) = .pure ((pk, pk, datas F g pk), pk, k, []) := by
    simp only [renamer₂, renamer, serve_map, left_proving, fixed_map, fixed_reads, PMF.pure_map]
  rw [Frame.run_nest, via_bind, via_serve, ← mean_ind_true, ← mean_ind_true, LawfulMonad.bind_assoc, fixed_seq, fixed_seq, e, PMF.pure_bind,
    LawfulMonad.bind_assoc, fixed_seq, mean_bind, mean_bind, Qrom.Normal.fixed_serve, Qrom.Normal.fixed_serve]
  refine Qrom.Normal.run_le (Matched F Γ' Γ g pk k) (fun _ => False) (fun _ _ h => h.elim)
    (fun a s t j φ φ' H _ => named_step F Γ' Γ J rc g hm h pk k c a s t j φ φ' H) (fun _ _ h => h.elim) ?_ _ ⟨_, _, rfl, rfl, by simp, by simp⟩
  rintro w _ _ ⟨l', l, rfl, rfl, i⟩
  change mean (fixed g ((verdict F Γ' φ w (pk, k, l')).via _)) ind ≤ mean (fixed g (verdict F Γ φ w (pk, k, l))) ind
  rw [verdict, via_map, F.quiet_world J (m := Sum.elim (fun _ => false) fun _ => true) (fun c h => by cases c; exacts [h, rfl]) (shown_calls F Γ' _ _) ?_,
    verdict, fixed_map, fixed_map, fixed_shown, fixed_shown, PMF.pure_map, PMF.pure_map, mean_pure, mean_pure]
  · refine ind_mono (Or.imp_right (Or.imp_left fun ⟨x, y, m, a, b, c⟩ => ?_))
    obtain ⟨m, a, b⟩ := i.hits x y m a b
    exact ⟨x, y, m, a, b, c.imp_right (i.acts x y).1⟩
  refine noDraw_map _ ?_
  induction w.2 with
  | nil => trivial
  | cons x w ih => rw [List.mapM_cons]; exact noDraw_bind (noDraw_map _ (F.plain_value ..)) fun _ => noDraw_bind ih fun _ => trivial
theorem verdict_named {E m} (hE : Steady E) (hl : J.Loose m E) (h : F.Renames Γ' Γ J rc) (c₁ : Law.Calls m F.keygen 0)
    (c₂ : ∀ pk, Law.Calls m (F.read pk) 0) : (proving F N Γ').guessing.chance E (verdict F Γ' φ) B ≤
      (proving F N Γ).guessing.chance E (verdict F Γ φ) ((renamer₂ F Γ Γ' J rc).run B) := by
  let p : World RG V (((Fin N → F.PK) × (Fin N → F.Key)) × (Fin N → F.D)) := (keys F N).keygen >>= fun y => (y, ·) <$> reads F N y.1
  let k (a : ((Fin N → F.PK) × (Fin N → F.Key)) × (Fin N → F.D)) :=
    (B a.1.1).serve (proving F N Γ').guessing.host (a.1.1, a.1.2, []) >>= fun r => verdict F Γ' φ r.1 r.2
  have e₁ : (proving F N Γ').guessing.chance E (verdict F Γ' φ) B = E.Pr (p >>= k) := hE.eq fun g => by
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
  exact (mean_ind_true _).trans_le ((verdict_le F Γ g φ Γ' J rc B hl.1 h y.1 y.2 c₂).trans (mean_ind_true _).ge)
end Vrf.Symmetric.Many
