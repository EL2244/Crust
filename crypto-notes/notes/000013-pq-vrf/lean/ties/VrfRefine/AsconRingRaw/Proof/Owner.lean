import VrfRefine.AsconRingRaw.Proof.Bounds
import VrfRefine.AsconRing.Proof.GamesOwner
/-! # The owner's game on strings -/
noncomputable section
namespace VrfRefine.AsconRingRaw
open Aeneas Aeneas.Std Classical ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Core
open Common hiding Out
open VrfRefine.AsconRing hiding Family Owns Asks truth AnyKey Honest Secret tables logged reaches Unbiased
open VrfRefine.AsconRingHash hiding tables table back cut
open VrfRefine.AsconRingHash (tables)
open VrfRefine.Raw (Mean Under)
open Quantum (Code)
open Vrf.Ring.Scheme (Act)
variable {κ : Cutter} {L : ℕ} {B α : Type} (μ : PMF B)
abbrev Acts (κ : Cutter) (B : Type) := Act.Reply (owned κ.ω) Out B
abbrev Extra (B : Type) : Vrf.Ring.Block ⊕ Unit → Type := Two (fun _ => Unit) fun _ => B
/-- An owner's call, where a try is first told to the game. -/
def told (κ : Cutter) (L : ℕ) (B : Type) : (x : _) → Prog _ (Two (Long L) (Acts κ B)) (Two (Long L) (Extra B) x)
  | .inl s => if h : ∃ a : In × Vrf.Ring.Block, (Use.output a.1 a.2).string = s then
      right ((owned κ.ω).act (.out h.choose.1 h.choose.2)) >>= fun _ => left (call s) else left (call s)
  | .inr (.inl k) => right ((owned κ.ω).act (.show k)) | .inr (.inr _) => right ((owned κ.ω).act .coin)
theorem out_choose {a : In × Vrf.Ring.Block} (h : ∃ b : In × Vrf.Ring.Block, (Use.output b.1 b.2).string = (Use.output a.1 a.2).string) : h.choose = a := by
  have := string_inj h.choose_spec
  injection this with u v; exact Prod.ext u v
theorem told_out (a : In × Vrf.Ring.Block) : told κ L B (.inl (Use.output a.1 a.2).string) =
    right ((owned κ.ω).act (.out a.1 a.2)) >>= fun _ => left (call (R := Long L) (Use.output a.1 a.2).string) := by
  refine (dif_pos (show ∃ b : In × Vrf.Ring.Block, (Use.output b.1 b.2).string = (Use.output a.1 a.2).string from ⟨a, rfl⟩)).trans ?_
  rw [out_choose]
theorem logged_at (hL : 9624 ≤ L) (G : Bytes → Fin L → Fin 256) (rest) (p : Owner L B α) (e) : fixed G (p.serve (logged μ) e) =
    fixed ((cells κ L).table G rest) ((Raw.freeze G (p.via (told κ L B))).serve (AsconRing.logged (owned κ.ω) μ) e) := by
  rw [Raw.freeze, via_via, serve_via, Common.fixed_serve, Common.fixed_serve]
  congr 1; funext x e
  rcases x with s | k | u
  · by_cases h : ∃ a : In × Vrf.Ring.Block, (Use.output a.1 a.2).string = s
    · obtain ⟨a, rfl⟩ := h
      rw [told_out]
      refine congrArg (fun e => PMF.pure (G _, e)) ((dif_pos ⟨a, rfl⟩).trans ?_)
      rw [out_choose]
      exact congrArg (Event.tried a.1 · :: e) (table_at hL G rest (y := .inr a) rfl).symm
    · rw [show told κ L B (.inl s) = _ from dif_neg h]
      exact congrArg (fun e => PMF.pure (G s, e)) (dif_neg h)
  · rfl
  · rfl
theorem announce_one (G : Bytes → Fin L → Fin 256) (u : (owned κ.ω).Sub) :
    Raw.freeze G ((announce κ u : Owner L B _).via (told κ L B)) = (fun _ => ()) <$> (owned κ.ω).announce u := by
  rw [announce, Scheme.announce]
  have c := told_out (κ := κ) (L := L) (B := B) (u.x, u.v)
  dsimp only at c
  generalize (owned κ.ω).T.keys u.ring = l; generalize (Use.output u.x u.v).string = s at c
  rw [via_bind, via_bind, via_call, c, Raw.freeze, via_bind, forEach_via, forEach_via, _root_.map_bind]
  exact congrArg₂ _ (congrArg _ (funext fun _ => rfl)) rfl
theorem forEach_drop {Q ι γ δ : Type} {R : Q → Type} {f : ι → Prog Q R γ} {g : ι → Prog Q R δ} {d : γ} (h : ∀ i, f i = (fun _ => d) <$> g i)
    (l : List ι) (a : α) : (forEach l f >>= fun _ => pure a) = forEach l g >>= fun _ => pure a := by
  induction l with
  | nil => rfl
  | cons u l ih => simpa only [forEach_cons, LawfulMonad.bind_assoc, pure_bind, h, bind_map_left] using congrArg (fun p => g u >>= fun _ => p) ih
theorem announce_told (G : Bytes → Fin L → Fin 256) (l : List (owned κ.ω).Sub) (a : α) :
    Raw.freeze G ((forEach l (announce κ) >>= fun _ => pure a : Owner L B α).via (told κ L B)) =
      forEach l (owned κ.ω).announce >>= fun _ => pure a := by
  rw [← forEach_drop (announce_one G) l a]
  simp only [Raw.freeze, via_bind, forEach_via, via_pure]
theorem reaches_at (hL : 9624 ≤ L) (c) (G : Bytes → Fin L → Fin 256) (rest Φ) (A : Owner L B _) : reaches κ c G μ Φ A =
    AsconRing.reaches c ((cells κ L).table G rest) μ Φ (Raw.freeze G (A.via (told κ L B))) := by
  rw [reaches, AsconRing.reaches, Vrf.Math.fixed_pr, Vrf.Math.fixed_pr, Vrf.Math.fixed_map, Vrf.Math.fixed_map, logged_at μ hL G rest,
    via_bind, Raw.freeze, via_bind]
  congr 6; funext l
  exact announce_told G _ l
/-- The owner's game after the claims l. -/
def judge (Φ : Goal In Vrf.Ring.Block Out B) (l : List strings.Claim) (e : List (Event In Vrf.Ring.Block Out B)) : Prog _ (Calls κ.ω) Prop :=
  (fun r => Φ r.2 ((owned κ.ω).outputs r.1)) <$> ((owned κ.ω).accepted (show Prog _ _ _ from pure (l.filterMap (sub κ.ω)))).serve
    (AsconRing.logged (owned κ.ω) μ) e
theorem judge_eq (Φ) (A : (owned κ.ω).Owns Out B (List strings.Claim)) : (fun r => Φ r.2 ((owned κ.ω).outputs r.1)) <$>
    ((owned κ.ω).accepted (show Prog _ _ _ from List.filterMap (sub κ.ω) <$> A)).serve (AsconRing.logged (owned κ.ω) μ) [] =
      A.serve (AsconRing.logged (owned κ.ω) μ) [] >>= fun r => judge μ Φ r.1 r.2 := by
  rw [Scheme.accepted]
  erw [bind_map_left, serve_seq, _root_.map_bind]; rfl
def desk (κ : Cutter) (Φ : Goal In Vrf.Ring.Block Out B) : Code Unit (Two (Calls κ.ω) (Acts κ B)) (List strings.Claim) Unit (Calls κ.ω) Prop :=
  ⟨List (Event In Vrf.Ring.Block Out B), fun _ => pure ((), []), fun | .inl x, e => (·, e) <$> call x | .inr c, e => AsconRing.logged (owned κ.ω) μ c e,
    judge μ Φ⟩
theorem back_named {y x} (h : named y = some x) (t) : (bridge κ L).back x.string t = (·, t) <$> (do
    let v ← call (R := Two (Calls κ.ω) (bridge κ L).V) (.inl y)
    Raw.pick x.string default <$> call (R := Two (Calls κ.ω) (bridge κ L).V) (.inr (.inl (⟨y, by simp [h]⟩, [⟨y, v⟩])))) := by
  have e : ∃ c, x.string ∈ (cells κ L).strings c := ⟨⟨y, by simp [h]⟩, List.mem_singleton.2 (congrArg (·.elim [] Use.string) h).symm⟩
  have : e.choose = ⟨y, by simp [h]⟩ := by
    obtain ⟨x', u⟩ := Option.ne_none_iff_exists'.1 e.choose.2
    have j : x.string = x'.string := (List.mem_singleton.1 e.choose_spec).trans (congrArg (·.elim [] Use.string) u)
    exact Subtype.ext (named_inj u (string_inj j ▸ h))
  refine congrArg (Functor.map _) ((dif_pos e).trans ?_)
  rw [this]; rfl
theorem back_none {s} (h : ¬ ∃ y x, named y = some x ∧ x.string = s) (t) :
    (bridge κ L).back s t = (·, t) <$> call (R := Two (Calls κ.ω) (bridge κ L).V) (.inr (.inr s)) := by
  refine congrArg (Functor.map _) (dif_neg fun ⟨c, m⟩ => ?_)
  obtain ⟨x, u⟩ := Option.ne_none_iff_exists'.1 c.2
  exact h ⟨_, x, u, ((List.mem_singleton.1 m).trans (congrArg (·.elim [] Use.string) u)).symm⟩
section
variable {S Q C C' D Z σ : Type} {O : S → Type} {R : Q → Type} {RC : C → Type} {RC' : C' → Type} {RD : D → Type} {V : Z → Type}
theorem own_serve (ζ : (z : Z) → PMF (V z)) (z T) (H : (x : C) → σ → Prog Q R (RC x × σ)) (e) :
    (keeps (V := RC) ζ (.inr z) T).serve H e = (·, e) <$> keeps (V := R) ζ (.inr z) T := by
  simp only [keeps]; cases T z <;> rfl
variable {t : (x : Q) → R x} {ζ : (z : Z) → PMF (V z)} {γ τ : Type} {H : (x : Q ⊕ C) → σ → Prog Q R (Two R RC x × σ)} {e e' : σ} {u : τ}
theorem point_step {y : Q} {z : R y → Z} {g : ∀ v, V (z v) → γ} {T} (h : fixed t (H (.inl y) e) = .pure (t y, e')) :
    fixed t (((((·, u) <$> (call (R := Two R V) (.inl y) >>= fun v => g v <$> call (R := Two R V) (.inr (z v)))).via
      (Raw.Proof.wide RC)).serve (keeps ζ) T).serve H e) =
      (fixed t (keeps (V := R) ζ (.inr (z (t y))) T)).map fun r => (((g _ r.1, u), r.2), e') := by
  simp only [via_map, via_bind, via_call, Raw.Proof.wide, serve_map, serve_seq, serve_call, _root_.map_bind, Functor.map_map,
    keeps.eq_1, bind_map_left, Vrf.Math.fixed_seq, h, PMF.pure_bind, Vrf.Math.fixed_map]
  erw [own_serve, Vrf.Math.fixed_map, PMF.map_comp]; rfl
theorem own_step {z : Z} {T} : fixed t (((((·, u) <$> call (R := Two R V) (.inr z)).via (Raw.Proof.wide RC)).serve (keeps ζ) T).serve H e) =
    (fixed t (keeps (V := R) ζ (.inr z) T)).map fun r => (((r.1, u), r.2), e) := by
  simp only [via_map, via_call, Raw.Proof.wide, serve_map, serve_call, Vrf.Math.fixed_map]
  erw [own_serve, Vrf.Math.fixed_map, PMF.map_comp]; rfl
omit t H e in
theorem two_ways (b : Raw.Bridge O R) (t : (x : Q) → R x) {k : (x : S ⊕ C) → Prog _ (Two O RC') (Two O RC x)}
    {H : (x : Q ⊕ C') → σ → Prog Q R (Two R RC' x × σ)} {r : (x : Q ⊕ C) → Prog D RD (Two R RC x)} {H' : (x : D) → σ → Prog Q R (RD x × σ)}
    (step : ∀ x u T e, fixed t ((((k x).serve (Raw.Proof.backs b RC') u).serve (keeps b.ζ) T).serve H e) =
      fixed t (((Raw.Proof.backs b RC x u).serve (keeps b.ζ) T).serve (fun x e => (r x).serve H' e) e)) (A : Prog _ (Two O RC) α) (e) :
    fixed t ((b.turn (fun _ : Unit => A.via k) ()).serve H e) = fixed t (((b.turn (fun _ : Unit => A) ()).via r).serve H' e) := by
  simp only [Raw.Proof.turn_eq, aside, serve_map, Vrf.Math.fixed_map, serve_via]
  refine congrArg _ (congrArg _ ?_)
  generalize b.start = u; generalize (fun _ => none : (z : b.Z) → Option (b.V z)) = T
  induction A using Prog.induction_do generalizing u T e with
  | hp a => rfl
  | hs _ l f ih => simp only [serve_seq, serve_sample, bind_map_left, Vrf.Math.fixed_seq, ih]
  | hc x f ih => simp only [serve_seq, serve_call, Vrf.Math.fixed_seq, ih, step]
end
theorem acting_eq (Φ) (t : Tabs κ.ω) (A : Owner L B α) :
    fixed t (((bridge κ L).turn (fun _ : Unit => A.via (told κ L B)) ()).serve (desk μ κ Φ).host []) =
      fixed t ((acting κ A).serve (AsconRing.logged (owned κ.ω) μ) []) := by
  refine two_ways _ t (fun x u T e => ?_) A []
  rcases x with s | k | _
  · by_cases h : ∃ y x, named y = some x ∧ x.string = s
    · obtain ⟨y, x, h, rfl⟩ := h
      have j : (∀ a, y ≠ .inr a) → told κ L B (.inl x.string) = left (call (R := Long L) x.string) := fun j => dif_neg fun ⟨a, u⟩ =>
        j a (named_inj h (string_inj u ▸ rfl))
      rw [Raw.Proof.backs_inl, back_named h]
      rcases y with y | a
      · erw [j fun _ => Sum.inl_ne_inr, left, via_call, serve_call, Raw.Proof.backs_inl, back_named h]
        refine (point_step (e' := e) rfl).trans (Eq.symm ?_)
        refine point_step ?_
        rcases y with _ | _ <;> rfl
      · cases h
        have k (s) : fixed t ((((right ((owned κ.ω).act (.out a.1 a.2)) >>= fun _ => left (call (R := Long L) s)).serve
            (Raw.Proof.backs (bridge κ L) (Acts κ B)) u).serve (keeps (bridge κ L).ζ) T).serve (desk μ κ Φ).host e) =
            fixed t (((Raw.Proof.backs (bridge κ L) (Acts κ B) (.inl s) u).serve (keeps (bridge κ L).ζ) T).serve (desk μ κ Φ).host
              (.tried a.1 (t (.inr a)) :: e)) := by
          rw [← serve_call (Raw.Proof.backs (bridge κ L) (Acts κ B)) (.inl s) u]; rfl
        rw [told_out]
        refine (k _).trans ?_
        rw [Raw.Proof.backs_inl, back_named (y := .inr a) rfl]
        refine (point_step (e' := .tried a.1 (t (.inr a)) :: e) rfl).trans (Eq.symm ?_)
        exact point_step rfl
    · erw [show told κ L B (.inl s) = _ from dif_neg fun ⟨a, u⟩ => h ⟨.inr a, _, rfl, u⟩, left, via_call, serve_call, Raw.Proof.backs_inl,
        Raw.Proof.backs_inl, back_none h]
      exact own_step.trans own_step.symm
  · rfl
  · rfl
theorem acting_calls {m' : Bytes ⊕ Vrf.Ring.Block ⊕ Unit → Bool} {o} {m : _ ⊕ Vrf.Ring.Block ⊕ Unit → Bool} {A : Owner L B α} {n}
    (u : A.Calls m' n) (h : ∀ y x, named y = some x → m (.inl y) → m' (.inl x.string)) (h' : ∀ c, m (.inr c) = m' (.inr c))
    (e₁ : ∀ z, o (.world z) = m (.inl (.inl (.inl z)))) (e₂ : ∀ z, o (.hash z) = m (.inl (.inl (.inr z)))) (e₃ : ∀ x v, o (.out x v) = m (.inl (.inr (x, v))))
    (e₄ : ∀ k, o (.show k) = m (.inr (.inl k))) (e₅ : o .coin = m (.inr (.inr ()))) : (acting κ A).Calls o n := by
  refine (Prog.Calls.via (k := 1) (fun x => ?_) (turn_counts (A := fun _ : Unit => A) h h' u)).mono (one_mul n).le
  rcases x with ((z | z) | a) | k | _ <;> refine ⟨?_, fun _ => trivial⟩
  all_goals refine (congrArg Bool.toNat ?_).le.trans (one_mul _).ge
  exacts [e₁ _, e₂ _, e₃ .., e₄ _, e₅]
theorem keys_length {S : Setup} {ℓ X M} [Fintype X] {O} (g) : ((S.coded ℓ X M O).T.keys g).length = S.N := List.length_ofFn
theorem unbiased_of (s : Single) : Unbiased := fun κ L hL X hX B μ A a h q k n u₀ u₁ u₂ u₃ u₄ => by
  intro A''
  let A' : (owned κ.ω).Owner Out B := show Prog _ _ _ from List.filterMap (sub κ.ω) <$> acting κ A
  have f : A'.Fits (fun _ => true) a h q k n 1024 := by
    refine ⟨.map (acting_calls (m := (· matches .inl (.inl (.inl _)))) u₀ (fun y x e c => ?_) (fun _ => rfl) ?_ ?_ ?_ ?_ rfl),
      .map (acting_calls (m := (· matches .inl (.inl (.inr _)))) u₁ (fun y x e c => ?_) (fun _ => rfl) ?_ ?_ ?_ ?_ rfl),
      .map (acting_calls (m := (· matches .inl (.inr _))) u₂ (fun y x e c => ?_) (fun _ => rfl) ?_ ?_ ?_ ?_ rfl),
      .map (acting_calls (m := onSide Sum.isLeft) u₃ (fun _ _ _ c => Bool.noConfusion c) (fun _ => rfl) ?_ ?_ ?_ ?_ rfl),
      Vrf.Nizk.leaves_map_iff.2 (Vrf.Nizk.leaves_via (layer_leaves _ (Vrf.Nizk.leaves_mono u₄ fun l e =>
        ⟨(List.length_filterMap_le ..).trans e, fun u _ => (keys_length (S := setup) (ℓ := lanes) (M := Bytes) u.ring).le⟩)) _)⟩
    all_goals first
      | (rw [onBelow, Sum.elim_inl, kind_named e]; rcases y with (_ | _) | _ <;> first | rfl | cases c)
      | (intros; rfl)
  obtain ⟨-, -, h₁, h₂⟩ := recutAnyKey _ _ _ _ _ _ _ _ design _ _ μ A' blocks_exact fun _ _ => trivial
  refine ⟨h₂ _ _ _ _ _ _ _ f, fun l Φ hΦ => ?_⟩
  let A₁ (_ : Unit) := A.via (told κ L B)
  refine Under.le (((Raw.Proof.tables _ _ _ _ _ _ _ _ (singles (κ := κ) hL).1).1 ((Raw.joint (Long L) (desk μ κ Φ)).run A₁ ()) _).2.1
    fun G rest => ?_) ?_
  · refine ((reaches_at μ hL _ G rest Φ A).trans_le (reaches_le (code_fits s (computes_at hL hX G rest)) μ hΦ _)).trans_eq ?_
    beta_reduce
    rw [judge_eq, Vrf.Math.fixed_pr, Vrf.Math.fixed_pr, Raw.freeze.eq_1 G (Code.run ..),
      Vrf.Math.fixed_via _ _ (Vrf.Math.join G ((cells κ L).table G rest)) (by rintro (_ | _) <;> rfl), Raw.freeze, serve_via]
    refine congrArg (fun p : PMF Prop => (p True).toReal) (Eq.trans (b := value (desk μ κ Φ) ((cells κ L).table G rest) G A₁) ?_ (Eq.symm ?_))
    · exact value_of (c := desk μ κ Φ) A₁ (f := pure ((), [])) rfl (fun _ _ => rfl) (fun _ _ => congrArg _ (serve_call ..)) fun _ _ => rfl
    · exact value_of A₁ rfl (fun _ _ => rfl) (fun _ _ => Vrf.Math.fixed_right ..) fun _ _ => Vrf.Math.fixed_right ..
  · rw [← Raw.Proof.turn_run _ (fun _ _ => rfl), Env.Pr, Raw.Proof.law_of_fixed (Raw.Proof.tabled_random _)
      (p' := (acting κ A).serve (AsconRing.logged (owned κ.ω) μ) [] >>= fun r => judge μ Φ r.1 r.2) fun t => ?_, ← judge_eq,
      ← hashes_random (owned κ.ω) _ (fun _ => unif_inst) (fun _ => unif_inst) fun _ => unif_inst, ← Env.Pr, ← reaches_eq]
    · have := ((codedAnyKey setup lanes In Bytes Out B .none small μ A'' _ _ _ _ _ _ _ (h₂ _ _ _ _ _ _ _ f)).2 l).2 Φ
      simp only [nv_eq, Nat.cast_mul, Nat.cast_ofNat] at this
      exact (h₁ Φ hΦ).trans this
    · exact (Vrf.Math.fixed_seq t (Prog.serve ..) _).trans ((congrArg (PMF.bind · _) (acting_eq μ Φ t A)).trans (Vrf.Math.fixed_seq ..).symm)
end VrfRefine.AsconRingRaw
