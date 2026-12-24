import Vrf.Symmetric.Written.Statement
import Vrf.Symmetric.AnyKey.Proof.OnBytes
import Vrf.Qrom.Played
/-! # Strings keep δ and the counts -/
noncomputable section
namespace Vrf.Symmetric.Writing
open Classical Vrf.Core Vole Qrom Function
open Common hiding beside right
variable {Q Q' Z Z' α : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type} {S : Scheme Q R} {C : Writing S R'}
  {back : (y : Q') → Prog (Q ⊕ Z) (Two R V) (R' y)} {E : Env Q R} {E' : Env Q' R'} {ρ : (z : Z) → PMF (V z)} (U : S.Users)
  {own : (z : Q) → Prog (Q' ⊕ Z') (Two R' V') (R z)} {ρ' : (z : Z') → PMF (V' z)} (M : (S.system U).Sim) [Nonempty S.Out]
theorem Faithful.real (H : C.Faithful back E E' ρ) (A : (C.scheme.system U).Player Prop) :
    (C.scheme.system U).real E' A = (S.system U).real E ((C.player back U ρ Prop).run A) := by
  have un : C.Undone back fun z => call (R := Two R V) (.inl z) := ⟨H.keygen, H.eval, H.prove, H.key⟩
  rw [Proof.realIsChance _ _ _ _ _, Proof.realIsChance _ _ _ _ _, System.chance, System.chance, Via.pr H.law, game_run, game_run, via_bind, un.start,
    bind_map_left]
  simp only [Layer.run, Normal.aside_serve, Normal.aside_bind]
  rw [Normal.bind_aside, ← Normal.beside_pr]
  simp only [via_bind, via_serve, via_pure]
  refine Prog.Same.pr (.right _ fun y => ?_) _
  refine .trans ?_ (.of_eq (Normal.serve_nest (A (C.put ∘ y.1)) (C.player back U ρ Prop).host (fun r => pure r.1) _ _ () _).symm)
  refine Math.serve_same (fun s t => s = C.lift U t.2) ?_ ?_ _ rfl
  · rintro a _ t rfl; exact .refl _
  rintro x _ ⟨⟨⟩, t⟩ rfl F F' hF
  have f (r s) : (F (r, C.lift U s)).Same (F' (r, (), s)) := hF r _ ((), s) rfl
  rcases x with y | c
  · simp only [System.host, via_map, via_call, bind_map_left, Law.nest, serve_map, serve_via]
    rw [show (fun x s => Prog.serve (Normal.beneath V (S.system U).host) _ s) = fun x s => (·, s) <$> call x from ?_, serve_still, via_self]
    · rw [bind_map_left]; exact .right _ fun _ => f _ _
    funext x s
    rcases x with x | z
    · simp only [left, via_call, serve_call, Normal.beneath, System.host, via_map]
    · simp only [Core.right, via_call, serve_call, Normal.beneath]
  · simp only [un.ask, Law.nest, serve_map, left, via_call, serve_call, Normal.beneath, Functor.map_map]
    rw [bind_map_left, bind_map_left]
    exact .right _ fun r => f _ r.2
/-- The oracles on strings, the simulator's oracles, and a table of outputs in Y. -/
abbrev Low (R' : Q' → Type) (V : Z → Type) (V' : Z' → Type) (Y : Type) : Q' ⊕ ((Z ⊕ Z') ⊕ M.Z) ⊕ (S.system U).Entry → Type :=
  Two R' (Two (Two (Two V V') M.V) fun _ => Y)
variable (own) in
/-- The calls of M's code, where out reads the table. -/
def lower {Y : Type} (out : Y → S.Out) : (c : Q ⊕ M.Z ⊕ (S.system U).Entry) →
    Prog _ (Low U M R' V V' Y) (Two R (Two M.V fun _ => S.Out) c)
  | .inl z => (own z).via fun | .inl y => call (R := Low U M R' V V' Y) (.inl y) | .inr t => call (R := Low U M R' V V' Y) (.inr (.inl (.inl (.inr t))))
  | .inr (.inl z) => call (R := Low U M R' V V' Y) (.inr (.inl (.inr z)))
  | .inr (.inr e) => out <$> call (R := Low U M R' V V' Y) (.inr (.inr e))
theorem under_up (l) (p : (S.system U).Reads M.V α) :
    (C.sim back U ρ own ρ' M).under l (C.up U own M p) = (M.under l p).via (lower U own M (invFun C.str)) := by
  simp only [System.Sim.under, up]
  refine (via_via ..).trans (.trans (congrArg (p.via ·) (funext fun c => ?_)) (via_via ..).symm)
  rcases c with (z | z) | e
  · exact (via_via ..).trans (.trans (congrArg ((own z).via ·) (funext fun | .inl _ | .inr _ => rfl)) (via_call (lower U own M (invFun C.str)) (.inl z)).symm)
  · rfl
  · by_cases o : System.Opened l e
    · refine ((via_map ..).trans (congrArg _ ((via_call ..).trans (if_pos o)))).trans (.trans ?_ (congrArg (Prog.via _) (if_pos o)).symm); rfl
    · refine ((via_map ..).trans (congrArg _ ((via_call ..).trans (if_neg o)))).trans (.trans ?_ (congrArg (Prog.via _) (if_neg o)).symm); rfl
/-- The table of typed outputs, read as strings. -/
def spell : (c : Q' ⊕ ((Z ⊕ Z') ⊕ M.Z) ⊕ (S.system U).Entry) → Prog _ (Low U M R' V V' S.Out) (Low U M R' V V' C.Out c)
  | .inl y => call (R := Low U M R' V V' S.Out) (.inl y) | .inr (.inl z) => call (R := Low U M R' V V' S.Out) (.inr (.inl z))
  | .inr (.inr e) => C.str <$> call (R := Low U M R' V V' S.Out) (.inr (.inr e))
theorem lower_spell (h : C.str.Injective) (p : M.Below α) :
    (p.via (lower (V := V) U own M (invFun C.str))).via (spell U M) = p.via (lower U own M id) := by
  rw [via_via]
  refine congrArg (p.via ·) (funext fun c => ?_)
  rcases c with z | z | e
  · simp only [lower, via_via]; exact congrArg ((own z).via ·) (funext fun | .inl _ | .inr _ => rfl)
  · rfl
  · simp only [lower, via_map, via_call, spell, Functor.map_map, leftInverse_invFun h _]; rfl
theorem Faithful.ideal (H : C.Faithful back E E' ρ) (O : Owned own E E' ρ') (μ) (A : (C.scheme.system U).Player Prop) :
    E'.Pr (((C.sim back U ρ own ρ' M).game fun e => (μ e).map C.str).run A ()) = E.Pr ((M.game μ).run ((C.player back U ρ Prop).run A) ()) := by
  let ν : (c : ((Z ⊕ Z') ⊕ M.Z) ⊕ (S.system U).Entry) → PMF (Two (Two (Two V V') M.V) (fun _ => S.Out) c) :=
    Proof.twoLaws (C.sim back U ρ own ρ' M).ν μ
  have a : Via (beside E' (.random ((C.sim back U ρ own ρ' M).game fun e => (μ e).map C.str).ν)) (beside E' (.random ν)) (spell U M) :=
    ((Via.rename (V := Two (Two (Two V V') M.V) fun _ => C.Out) (e := fun c => c) (ν' := ν) (fun | .inl _ => id | .inr _ => C.str) (fun _ _ => id) fun | .inl _ => PMF.map_id _ | .inr _ => rfl).onRight' E').congr
      fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl
  let e : (Z' ⊕ M.Z ⊕ (S.system U).Entry) ⊕ Z → ((Z ⊕ Z') ⊕ M.Z) ⊕ (S.system U).Entry := fun
    | .inl (.inl t) => .inl (.inl (.inr t)) | .inl (.inr (.inl z)) => .inl (.inr z) | .inl (.inr (.inr x)) => .inr x | .inr z => .inl (.inl (.inl z))
  have r : Via (.random (Proof.twoLaws (Proof.twoLaws ρ' (M.game μ).ν) ρ)) (.random ν) _ := Via.rename (e := e)
    (fun | .inl (.inl _) | .inl (.inr (.inl _)) | .inl (.inr (.inr _)) | .inr _ => id)
    (by rintro ((_ | _ | _) | _) ((_ | _ | _) | _) h <;> cases h <;> rfl) fun | .inl (.inl _) | .inl (.inr (.inl _)) | .inl (.inr (.inr _)) | .inr _ => PMF.map_id _
  let f : (c : (Q ⊕ M.Z ⊕ (S.system U).Entry) ⊕ Z) → Prog _ (Low U M R' V V' S.Out) (Two (Two R (Two M.V fun _ => S.Out)) V c) := fun
    | .inl c => lower U own M id c | .inr z => call (R := Low U M R' V V' S.Out) (.inr (.inl (.inl (.inl z))))
  have b : Via (beside (beside E (.random (M.game μ).ν)) (.random ρ)) (beside E' (.random ν)) f :=
    ((((((show Via E _ own from O.law).onLeft _).trans Via.assoc).onLeft _).trans Via.assoc).trans
      (((((Via.randomTwo _ _ (fun _ => rfl) fun _ => rfl).onLeft _).trans (Via.randomTwo _ _ (fun _ => rfl) fun _ => rfl)).trans r).onRight' E')).congr fun c => by
      rcases c with (z | z | x) | z
      · simp only [Proof.onLeft, left, via_via, lower, f]
        exact congrArg ((own z).via ·) (funext fun | .inl _ | .inr _ => rfl)
      all_goals rfl
  rw [Layer.run, Layer.run, ← Normal.beside_pr, ← Normal.beside_pr, a.pr]
  simp only [Layer.run]
  have past (p : Prog _ _ Prop) (s) : (aside ρ p).serve (M.game μ).host s = aside ρ (p.serve (Normal.beneath V (M.game μ).host) s) := Normal.aside_serve ..
  simp only [past, Normal.aside_bind]
  rw [Normal.bind_aside, ← Normal.beside_pr, b.pr]
  clear a b r past
  have u {β} (l) (p : (S.system U).Reads M.V β) := (congrArg (Prog.via (spell U M)) (under_up (ρ := ρ) (ρ' := ρ') (back := back) (own := own) U M l p)).trans
    (lower_spell U M H.str _)
  let G := (C.sim back U ρ own ρ' M).game fun e => (μ e).map C.str
  have lf {β} (p : M.Below β) : (left p).via f = p.via (lower U own M id) := (via_via ..).trans (congrArg (p.via ·) (funext fun _ => via_call ..))
  have st : (G.first ()).via (spell U M) = (fun y => (C.put ∘ y.1, y.2)) <$> ((M.game μ).first ()).via (lower U own M id) := by
    refine (via_map ..).trans (.trans (congrArg _ ((congrArg _ (via_map ..)).trans ((via_map ..).trans (congrArg _ (u [] M.start))))) ?_)
    simp only [System.Sim.game, via_map, Functor.map_map]; exact Functor.map_map ..
  refine congrArg _ (.trans ?_ ((via_bind ..).trans (congrArg (· >>= _) (lf ((M.game μ).first ())))).symm)
  refine (via_bind ..).trans (.trans (congrArg (· >>= _) st) ((bind_map_left ..).trans (bind_congr fun y => ?_)))
  refine .trans ?_ (congrArg (Prog.via f) (Normal.serve_nest (A (C.put ∘ y.1)) (C.player back U ρ Prop).host (fun r => pure r.1)
    (Normal.beneath V (M.game μ).host) (fun r => pure r.1) () y.2).symm)
  refine (via_bind ..).trans (.trans ?_ (via_bind ..).symm)
  refine .trans (congrArg (· >>= _) (via_serve ..)) (.trans ?_ (congrArg (· >>= _) (via_serve ..)).symm)
  refine .trans ?_ (congrArg (· >>= _) (serve_abs (fun s => ((), s)) (h := fun x s => (G.host x s).via (spell U M)) ?_ _ y.2))
  · erw [bind_map_left]; rfl
  have ask (c s) : (Law.nest (C.player back U ρ Prop).host (Normal.beneath V (M.game μ).host) (.inr c) ((), s)).via f =
      (fun r => (C.reply U c r.1, (), r.2)) <$> ((M.game μ).host (.inr c) s).via (lower U own M id) :=
    (via_map ..).trans ((congrArg _ ((congrArg (Prog.via f) ((serve_map ..).trans (congrArg _
      (serve_call (Normal.beneath V (M.game μ).host) (.inl (.inr c)) s)))).trans ((via_map ..).trans (congrArg _ (lf _))))).trans (Functor.map_map ..))
  rintro (x | x | x | x) ⟨t, l⟩
  · refine .trans ?_ ((via_map ..).trans (congrArg _ ((congrArg (Prog.via f) ((serve_map ..).trans (congrArg _ (serve_via ..)))).trans
      ((via_map ..).trans (congrArg _ (via_serve ..)))))).symm
    erw [← serve_abs (fun t => ((t, l) : (M.game μ).σ)) (h := fun z t => ((C.sim back U ρ own ρ' M).under l (match z with
      | .inl z => C.up U own M (M.oracle z t)
      | .inr z => (·, t) <$> left (right (call (R := Two (Two V V') M.V) (.inl (.inl z)))))).via (spell U M))]
    · refine (congrArg _ ((via_map ..).trans (congrArg _ ((congrArg _ (via_serve ..)).trans (via_serve ..))))).trans ?_
      refine (Functor.map_map ..).trans (.trans ?_ ((congrArg _ (Functor.map_map ..)).trans (Functor.map_map ..)).symm)
      refine congrArg _ (congrArg (Prog.serve · (back x) t) ?_)
      funext z t; cases z <;> rfl
    rintro (z | z) t
    · refine (congrArg _ (u l (M.oracle z t))).trans (.trans (via_map ..).symm ((lf _).symm.trans (congrArg _ ?_)))
      exact (serve_call (Normal.beneath V (M.game μ).host) (.inl (.inl z)) (t, l)).symm
    · rfl
  · have : (Law.nest (C.player back U ρ Prop).host (Normal.beneath V (M.game μ).host) (.inr (.output x)) ((), t, l)).via f =
        (fun r => (C.reply U (.output x) r.1, (), r.2)) <$> ((M.game μ).host (.inr (.output x)) (t, l)).via (lower U own M id) := by
      exact ask (.output x) (t, l)
    refine .trans ?_ this.symm
    refine (congrArg _ ((via_bind ..).trans (congrArg (· >>= _) (u l (M.defined x t))))).trans ?_
    simp only [System.Sim.game, via_bind, _root_.map_bind]
    exact bind_congr fun | true | false => rfl
  · have : (Law.nest (C.player back U ρ Prop).host (Normal.beneath V (M.game μ).host) (.inr (.act x)) ((), t, l)).via f =
        (fun r => (C.reply U (.act x) r.1, (), r.2)) <$> ((M.game μ).host (.inr (.act x)) (t, l)).via (lower U own M id) := by
      exact ask (.act x) (t, l)
    refine .trans ?_ this.symm
    refine (congrArg _ ((via_bind ..).trans (congrArg (· >>= _) (u l (M.agrees x t))))).trans ?_
    simp only [System.Sim.game, via_bind, _root_.map_bind]
    refine bind_congr fun b => ?_
    have := (congrArg (Prog.via (spell U M)) (via_map ..)).trans ((via_map (f := Prod.map (C.reply U (.act x)) id) ..).trans
      (congrArg _ (u ((x, b.1) :: l) (M.act x b.1 b.2))))
    exact (congrArg _ ((via_bind ..).trans ((congrArg (· >>= _) this).trans (bind_map_left ..)))).trans (_root_.map_bind ..)
  · exact x.elim
theorem plain_via {Q₁ Q₂ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {f : (x : Q₁) → Prog Q₂ R₂ (R₁ x)} (hf : ∀ x, Law.Plain all (f x) 1)
    {p : Prog Q₁ R₁ α} {k} (h : Law.Plain all p k) : Law.Plain all (p.via f) k := by
  induction p generalizing k with
  | ret => trivial
  | draw => exact h.elim
  | ask x g ih =>
    have := hf x
    simp only [Prog.via]
    cases e : f x with
    | ret a => exact Law.Plain.mono (ih a (h.2.2 a)) (Nat.sub_le ..)
    | draw => rw [e] at this; exact this.elim
    | ask y c =>
      rw [e] at this
      refine ⟨rfl, h.2.1, fun r => ?_⟩
      have := this.2.2 r
      cases e : c r with
      | ret a => simpa only [Prog.bind, e] using ih a (h.2.2 a)
      | draw => rw [e] at this; exact this.elim
      | ask => rw [e] at this; exact absurd this.2.1 (by simp)
theorem Faithful.still (H : C.Faithful back E E' ρ) (O : Owned own E E' ρ') {μ μ' k} (hk : 1 ≤ k) (h : M.Still μ k) :
    (C.sim back U ρ own ρ' M).Still μ' k := by
  rintro (y | x | x | x) ⟨t, l⟩ hx
  rotate_left
  · cases hx
  · cases hx
  · exact x.elim
  · skip
    have one := H.one y
    show ∃ f, _ ∧ _ <$> (C.sim back U ρ own ρ' M).under l ((back y).serve _ t) = _
    cases e : back y with
    | ret a => exact ⟨.ret a, trivial, rfl⟩
    | draw => rw [e] at one; exact one.elim
    | ask z c =>
      rw [e] at one
      have one' (r) : ∃ a, c r = .ret a := by
        have := one.2.2 r
        generalize c r = p at this ⊢
        cases p; exacts [⟨_, rfl⟩, this.elim, absurd this.2.1 (by simp)]
      choose g hg using one'
      obtain rfl : c = _ := funext hg
      rcases z with z | z
      · obtain ⟨f, p, e⟩ := h (.inl z) (t, l) rfl
        refine ⟨g <$> f.via (lower U own M (invFun C.str)), (Quantum.plain_map _).2 (plain_via ?_ p), ?_⟩
        · rintro (z | z | z)
          exacts [plain_via (fun | .inl _ | .inr _ => ⟨rfl, one_pos, fun _ => trivial⟩) (O.one z), ⟨rfl, one_pos, fun _ => trivial⟩, ⟨rfl, one_pos, fun _ => trivial⟩]
        have := congrArg (fun p => (fun r => (g r.1, r.2)) <$> Prog.via (lower (V := V) U own M (invFun C.str)) p) e
        refine .trans ?_ (this.trans ((congrArg _ (via_map ..)).trans ((Functor.map_map ..).trans (Functor.map_map g (·, t, l) _).symm)))
        refine .trans ?_ ((congrArg _ (via_map ..)).trans ((Functor.map_map ..).trans (congrArg _
          (under_up (ρ := ρ) (ρ' := ρ') (back := back) (own := own) U M l (M.oracle z t)).symm))).symm
        refine (congrArg _ (via_map (f := fun r : R z × M.τ => (g r.1, r.2)) ..)).trans (Functor.map_map ..)
      · exact ⟨.ask (.inr (.inl (.inl (.inl z)))) fun r => .ret (g r), ⟨rfl, hk, fun _ => trivial⟩, rfl⟩
theorem _root_.Vrf.Symmetric.writtenDelta : WrittenDelta := fun _ _ _ _ _ _ _ _ _ _ _ _ U H _ _ _ _ M _ μ O =>
  ⟨fun A => by rw [System.Sim.delta, System.Sim.delta, H.real U, H.ideal U M O], fun _ => H.still U M O⟩
end Vrf.Symmetric.Writing
