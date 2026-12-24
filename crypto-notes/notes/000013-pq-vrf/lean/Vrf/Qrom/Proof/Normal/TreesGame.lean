import Vrf.Qrom.Proof.Normal.TreesIdeal
/-! # The two ideal games are equal -/
noncomputable section
namespace Vrf.Qrom.Normal.Trees
open Classical Vrf.Core Function Fintype
open Quantum (Tabled Code)
open Common hiding right map_bind
open Vole (Shape Rel Bits Ops Faker Proof Whole Pt Probe Brief val)
open scoped ENNReal
variable {Q Z G G' α β σ : Type} {R : Q → Type} {V : Z → Type} {RG : G → Type} {RG' : G' → Type} {S : System Q R} {Sh : Shape}
  {Rl : Rel Sh.K Sh.Wit Sh.Pad} {X : Subject S Rl} {Γ : Prover Rl V} {M : S.Sim} {η : S.Entry → PMF S.Out} {k : ℕ}

/-- A host that keeps its state is a table. -/
theorem fixed_kept {g : (x : G') → RG' x} {h : (x : G) → σ → Prog G' RG' (RG x × σ)} {s : σ} {t : (x : G) → RG x}
    (e : ∀ x, fixed g (h x s) = .pure (t x, s)) (p : Prog G RG α) : fixed g (p.serve h s) = (fixed t p).map (·, s) := by
  induction p with
  | ret a => exact Eq.symm (by exact PMF.pure_map ..)
  | draw d k ih => exact (congrArg d.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => rw [Prog.ask_eq, serve_seq, serve_call, Math.fixed_seq, e, PMF.pure_bind]; exact ih _
section Step
variable {T : (c : _) → Under X Γ M c} {T' : (c : _) → Two (Two R (Two M.V fun _ : S.Entry => S.Out)) (Own X Γ) c}
  (h₀ : ∀ c, fixed T (inner X Γ M c) = .pure (T' (.inl c))) (h₁ : ∀ z, T (.inl (.inr z)) = T' (.inr (.inl z)))
  (h₂ : ∀ c, T (.inr (.inl (.inr c))) = T' (.inr (.inr c)))
include h₀
theorem fixed_up (l) (p : S.Reads M.V α) : fixed T ((simulator X Γ M).under l (up X Γ M p)) = fixed T' (left (M.under l p)) :=
  (congrArg _ (up_eq ..)).trans ((Math.fixed_via _ _ _ h₀ _).trans (Math.fixed_left ..).symm)
theorem fixed_up_map (f : α → β) (l) (p : S.Reads M.V α) :
    fixed T ((simulator X Γ M).under l (f <$> up X Γ M p)) = (fixed T' (left (M.under l p))).map f :=
  (congrArg _ (under_map ..)).trans ((Math.fixed_map ..).trans (congrArg _ (fixed_up h₀ ..)))
include h₁ h₂
theorem run_both (still : M.Still η k) (i : S.Pub) (s : Normal.Own M) (c) : ∃ d : PMF _,
    fixed T ((simulator X Γ M).under s.2 ((answers X Γ i c).via fun
      | .inl (.inl x) => Prod.fst <$> up X Γ M (M.oracle x s.1) | .inl (.inr p) => up X Γ M (M.peek p s.1)
      | .inr (.inl z) => left (left (right (call z))) | .inr (.inr c) => left (right (right (call (R := fun _ => Γ.Cell) c))))) = d ∧
    fixed T' (((answers X Γ i c).via fun
      | .inl (.inl x) => left (left (call x)) | .inl (.inr p) => left (right (call (R := S.Reply) (.peek p)))
      | .inr z => right (call z)).serve (beneath (Own X Γ) (step M η)) s) = d.map (·, s) := by
  let g := fun c => T' (.inl c)
  let u : (c : _) → Two (Two R S.Seen) (Own X Γ) c := Math.join
    (Math.join (fun x => (val g (step M η (.inl x) s)).1) fun p => (val g (step M η (.inr (.peek p)) s)).1) fun z => T' (.inr z)
  have low {β c} {f : β → Two R S.Reply c × Normal.Own M} {p : M.Below β} (m : S.mark c) (e : step M η c s = f <$> p) :
      (fixed T' (left p)).map (fun b => (f b).1) = .pure (val g (step M η c s)).1 := by
    have := congrArg (PMF.map Prod.fst) (fixed_step still g c s m)
    rw [PMF.pure_map] at this
    rw [← this, e, Math.fixed_map, PMF.map_comp, Math.fixed_left]; rfl
  refine ⟨fixed u (answers X Γ i c), (congrArg _ (via_via ..)).trans (Math.fixed_via _ _ _ ?_ _),
    (congrArg _ (serve_via ..)).trans (fixed_kept ?_ _)⟩
  · rintro ((x | p) | z | c)
    · exact (fixed_up_map h₀ ..).trans (low (c := .inl x) rfl rfl)
    · exact (fixed_up h₀ ..).trans ((PMF.map_id _).symm.trans (low (c := .inr (.peek p)) rfl rfl))
    · exact congrArg _ (h₁ z)
    · exact congrArg _ (h₂ c)
  · rintro ((x | p) | z)
    · exact (congrArg _ (serve_call _ (Sum.inl (Sum.inl x)) s)).trans ((Math.fixed_left ..).trans (fixed_step still g (.inl x) s rfl))
    · exact (congrArg _ (serve_call _ (Sum.inl (Sum.inr (Asks.peek p))) s)).trans
        ((Math.fixed_left ..).trans (fixed_step still g (.inr (.peek p)) s rfl))
    · rfl
theorem step_both (still : M.Still η k) (i : S.Pub) (s : Normal.Own M) (c) :
    fixed T (step (simulator X Γ M) η c ((i, s.1), s.2)) =
    (fixed T' (((nearby X Γ).host c i).serve (beneath (Own X Γ) (step M η)) s)).map fun r => (r.1.1, (i, r.2.1), r.2.2) := by
  have lm {α β} (f : α → β) (p : M.Below α) : (left (f <$> p) : Prog _ (Two _ (Own X Γ)) β) = f <$> left p := via_map ..
  have ask (c) : fixed T' (((·, i) <$> call (R := Two (Two R S.Reply) (Own X Γ)) (.inl c)).serve (beneath (Own X Γ) (step M η)) s) =
      (fixed T' (left (step M η c s))).map fun r => ((r.1, i), r.2) := by rw [serve_map, serve_call, Math.fixed_map]; rfl
  rcases c with (x | z) | e | a | p | c
  · refine .trans ?_ ((congrArg _ (ask (.inl x))).trans (PMF.map_comp ..)).symm
    refine (Math.fixed_map ..).trans ((congrArg _ (fixed_up_map h₀ ..)).trans (.trans ?_
      (congrArg _ ((congrArg _ (lm ..)).trans (Math.fixed_map ..))).symm))
    exact (PMF.map_comp ..).trans (Eq.symm (by exact PMF.map_comp ..))
  · obtain ⟨d, a, b⟩ := run_both h₀ h₁ h₂ still i s (.inl z)
    have a' := (congrArg (fixed T) (under_map (simulator X Γ M) s.2 (·, (i, s.1)) _)).trans ((Math.fixed_map ..).trans (congrArg _ a))
    have b' := (congrArg (fixed T') (serve_map _ _ (·, i) _)).trans ((Math.fixed_map ..).trans (congrArg _ b))
    refine (Math.fixed_map ..).trans ((congrArg _ a').trans (.trans ?_ (congrArg _ b').symm))
    exact (PMF.map_comp ..).trans (Eq.symm ((PMF.map_comp ..).trans (by exact PMF.map_comp ..)))
  · refine .trans ?_ ((congrArg _ (ask (.inr (.output e)))).trans (PMF.map_comp ..)).symm
    refine (Math.fixed_seq ..).trans (.trans ?_ (congrArg _ ((congrArg _ (via_bind ..)).trans (Math.fixed_seq ..))).symm)
    rw [PMF.map_bind]
    refine congrArg₂ _ (fixed_up h₀ ..) (funext fun v => ?_)
    cases v
    · exact Eq.symm (by exact PMF.pure_map ..)
    · have : T (.inr (.inr e)) = T' (.inl (.inr (.inr e))) := pure_inj (h₀ (.inr (.inr e)))
      exact (congrArg (fun y => PMF.pure (some y, (i, s.1), s.2)) this).trans (Eq.symm (by exact PMF.pure_map ..))
  · refine .trans ?_ ((congrArg _ (ask (.inr (.act a)))).trans (PMF.map_comp ..)).symm
    refine (Math.fixed_seq ..).trans (.trans ?_ (congrArg _ ((congrArg _ (via_bind ..)).trans (Math.fixed_seq ..))).symm)
    refine (congrArg (PMF.bind · _) (fixed_up_map h₀ ..)).trans ((PMF.bind_map ..).trans
      (.trans (congrArg _ (funext fun v => ?_)) (PMF.map_bind ..).symm))
    refine (Math.fixed_seq ..).trans (.trans ?_ (congrArg _ ((congrArg _ (via_bind ..)).trans (Math.fixed_seq ..))).symm)
    exact (congrArg (PMF.bind · _) (fixed_up_map h₀ ..)).trans ((PMF.bind_map ..).trans
      (.trans (congrArg _ (funext fun v => Eq.symm (by exact PMF.pure_map ..))) (PMF.map_bind ..).symm))
  · refine .trans ?_ ((congrArg _ (ask (.inr (.peek p)))).trans (PMF.map_comp ..)).symm
    refine (Math.fixed_map ..).trans ((congrArg _ (fixed_up h₀ ..)).trans (.trans ?_
      (congrArg _ ((congrArg _ (lm ..)).trans (Math.fixed_map ..))).symm))
    exact Eq.symm (by exact PMF.map_comp ..)
  · obtain ⟨d, a, b⟩ := run_both h₀ h₁ h₂ still i s (.inr c)
    have b' := (congrArg (fixed T') (serve_map _ _ (·, i) _)).trans ((Math.fixed_map ..).trans (congrArg _ b))
    refine (Math.fixed_map ..).trans ((congrArg _ a).trans (.trans ?_ (congrArg _ b').symm))
    exact Eq.symm ((PMF.map_comp ..).trans (by exact PMF.map_comp ..))
end Step
theorem ideal_law (still : M.Still η k) {E : Env Q R} (hE : Tabled E all) (A) :
    (beside E (.random Γ.ν)).Pr (((simulator X Γ M).game η).run A ()) = E.Pr ((M.game η).run ((nearby X Γ).run A) ()) := by
  rw [beside_pr, game_run, game_run]
  refine congrArg (fun q : PMF Prop => (q True).toReal) (mix_eq hE fun g => ?_)
  have : (M.under [] M.start >>= fun y => ((nearby X Γ).run A y.1).serve (step M η) (y.2, []) >>= fun r => pure r.1) =
      aside (nearby X Γ).ν (left (M.under [] M.start) >>= _) :=
    (congrArg _ (funext fun y : S.Pub × M.τ => layer_serve (nearby X Γ) A y.1 y.1 rfl (fun _ _ => rfl) _ _)).trans (bind_aside ..)
  erw [this]
  refine nested_tables (Z₁ := (M.Z ⊕ X.C) ⊕ S.Entry) (V₁ := Two (Two M.V fun _ => Γ.Cell) fun _ => S.Out) (Z' := M.Z ⊕ S.Entry)
    (V' := Two M.V fun _ => S.Out) (V₁' := Own X Γ) (e := fun
      | .inl z => .inr (.inl z) | .inr (.inl (.inl z)) => .inl (.inl z) | .inr (.inl (.inr c)) => .inr (.inr c) | .inr (.inr e) => .inl (.inr e))
    (fun | .inl _ => id | .inr (.inl (.inl _)) => id | .inr (.inl (.inr _)) => id | .inr (.inr _) => id) ?_ ?_ fun t => ?_
  · rintro (a | (a | a) | a) (b | (b | b) | b) e <;> simp_all
  · rintro (a | (a | a) | a) <;> exact PMF.map_id _
  refine (Math.fixed_seq ..).trans (.trans ?_ (Math.fixed_seq ..).symm)
  refine (congrArg (PMF.bind · _) (fixed_up_map (by rintro (a | a | a) <;> rfl) ..)).trans ((PMF.bind_map ..).trans
    (congrArg _ (funext fun y => (Math.fixed_seq ..).trans (.trans ?_ (Math.fixed_seq ..).symm))))
  refine run_eq (fun s s' => s'.1 = y.1 ∧ s = ((y.1, s'.2.1), s'.2.2)) ?_ (fun _ _ _ _ => rfl) _ ⟨rfl, rfl⟩
  rintro c _ ⟨_, s⟩ ⟨rfl, rfl⟩ F F' H
  refine (congrArg (PMF.bind · F) (step_both (T' := Math.join (Math.join g fun z => t (.inl z)) fun z => t (.inr z))
    (by rintro (a | a | a) <;> rfl) (fun _ => rfl) (fun _ => rfl) still ..)).trans
    ((PMF.bind_map ..).trans (.trans ?_ ((congrArg (PMF.bind · F') (Math.fixed_map ..)).trans (PMF.bind_map ..)).symm))
  refine bind_congr_support _ fun v hv => H _ _ _ ⟨?_, rfl⟩
  have : (nearby X Γ).host c y.1 = (·, y.1) <$> _ := rfl
  erw [this, serve_map, Math.fixed_map] at hv
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
  rfl
end Vrf.Qrom.Normal.Trees
