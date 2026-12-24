import Vrf.Symmetric.Secret.Proof.DeltaTell
/-! # With the ideal owner, the teller plays the simulator's game -/
noncomputable section
namespace Vrf.Symmetric.Frame
open Classical Vrf.Core Function
open Vrf.Math hiding val
open Vole hiding fixed_map fixed_bind
open Common hiding right
open Nizk (World own)
open Quantum (Tabled)
open Quantum.Borrow (past)
open scoped ENNReal
variable {G Z W P P' K Y α : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {rel rel' : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (once : Prop) (rc : P → P')
theorem fixed_faked {Q : Type} {A : Q → Type} (t : (c : Q) → A c) (g : (c : G ⊕ Z) → Two RG V c) {up value y}
    (h : ∀ c, fixed t (up c) = .pure (g c)) (h' : fixed t value = .pure y) (x s) :
    fixed t (F.faked Γ rc once up value x s) = fixed g (F.faked Γ rc once call (pure y) x s) := by
  unfold faked
  cases (s.2.2.1 x).filter fun _ => once
  · simp only [Option.elim_none, fixed_map, fixed_seq, h', fixed_via t up g h, via_self, fixed_pure]
  · rfl
theorem faked_keeps (y x) (s : F.Mimic Γ) : Leaves (fun r => r.2.1 = s.1 ∧ (r.2.2.2.1 x).map Prod.fst = some r.1.1 ∧ ∀ x' ≠ x, r.2.2.2.1 x' = s.2.2.1 x')
    (F.faked Γ rc once call (pure y) x s) := by
  refine Nizk.leaves_map_iff.2 ?_
  cases e : (s.2.2.1 x).filter fun _ => once with
  | none => exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ =>
      ⟨rfl, by simp, fun _ h => update_of_ne h ..⟩
  | some r => exact ⟨rfl, by simp [(Option.filter_eq_some_iff.1 e).1], fun _ _ => rfl⟩
theorem left_past {Q Q' M σ : Type} {R : Q → Type} {R' : Q' → Type} {RM : M → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s) :
    (left (R' := RM) p).serve (past h) s = left (p.serve h s) := by
  rw [left, serve_via, left, via_serve]; simp only [serve_call]; rfl
theorem nest_call {C Q Q' Q'' M σ σ₁ σ₂ : Type} {RC : C → Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {RM : M → Type}
    {h : (c : C) → σ → Prog (Q ⊕ M) (Two R RM) (RC c × σ)} (h₁ : (x : Q) → σ₁ → Prog Q' R' (R x × σ₁)) (h₂ : (x : Q') → σ₂ → Prog Q'' R'' (R' x × σ₂))
    {c s x f} (e : h c s = f <$> left (call x)) (m b) : Law.nest (Law.nest h (past h₁)) (past h₂) c ((s, m), b) =
      (fun r => ((f r.1.1).1, ((f r.1.1).2, r.1.2), r.2)) <$> left ((h₁ x m).serve h₂ b) := by
  simp only [Law.nest, e, serve_map, left_past, serve_call, Functor.map_map]
theorem nest_twice {C Q Q' Q'' β σ σ₁ σ₂ : Type} {RC : C → Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (p : Prog C RC α)
    (h : (c : C) → σ → Prog Q R (RC c × σ)) (h₁ : (x : Q) → σ₁ → Prog Q' R' (R x × σ₁)) (h₂ : (x : Q') → σ₂ → Prog Q'' R'' (R' x × σ₂))
    (f : σ → β) (s s₁ s₂) : (((p.serve h s >>= fun r => pure (r.1, f r.2)).serve h₁ s₁ >>= fun r => pure r.1.1).serve h₂ s₂ >>= fun r => pure r.1) =
      p.serve (Law.nest (Law.nest h h₁) h₂) ((s, s₁), s₂) >>= fun r => pure r.1 := by
  simp only [Law.serve_serve, serve_seq, serve_map, serve_pure, bind_map_left, LawfulMonad.bind_assoc, pure_bind]
variable [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] (Γ' : Nizk.System rel' V P' K) (J : Subjects V F.St) (y₀ : F.Val) (μ : PMF Y)
  (ω : PMF F.PK) (η : PMF F.Val)
abbrev Wide (Y : Type) := Two (Two (Two RG V) (Two (fun _ : Empty => Unit) fun _ : F.In => F.Val)) fun _ : (F.PK × F.In) × F.Val ⊕ F.In => Y
/-- The simulator's oracles among those of the teller's game. -/
def moved : (c : ((G ⊕ Z) ⊕ (F.PK × F.In) × F.Val) ⊕ F.In ⊕ Fin 1 × F.In) →
    Prog _ (F.Wide Y) (Two (Two (Two RG V) fun _ => Y) (Two (fun _ => F.Val) fun _ => Y) c)
  | .inl (.inl c) => call (R := F.Wide Y) (.inl (.inl c)) | .inl (.inr z) => call (R := F.Wide Y) (.inr (.inl z))
  | .inr (.inl x) => call (R := F.Wide Y) (.inl (.inr (.inr x))) | .inr (.inr e) => call (R := F.Wide Y) (.inr (.inr e.2))
abbrev M := F.simulator Γ' Γ J rc once Y ω η
abbrev blankHost := ((F.keyed.blank ω).game fun _ => η).host
theorem via_moved (E : Env (G ⊕ Z) (Two RG V)) :
    Via (beside (beside E (.random fun _ => μ)) (.random ((F.M Γ once rc Γ' J ω η).game fun _ => μ).ν))
      (beside (beside E (.random ((F.keyed.blank ω).game fun _ => η).ν)) (.random fun _ => μ)) F.moved := by
  let ν := ((F.keyed.blank ω).game fun _ => η).ν
  have a := Via.rename (ν := Proof.twoLaws (fun _ : (F.PK × F.In) × F.Val => μ) ((F.M Γ once rc Γ' J ω η).game fun _ => μ).ν)
    (ν' := Proof.twoLaws ν fun _ : (F.PK × F.In) × F.Val ⊕ F.In => μ)
    (e := fun | .inl z => .inr (.inl z) | .inr (.inl x) => .inl (.inr x) | .inr (.inr e) => .inr (.inr e.2))
    (fun | .inl _ => id | .inr (.inl _) => id | .inr (.inr _) => id)
    (by rintro (a | a | ⟨i, a⟩) (b | b | ⟨j, b⟩) e <;> cases e <;> first | rfl | rw [Subsingleton.elim i j])
    (by rintro (a | a | a) <;> exact PMF.map_id _)
  refine ((Via.assoc.trans ((((Via.randomTwo _ _ (fun _ => rfl) fun _ => rfl).trans a).trans
    ((Via.randomTwo _ _ (fun _ => rfl) fun _ => rfl).back fun _ => via_call ..)).onRight' E)).trans Via.unassoc).congr ?_
  rintro ((c | z) | x | e) <;> rfl
variable (t : (c : _) → F.Wide Y c)
/-- What the simulator reads after the acts l. -/
def reads (l : List ((F.user Γ' Y).Act × Bool)) : (c : (((G ⊕ Z) ⊕ (F.PK × F.In) × F.Val) ⊕ F.In) ⊕ Fin 1 × F.In) →
    Two (Two (Two (Two RG V) fun _ => Y) fun _ => F.Val) (fun _ => Option Y) c
  | .inl (.inl (.inl c)) => t (.inl (.inl c)) | .inl (.inl (.inr z)) => t (.inr (.inl z)) | .inl (.inr x) => t (.inl (.inr (.inr x)))
  | .inr e => if System.Opened (S := F.user Γ' Y) l e then some (t (.inr (.inr e.2))) else none
theorem fixed_under (l) (p : (F.user Γ' Y).Reads (fun _ : F.In => F.Val) α) :
    fixed t (((F.M Γ once rc Γ' J ω η).under l p).via F.moved) = fixed (F.reads Γ' t l) p := by
  refine (congrArg (fixed t) (via_via ..)).trans (fixed_via t _ _ (fun c => ?_) p)
  rcases c with ((c | z) | x) | e
  exacts [rfl, rfl, rfl, by dsimp only [reads]; split_ifs <;> rfl]
theorem fixed_under' {β} (f : α → β) (l) (p : (F.user Γ' Y).Reads (fun _ : F.In => F.Val) α) :
    fixed t ((f <$> (F.M Γ once rc Γ' J ω η).under l p).via F.moved) = (fixed (F.reads Γ' t l) p).map f :=
  (congrArg (fixed t) (via_map ..)).trans ((fixed_map ..).trans (congrArg _ (F.fixed_under Γ once rc Γ' J ω η t l p)))
abbrev Left := ((F.PK × List F.In × (F.In → Option F.Val)) × F.Mimic Γ) × Unit × List (F.keyed.tested.Act × Bool)
abbrev Right := F.Mimic Γ × List ((F.user Γ' Y).Act × Bool)
def onLeft (c) (s : F.Left Γ) : Prog _ (F.Wide Y) (F.Plays Γ' Y c × F.Left Γ) :=
  Law.nest (Law.nest (F.holder Γ' μ).host (past (F.teller Γ' Γ J rc once y₀).host)) (past (F.blankHost ω η)) c s
def onRight (c) (s : F.Right Γ Γ' (Y := Y)) : Prog _ (F.Wide Y) (F.Plays Γ' Y c × F.Right Γ Γ' (Y := Y)) :=
  (((F.M Γ once rc Γ' J ω η).game fun _ => μ).host c s).via F.moved
def Same' (s : F.Left Γ) (u : F.Right Γ Γ' (Y := Y)) : Prop := s.1.2 = u.1 ∧ s.1.1.1 = u.1.1 ∧
  (∀ x, s.1.1.2.2 x = (u.1.2.2.1 x).map Prod.fst) ∧ ∀ x, u.1.2.2.1 x ≠ none → System.Opened (S := F.user Γ' Y) u.2 (0, x)
theorem blank_left (p : World RG V α) (u) : (left p).serve (F.blankHost ω η) u = (·, u) <$> left p := by
  rw [left, serve_via]; exact serve_still (fun c => call (R := Two (Two RG V) (Two (fun _ : Empty => Unit) fun _ : F.In => F.Val)) (.inl c)) p u
theorem ideal_step' (c s u) (j : F.Same' Γ Γ' s u) {β : Type} (ψ ψ' : _ → PMF β) (H : ∀ r s' u', F.Same' Γ Γ' s' u' → ψ (r, s') = ψ' (r, u')) :
    (fixed t (F.onLeft Γ once rc Γ' J y₀ μ ω η c s)).bind ψ = (fixed t (F.onRight Γ once rc Γ' J μ ω η c u)).bind ψ' := by
  obtain ⟨⟨⟨pk, d, kn⟩, m'⟩, b⟩ := s
  obtain ⟨m, l⟩ := u
  obtain ⟨e₁, e₂, h₁, h₂⟩ := j
  dsimp only at e₁ e₂ h₁ h₂
  subst m' pk
  let g (c : G ⊕ Z) := t (.inl (.inl c))
  revert c
  refine F.calls₂ Γ' ?_ ?_ ?_ ?_ ?_
  · intro c ψ ψ' H
    have a : F.onLeft Γ once rc Γ' J y₀ μ ω η (.inl (.inl c)) (((m.1, d, kn), m), b) = (·, ((m.1, d, kn), m), b) <$> left (left (F.seen Γ J c m)) := by
      refine (nest_call _ _ (x := .inl c) rfl m b).trans ((congrArg (fun p => _ <$> left p) ((serve_map ..).trans (congrArg _ (F.blank_left ω η _ b)))).trans ?_)
      simp only [left, via_map, Functor.map_map]; exact Functor.map_map ..
    rw [a, fixed_map, fixed_left, fixed_left, PMF.bind_map]
    refine .trans ?_ (congrArg (PMF.bind · ψ') ((F.fixed_under' Γ once rc Γ' J ω η t _ l _).trans
      (congrArg _ ((fixed_map ..).trans (congrArg _ (fixed_via _ _ g (fun _ => rfl) _)))))).symm
    refine .trans ?_ ((PMF.bind_map ..).trans (PMF.bind_map ..)).symm
    exact congrArg _ (funext fun r => H _ _ (m, l) ⟨rfl, rfl, h₁, h₂⟩)
  · intro z ψ ψ' H
    have a : fixed t (F.onLeft Γ once rc Γ' J y₀ μ ω η (.inl (.inr z)) (((m.1, d, kn), m), b)) =
        .pure (if z.1.1 = m.1 ∧ kn z.1.2 = some z.2 then t (.inr (.inr z.1.2)) else t (.inr (.inl z)), ((m.1, d, kn), m), b) := by
      simp only [onLeft, Law.nest, holder]
      split_ifs <;> rfl
    rw [a, PMF.pure_bind]
    refine .trans ?_ (congrArg (PMF.bind · ψ') ((F.fixed_under' Γ once rc Γ' J ω η t _ l _).trans (congrArg _ (fixed_map ..)))).symm
    refine .trans ?_ ((PMF.bind_map ..).trans (PMF.bind_map ..)).symm
    simp only [comp_def, h₁]
    split_ifs with h
    · have o := h₂ z.1.2 (by rintro e; simp [e] at h)
      simp only [fixed_seq, fixed_right, fixed_call, reads, if_pos o, PMF.pure_bind, Option.elim_some, fixed_pure]
      exact H _ _ (m, l) ⟨rfl, rfl, h₁, h₂⟩
    · exact (H _ _ (m, l) ⟨rfl, rfl, h₁, h₂⟩).trans (PMF.pure_bind (t (.inr (.inl z))) fun r => ψ' (r, m, l)).symm
  · intro x ψ ψ' H
    exact (PMF.pure_bind ..).trans ((H _ _ (m, l) ⟨rfl, rfl, h₁, h₂⟩).trans (PMF.pure_bind (some (t (.inr (.inr x))), m, l) ψ').symm)
  · intro x ψ ψ' H
    have a : fixed t (F.onLeft Γ once rc Γ' J y₀ μ ω η (.inr (.act (.prove 0 x ()))) (((m.1, d, kn), m), b)) =
        (fixed g (F.faked Γ rc once call (pure (t (.inl (.inr (.inr x))))) x m)).map fun r =>
          ((r.1.2.map (r.1.1, ·), ()), ((m.1, d, update kn x (some r.1.1)), r.2), b) := by
      refine (congrArg (fixed t) ((nest_call _ _ (x := .inr (.act (.inl x))) rfl m b).trans (congrArg (fun p => _ <$> left p)
        (F.faked_serve Γ once rc (up' := fun c => left (call c)) (value' := right (right (call x))) (fun c => F.blank_left ω η _ _) rfl x m)))).trans ?_
      exact (fixed_map ..).trans ((congrArg _ ((fixed_left ..).trans ((fixed_map ..).trans
        (congrArg _ (F.fixed_faked Γ once rc _ g (fun _ => rfl) rfl x m))))).trans (PMF.map_comp ..))
    have a' : fixed t (F.onRight Γ once rc Γ' J μ ω η (.inr (.act (.prove 0 x ()))) (m, l)) =
        (fixed g (F.faked Γ rc once call (pure (t (.inl (.inr (.inr x))))) x m)).map fun r =>
          ((r.1.2.map (r.1.1, ·), ()), r.2, (.prove 0 x (), true) :: l) := by
      refine (F.fixed_under' Γ once rc Γ' J ω η t (fun r => (r.1, r.2, (UserAct.prove 0 x (), true) :: l)) ((.prove 0 x (), true) :: l)
        ((F.M Γ once rc Γ' J ω η).act (.prove 0 x ()) true m)).trans ((congrArg _ ((fixed_map ..).trans
          (congrArg _ (F.fixed_faked Γ once rc _ g (fun _ => rfl) rfl x m)))).trans (PMF.map_comp ..))
    rw [a, a', PMF.bind_map, PMF.bind_map]
    refine bind_congr_support _ fun r hr => ?_
    obtain ⟨k₁, k₂, k₃⟩ := fixed_leaves g (F.faked_keeps Γ once rc _ x m) r hr
    refine H _ _ _ ⟨rfl, k₁.symm, fun x' => ?_, fun x' n => ?_⟩
    · by_cases q : x' = x
      · subst q; exact (update_self x' _ kn).trans k₂.symm
      · exact (update_of_ne q ..).trans ((h₁ x').trans (congrArg _ (k₃ x' q).symm))
    by_cases q : x' = x
    · subst q; exact ⟨_, List.suffix_rfl, .inr ⟨x', (), List.mem_cons_self, .inl rfl⟩⟩
    · exact (h₂ x' (k₃ x' q ▸ n)).imp fun _ h => ⟨h.1.trans (List.suffix_cons ..), h.2⟩
  · intro ψ ψ' H
    exact (PMF.pure_bind ..).trans ((H _ _ (m, (.corrupt 0, false) :: l) ⟨rfl, rfl, h₁, fun x n =>
      (h₂ x n).imp fun _ h => ⟨h.1.trans (List.suffix_cons ..), h.2⟩⟩).trans (PMF.pure_bind (none, m, (.corrupt 0, false) :: l) ψ').symm)
theorem ideal_same {E : Env (G ⊕ Z) (Two RG V)} (hE : Tabled E fun _ => true) (A : (F.user Γ' Y).Player Prop) :
    E.Pr (((F.keyed.blank ω).game fun _ => η).run (F.told' Γ' Γ J rc once y₀ μ A) ()) =
      (beside E (.random fun _ => μ)).Pr (((F.M Γ once rc Γ' J ω η).game fun _ => μ).run A ()) := by
  let X (pk : F.PK) := (F.holder Γ' μ).first pk >>= fun y => (A y.1).serve (F.holder Γ' μ).host y.2 >>= fun r => (F.holder Γ' μ).last r.1 r.2
  have e := funext fun pk => Qrom.Normal.run_aside (F.teller Γ' Γ J rc once y₀) (F.holder Γ' μ).ν X pk
  let L := (F.keyed.blank ω).game fun _ => η
  refine (Qrom.Normal.beside_pr L.ν E _).symm.trans (.trans ?_ (((F.via_moved Γ once rc Γ' J μ ω η E).pr _).symm.trans (Qrom.Normal.beside_pr _ _ _)))
  refine (congrArg (fun B => Env.Pr _ ((codeOf L).run B ())) e).trans
    ((congrArg (Env.Pr _) (Qrom.Normal.run_aside (codeOf L) _ _ ())).trans ((Qrom.Normal.beside_pr _ _ _).symm.trans ?_))
  refine congrArg (fun p : PMF Prop => (p True).toReal) (Qrom.Normal.mix_eq (Qrom.Normal.tabled_beside (Qrom.Normal.tabled_beside hE _) _) fun t => ?_)
  have f : fixed t ((((F.M Γ once rc Γ' J ω η).game fun _ => μ).first ()).via F.moved) = ω.bind fun pk =>
      (fixed (fun c => t (.inl (.inl c))) (F.read pk)).map fun d => (fun _ => pk, (pk, d, fun _ => none, Γ.start), []) := by
    refine (F.fixed_under' Γ once rc Γ' J ω η t _ [] _).trans ((PMF.map_bind ..).trans (congrArg ω.bind (funext fun pk => ?_)))
    exact (congrArg _ ((fixed_map _ (fun d => (fun _ : Fin 1 => pk, pk, d, fun _ => none, Γ.start)) _).trans
      (congrArg _ (fixed_via _ _ (fun c => t (.inl (.inl c))) (fun _ => rfl) _)))).trans (PMF.map_comp ..)
  refine .trans ?_ ((congrArg (fixed t) (via_bind ..)).trans ((fixed_seq ..).trans ((congrArg (PMF.bind · _) f).trans (PMF.bind_bind ..)))).symm
  refine congrArg ω.bind (funext fun pk => .trans ?_ (PMF.bind_map ..).symm)
  let H₁ := past (V := (F.holder Γ' μ).V) (F.teller Γ' Γ J rc once y₀).host
  let H₂ := past (V := (F.holder Γ' μ).V) (F.blankHost ω η)
  change fixed t ((left ((F.teller Γ' Γ J rc once y₀).first pk) >>= fun y => (X y.1).serve H₁ y.2 >>= fun r => pure r.1.1).serve H₂ ((), []) >>=
    fun r => pure r.1) = _
  have a : (left ((F.teller Γ' Γ J rc once y₀).first pk)).serve H₂ ((), []) =
      (fun d => ((pk, pk, d, fun _ => none, Γ.start), (), [])) <$> left (left (F.read pk)) := by
    refine (left_past ..).trans ((congrArg left ((serve_seq ..).trans ((congrArg (· >>= _) (F.blank_left ω η _ _)).trans (bind_map_left ..)))).trans ?_)
    exact via_map _ _ _
  refine (congrArg (fixed t) ((congrArg (· >>= _) ((serve_seq ..).trans ((congrArg (· >>= _) a).trans (bind_map_left ..)))).trans
    (LawfulMonad.bind_assoc ..))).trans ((fixed_seq ..).trans ((congrArg (PMF.bind · _) ((fixed_left ..).trans (fixed_left ..))).trans
      (congrArg _ (funext fun d => ?_))))
  have b : ((X pk).serve H₁ (pk, d, fun _ => none, Γ.start) >>= fun r => pure r.1.1).serve H₂ ((), []) >>= (fun r => pure r.1) =
      (A fun _ => pk).serve (F.onLeft Γ once rc Γ' J y₀ μ ω η) (((pk, [], fun _ => none), pk, d, fun _ => none, Γ.start), (), []) >>= fun r => pure r.1 :=
    nest_twice (A fun _ => pk) (F.holder Γ' μ).host H₁ H₂ (·.2.1) (pk, [], fun _ => none) _ _
  refine (congrArg (fixed t) b).trans ((fixed_seq ..).trans (.trans ?_ ((congrArg (fixed t) ((via_bind ..).trans
    (congrArg (· >>= _) (via_serve ..)))).trans (fixed_seq ..)).symm))
  exact Qrom.Normal.run_eq (h' := F.onRight Γ once rc Γ' J μ ω η) (F.Same' Γ Γ') (fun c s u j => F.ideal_step' Γ once rc Γ' J y₀ μ ω η t c s u j)
    (fun _ _ _ _ => rfl) _ ⟨rfl, rfl, fun _ => rfl, fun _ h => absurd rfl h⟩
end Vrf.Symmetric.Frame
