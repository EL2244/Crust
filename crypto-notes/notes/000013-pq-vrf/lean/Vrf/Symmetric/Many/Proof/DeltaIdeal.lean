import Vrf.Symmetric.Many.Proof.DeltaTell
import Vrf.Symmetric.Secret.Proof.DeltaIdeal
/-! # With the ideal owners, the teller plays the simulator's game -/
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
variable {G Z W P P' K Y α : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {N : ℕ} {rel rel' : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (once : Prop) (rc : P → P')
theorem fixed_faked {Q : Type} {A : Q → Type} (t : (c : Q) → A c) (g : (c : G ⊕ Z) → Two RG V c) {up value y}
    (h : ∀ c, fixed t (up c) = .pure (g c)) (h' : fixed t value = .pure y) (x s) :
    fixed t (faked F N Γ rc once up value x s) = fixed g (faked F N Γ rc once call (pure y) x s) := by
  unfold faked
  cases (s.2.2.1 x).filter fun _ => once
  · simp only [Option.elim_none, fixed_map, fixed_seq, h', fixed_via t up g h, via_self, fixed_pure]
  · rfl
theorem faked_keeps (y x) (s : Mimic F N Γ) : Leaves (fun r => r.2.1 = s.1 ∧ (r.2.2.2.1 x).map Prod.fst = some r.1.1 ∧ ∀ x' ≠ x, r.2.2.2.1 x' = s.2.2.1 x')
    (faked F N Γ rc once call (pure y) x s) := by
  refine Nizk.leaves_map_iff.2 ?_
  cases e : (s.2.2.1 x).filter fun _ => once with
  | none => exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ =>
      ⟨rfl, by simp, fun _ h => update_of_ne h ..⟩
  | some r => exact ⟨rfl, by simp [(Option.filter_eq_some_iff.1 e).1], fun _ _ => rfl⟩
variable [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] (Γ' : Nizk.System rel' V P' K) (J : Subjects V F.St) (y₀ : F.Val) (μ : PMF Y)
  (ω : PMF F.PK) (η : PMF F.Val)
abbrev Wide (N : ℕ) (Y : Type) := Two (Two (Two RG V) (Two (fun _ : Empty => Unit) fun _ : Seat F N => F.Val)) fun _ : (F.PK × F.In) × F.Val ⊕ Seat F N => Y
/-- The simulator's oracles among those of the teller's game. -/
def moved : (c : ((G ⊕ Z) ⊕ (F.PK × F.In) × F.Val) ⊕ Seat F N ⊕ Seat F N) →
    Prog _ (Wide F N Y) (Two (Two (Two RG V) fun _ => Y) (Two (fun _ => F.Val) fun _ => Y) c)
  | .inl (.inl c) => call (R := Wide F N Y) (.inl (.inl c)) | .inl (.inr z) => call (R := Wide F N Y) (.inr (.inl z))
  | .inr (.inl x) => call (R := Wide F N Y) (.inl (.inr (.inr x))) | .inr (.inr e) => call (R := Wide F N Y) (.inr (.inr e))
abbrev M (N : ℕ) := simulator F N Γ' Γ J rc once Y ω η
abbrev blankHost (N : ℕ) := ((F.keyed.blankAny N ω).game fun _ => η).host
theorem via_moved (E : Env (G ⊕ Z) (Two RG V)) :
    Via (beside (beside E (.random fun _ => μ)) (.random ((M F Γ once rc Γ' J ω η N).game fun _ => μ).ν))
      (beside (beside E (.random ((F.keyed.blankAny N ω).game fun _ => η).ν)) (.random fun _ => μ)) (moved F (N := N)) := by
  let ν := ((F.keyed.blankAny N ω).game fun _ => η).ν
  have a := Via.rename (ν := Proof.twoLaws (fun _ : (F.PK × F.In) × F.Val => μ) ((M F Γ once rc Γ' J ω η N).game fun _ => μ).ν)
    (ν' := Proof.twoLaws ν fun _ : (F.PK × F.In) × F.Val ⊕ Seat F N => μ)
    (e := fun | .inl z => .inr (.inl z) | .inr (.inl x) => .inl (.inr x) | .inr (.inr e) => .inr (.inr e))
    (fun | .inl _ => id | .inr (.inl _) => id | .inr (.inr _) => id)
    (by rintro (a | a | a) (b | b | b) e <;> cases e <;> rfl)
    (by rintro (a | a | a) <;> exact PMF.map_id _)
  refine ((Via.assoc.trans ((((Via.randomTwo _ _ (fun _ => rfl) fun _ => rfl).trans a).trans
    ((Via.randomTwo _ _ (fun _ => rfl) fun _ => rfl).back fun _ => via_call ..)).onRight' E)).trans Via.unassoc).congr ?_
  rintro ((c | z) | x | e) <;> rfl
variable (t : (c : _) → Wide F N Y c)
/-- What the simulator reads after the acts l. -/
def looks (l : List ((users F N Γ' Y).Act × Bool)) : (c : (((G ⊕ Z) ⊕ (F.PK × F.In) × F.Val) ⊕ Seat F N) ⊕ Seat F N) →
    Two (Two (Two (Two RG V) fun _ => Y) fun _ => F.Val) (fun _ => Option Y) c
  | .inl (.inl (.inl c)) => t (.inl (.inl c)) | .inl (.inl (.inr z)) => t (.inr (.inl z)) | .inl (.inr x) => t (.inl (.inr (.inr x)))
  | .inr e => if System.Opened (S := users F N Γ' Y) l e then some (t (.inr (.inr e))) else none
theorem fixed_under (l) (p : (users F N Γ' Y).Reads (fun _ : Seat F N => F.Val) α) :
    fixed t (((M F Γ once rc Γ' J ω η N).under l p).via (moved F (N := N))) = fixed (looks F Γ' t l) p := by
  refine (congrArg (fixed t) (via_via ..)).trans (fixed_via t _ _ (fun c => ?_) p)
  rcases c with ((c | z) | x) | e
  exacts [rfl, rfl, rfl, by dsimp only [looks]; split_ifs <;> rfl]
theorem fixed_under' {β} (f : α → β) (l) (p : (users F N Γ' Y).Reads (fun _ : Seat F N => F.Val) α) :
    fixed t ((f <$> (M F Γ once rc Γ' J ω η N).under l p).via (moved F (N := N))) = (fixed (looks F Γ' t l) p).map f :=
  (congrArg (fixed t) (via_map ..)).trans ((fixed_map ..).trans (congrArg _ (fixed_under F Γ once rc Γ' J ω η t l p)))
abbrev Left (N : ℕ) := (((Fin N → F.PK) × List (Seat F N) × (Seat F N → Option F.Val)) × Mimic F N Γ) × Unit × List ((F.keyed.testedAny N).Act × Bool)
abbrev Right (N : ℕ) := Mimic F N Γ × List ((users F N Γ' Y).Act × Bool)
def onLeft (c) (s : Left F Γ N) : Prog _ (Wide F N Y) (Plays F N Γ' Y c × Left F Γ N) :=
  Law.nest (Law.nest (keeper F N Γ' μ).host (past (teller F N Γ' Γ J rc once y₀).host)) (past (blankHost F ω η N)) c s
def onRight (c) (s : Right F Γ Γ' N (Y := Y)) : Prog _ (Wide F N Y) (Plays F N Γ' Y c × Right F Γ Γ' N (Y := Y)) :=
  (((M F Γ once rc Γ' J ω η N).game fun _ => μ).host c s).via (moved F (N := N))
def Same' (s : Left F Γ N) (u : Right F Γ Γ' N (Y := Y)) : Prop := s.1.2 = u.1 ∧ s.1.1.1 = u.1.1 ∧
  (∀ x, s.1.1.2.2 x = (u.1.2.2.1 x).map Prod.fst) ∧ ∀ x, u.1.2.2.1 x ≠ none → System.Opened (S := users F N Γ' Y) u.2 x
theorem blank_left (p : World RG V α) (u) : (left p).serve (blankHost F ω η N) u = (·, u) <$> left p := by
  rw [left, serve_via]; exact serve_still (fun c => call (R := Two (Two RG V) (Two (fun _ : Empty => Unit) fun _ : Seat F N => F.Val)) (.inl c)) p u
theorem ideal_step' (c s u) (j : Same' F Γ Γ' s u) {β : Type} (ψ ψ' : _ → PMF β) (H : ∀ r s' u', Same' F Γ Γ' s' u' → ψ (r, s') = ψ' (r, u')) :
    (fixed t (onLeft F Γ once rc Γ' J y₀ μ ω η c s)).bind ψ = (fixed t (onRight F Γ once rc Γ' J μ ω η c u)).bind ψ' := by
  obtain ⟨⟨⟨pk, d, kn⟩, m'⟩, b⟩ := s
  obtain ⟨m, l⟩ := u
  obtain ⟨e₁, e₂, h₁, h₂⟩ := j
  dsimp only at e₁ e₂ h₁ h₂
  subst m' pk
  let g (c : G ⊕ Z) := t (.inl (.inl c))
  revert c
  refine calls₂ F Γ' ?_ ?_ ?_ ?_ ?_
  · intro c ψ ψ' H
    have a : onLeft F Γ once rc Γ' J y₀ μ ω η (.inl (.inl c)) (((m.1, d, kn), m), b) = (·, ((m.1, d, kn), m), b) <$> left (left (seen F N Γ J c m)) := by
      refine (Frame.nest_call _ _ (x := .inl c) rfl m b).trans ((congrArg (fun p => _ <$> left p) ((serve_map ..).trans (congrArg _ (blank_left F ω η _ b)))).trans ?_)
      simp only [left, via_map, Functor.map_map]; exact Functor.map_map ..
    rw [a, fixed_map, fixed_left, fixed_left, PMF.bind_map]
    refine .trans ?_ (congrArg (PMF.bind · ψ') ((fixed_under' F Γ once rc Γ' J ω η t _ l _).trans
      (congrArg _ ((fixed_map ..).trans (congrArg _ (fixed_via _ _ g (fun _ => rfl) _)))))).symm
    refine .trans ?_ ((PMF.bind_map ..).trans (PMF.bind_map ..)).symm
    exact congrArg _ (funext fun r => H _ _ (m, l) ⟨rfl, rfl, h₁, h₂⟩)
  · intro z ψ ψ' H
    have a : fixed t (onLeft F Γ once rc Γ' J y₀ μ ω η (.inl (.inr z)) (((m.1, d, kn), m), b)) =
        .pure ((known F m.1 kn z).elim (t (.inr (.inl z))) fun e => t (.inr (.inr e)), ((m.1, d, kn), m), b) := by
      simp only [onLeft, Law.nest, keeper, tip]
      cases known F m.1 kn z
      · cases holder m.1 z.1.1 <;> rfl
      · rfl
    rw [a, PMF.pure_bind]
    refine .trans ?_ (congrArg (PMF.bind · ψ') ((fixed_under' F Γ once rc Γ' J ω η t _ l _).trans (congrArg _ (fixed_map ..)))).symm
    refine .trans ?_ ((PMF.bind_map ..).trans (PMF.bind_map ..)).symm
    obtain rfl : kn = _ := funext h₁
    simp only [comp_def]
    cases h : known F m.1 (fun e => (m.2.2.1 e).map Prod.fst) z with
    | none => exact (H _ _ (m, l) ⟨rfl, rfl, h₁, h₂⟩).trans (PMF.pure_bind (t (.inr (.inl z))) fun r => ψ' (r, m, l)).symm
    | some e =>
      have o := h₂ e (by rintro q; simpa [q] using (known_some F h).2.2)
      simp only [fixed_seq, fixed_right, fixed_call, looks, if_pos o, PMF.pure_bind, Option.elim_some, fixed_pure]
      exact H _ _ (m, l) ⟨rfl, rfl, h₁, h₂⟩
  · intro x ψ ψ' H
    exact (PMF.pure_bind ..).trans ((H _ _ (m, l) ⟨rfl, rfl, h₁, h₂⟩).trans (PMF.pure_bind (some (t (.inr (.inr x))), m, l) ψ').symm)
  · intro x ψ ψ' H
    have a : fixed t (onLeft F Γ once rc Γ' J y₀ μ ω η (.inr (.act (.prove x.1 x.2 ()))) (((m.1, d, kn), m), b)) =
        (fixed g (faked F N Γ rc once call (pure (t (.inl (.inr (.inr x))))) x m)).map fun r =>
          ((r.1.2.map (r.1.1, ·), ()), ((m.1, d, update kn x (some r.1.1)), r.2), b) := by
      refine (congrArg (fixed t) ((Frame.nest_call _ _ (x := .inr (.act (.inl x))) rfl m b).trans (congrArg (fun p => _ <$> left p)
        (faked_serve F Γ once rc (up' := fun c => left (call c)) (value' := right (right (call x))) (fun c => blank_left F ω η _ _) rfl x m)))).trans ?_
      exact (fixed_map ..).trans ((congrArg _ ((fixed_left ..).trans ((fixed_map ..).trans
        (congrArg _ (fixed_faked F Γ once rc _ g (fun _ => rfl) rfl x m))))).trans (PMF.map_comp ..))
    have a' : fixed t (onRight F Γ once rc Γ' J μ ω η (.inr (.act (.prove x.1 x.2 ()))) (m, l)) =
        (fixed g (faked F N Γ rc once call (pure (t (.inl (.inr (.inr x))))) x m)).map fun r =>
          ((r.1.2.map (r.1.1, ·), ()), r.2, (.prove x.1 x.2 (), true) :: l) := by
      refine (fixed_under' F Γ once rc Γ' J ω η t (fun r => (r.1, r.2, (UserAct.prove x.1 x.2 (), true) :: l)) ((.prove x.1 x.2 (), true) :: l)
        ((M F Γ once rc Γ' J ω η N).act (.prove x.1 x.2 ()) true m)).trans ((congrArg _ ((fixed_map ..).trans
          (congrArg _ (fixed_faked F Γ once rc _ g (fun _ => rfl) rfl x m)))).trans (PMF.map_comp ..))
    rw [a, a', PMF.bind_map, PMF.bind_map]
    refine bind_congr_support _ fun r hr => ?_
    obtain ⟨k₁, k₂, k₃⟩ := fixed_leaves g (faked_keeps F Γ once rc _ x m) r hr
    refine H _ _ _ ⟨rfl, k₁.symm, fun x' => ?_, fun x' n => ?_⟩
    · by_cases q : x' = x
      · subst q; exact (update_self x' _ kn).trans k₂.symm
      · exact (update_of_ne q ..).trans ((h₁ x').trans (congrArg _ (k₃ x' q).symm))
    by_cases q : x' = x
    · subst q; exact ⟨_, List.suffix_rfl, .inr ⟨x'.2, (), List.mem_cons_self, .inl rfl⟩⟩
    · exact (h₂ x' (k₃ x' q ▸ n)).imp fun _ h => ⟨h.1.trans (List.suffix_cons ..), h.2⟩
  · intro i ψ ψ' H
    exact (PMF.pure_bind ..).trans ((H _ _ (m, (.corrupt i, false) :: l) ⟨rfl, rfl, h₁, fun x n =>
      (h₂ x n).imp fun _ h => ⟨h.1.trans (List.suffix_cons ..), h.2⟩⟩).trans (PMF.pure_bind (none, m, (.corrupt i, false) :: l) ψ').symm)
theorem ideal_same {E : Env (G ⊕ Z) (Two RG V)} (hE : Tabled E fun _ => true) (A : (users F N Γ' Y).Player Prop) :
    E.Pr (((F.keyed.blankAny N ω).game fun _ => η).run (told F N Γ' Γ J rc once y₀ μ A) ()) =
      (beside E (.random fun _ => μ)).Pr (((M F Γ once rc Γ' J ω η N).game fun _ => μ).run A ()) := by
  let X (pk : Fin N → F.PK) := (keeper F N Γ' μ).first pk >>= fun y => (A y.1).serve (keeper F N Γ' μ).host y.2 >>= fun r => (keeper F N Γ' μ).last r.1 r.2
  have e := funext fun pk => Qrom.Normal.run_aside (teller F N Γ' Γ J rc once y₀) (keeper F N Γ' μ).ν X pk
  let L := (F.keyed.blankAny N ω).game fun _ => η
  refine (Qrom.Normal.beside_pr L.ν E _).symm.trans (.trans ?_ (((via_moved F Γ once rc Γ' J μ ω η E).pr _).symm.trans (Qrom.Normal.beside_pr _ _ _)))
  refine (congrArg (fun B => Env.Pr _ ((codeOf L).run B ())) e).trans
    ((congrArg (Env.Pr _) (Qrom.Normal.run_aside (codeOf L) _ _ ())).trans ((Qrom.Normal.beside_pr _ _ _).symm.trans ?_))
  refine congrArg (fun p : PMF Prop => (p True).toReal) (Qrom.Normal.mix_eq (Qrom.Normal.tabled_beside (Qrom.Normal.tabled_beside hE _) _) fun t => ?_)
  have f : fixed t ((((M F Γ once rc Γ' J ω η N).game fun _ => μ).first ()).via (moved F (N := N))) = (each N fun _ => ω).bind fun pk =>
      (fixed (fun c => t (.inl (.inl c))) (reads F N pk)).map fun d => (pk, (pk, d, fun _ => none, Γ.start), []) := by
    refine (fixed_under' F Γ once rc Γ' J ω η t _ [] _).trans ((PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun pk => ?_)))
    exact (congrArg _ ((fixed_map _ (fun d => (pk, pk, d, fun _ => none, Γ.start)) _).trans
      (congrArg _ (fixed_via _ _ (fun c => t (.inl (.inl c))) (fun _ => rfl) _)))).trans (PMF.map_comp ..)
  refine .trans ?_ ((congrArg (fixed t) (via_bind ..)).trans ((fixed_seq ..).trans ((congrArg (PMF.bind · _) f).trans (PMF.bind_bind ..)))).symm
  refine congrArg (PMF.bind _) (funext fun pk => .trans ?_ (PMF.bind_map ..).symm)
  let H₁ := past (V := (keeper F N Γ' μ).V) (teller F N Γ' Γ J rc once y₀).host
  let H₂ := past (V := (keeper F N Γ' μ).V) (blankHost F ω η N)
  change fixed t ((left ((teller F N Γ' Γ J rc once y₀).first pk) >>= fun y => (X y.1).serve H₁ y.2 >>= fun r => pure r.1.1).serve H₂ ((), []) >>=
    fun r => pure r.1) = _
  have a : (left ((teller F N Γ' Γ J rc once y₀).first pk)).serve H₂ ((), []) =
      (fun d => ((pk, pk, d, fun _ => none, Γ.start), (), [])) <$> left (left (reads F N pk)) := by
    refine (Frame.left_past ..).trans ((congrArg left ((serve_seq ..).trans ((congrArg (· >>= _) (blank_left F ω η _ _)).trans (bind_map_left ..)))).trans ?_)
    exact via_map _ _ _
  refine (congrArg (fixed t) ((congrArg (· >>= _) ((serve_seq ..).trans ((congrArg (· >>= _) a).trans (bind_map_left ..)))).trans
    (LawfulMonad.bind_assoc ..))).trans ((fixed_seq ..).trans ((congrArg (PMF.bind · _) ((fixed_left ..).trans (fixed_left ..))).trans
      (congrArg _ (funext fun d => ?_))))
  have b : ((X pk).serve H₁ (pk, d, fun _ => none, Γ.start) >>= fun r => pure r.1.1).serve H₂ ((), []) >>= (fun r => pure r.1) =
      (A pk).serve (onLeft F Γ once rc Γ' J y₀ μ ω η) (((pk, [], fun _ => none), pk, d, fun _ => none, Γ.start), (), []) >>= fun r => pure r.1 :=
    Frame.nest_twice (A pk) (keeper F N Γ' μ).host H₁ H₂ (·.2.1) (pk, [], fun _ => none) _ _
  refine (congrArg (fixed t) b).trans ((fixed_seq ..).trans (.trans ?_ ((congrArg (fixed t) ((via_bind ..).trans
    (congrArg (· >>= _) (via_serve ..)))).trans (fixed_seq ..)).symm))
  exact Qrom.Normal.run_eq (h' := onRight F Γ once rc Γ' J μ ω η) (Same' F Γ Γ') (fun c s u j => ideal_step' F Γ once rc Γ' J y₀ μ ω η t c s u j)
    (fun _ _ _ _ => rfl) _ ⟨rfl, rfl, fun _ => rfl, fun _ h => absurd rfl h⟩
end Vrf.Symmetric.Many
