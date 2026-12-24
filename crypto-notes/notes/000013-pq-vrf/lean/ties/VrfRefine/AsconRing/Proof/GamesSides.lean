import VrfRefine.AsconRing.Proof.GamesIdeal
/-! # Players made from attackers on anonymity and pseudorandomness -/
noncomputable section
namespace VrfRefine.AsconRing.Wire
open Classical Common Vrf.Core Function Vrf.Core.Proof Vrf.Core.Proof.Blind
variable {P Q : Type} {R : Q → Type} {M : Ring Q R} {w : Wire M} {n : ℕ}
variable {O : P → Type} (c c' : w.Code) (b : Bool)
theorem side_lift (k : (y : P) → Prog Q R (O y)) (A : _ → Prog _ ((c.ring O).Sides n) Prop) (pk) :
    (((c.ring O).side n b).run A pk).via (lift k) = ((c.ring R).side n b).run (fun pk => (A pk).via (lift k)) pk := by
  show ((A pk).serve ((c.ring O).side n b).host (pk, []) >>= _).via _ = ((A pk).via _).serve ((c.ring R).side n b).host (pk, []) >>= _
  erw [via_bind, via_serve, serve_via]
  refine congrArg (· >>= _) (congrArg (Prog.serve · (A pk) (pk, [])) (funext₂ fun x s => ?_))
  rcases x with y | (e | (⟨i, l, x, m, a⟩ | i) | p) | ⟨i, l, x, m, a⟩
  · refine (via_map ..).trans ((congrArg _ (via_call ..)).trans (Eq.symm ((serve_via ..).trans ?_)))
    exact (congrArg (Prog.serve · (k y) s) (funext₂ fun z s => serve_call ((c.ring R).side n b).host (.inl z) s)).trans (serve_still ..)
  · exact (via_map ..).trans ((congrArg _ (via_call ..)).trans (serve_call ((c.ring R).side n b).host (.inr (.inl (.output e))) s).symm)
  · exact (via_map ..).trans ((congrArg _ (via_call ..)).trans
      (serve_call ((c.ring R).side n b).host (.inr (.inl (.act (.prove i l x m a)))) s).symm)
  · exact (via_map ..).trans ((congrArg _ (via_call ..)).trans (serve_call ((c.ring R).side n b).host (.inr (.inl (.act (.corrupt i)))) s).symm)
  · exact p.elim
  · refine Eq.trans ?_ (serve_call ((c.ring R).side n b).host (.inr (.inr (i, l, x, m, a))) s).symm
    erw [via_ite]
    exact if_congr Iff.rfl ((via_map ..).trans (congrArg _ (via_call ..))) rfl
theorem side_ideal (B : M.Blind n) (μ) (E : Env Q R) (k : (y : P) → Prog Q R (O y)) (A : _ → Prog _ ((c.ring O).Sides n) Prop) :
    E.Pr (((w.blind B c).game μ).run (fun pk => (((c.ring O).side n true).run A pk).via (lift k)) ()) =
      E.Pr (((w.blind B c).game μ).run (fun pk => (((c.ring O).side n false).run A pk).via (lift k)) ()) := by
  rw [funext (side_lift c true k A), funext (side_lift c false k A)]
  exact Blind.ideal_eq (M := w.blind B c) μ E fun pk => (A pk).via (lift k)
theorem side_code (A : _ → Prog _ ((c.ring O).Sides n) Prop) : ((c'.ring O).side n b).run A = ((c.ring O).side n b).run A := by
  funext pk
  show (A pk).serve ((c'.ring O).side n b).host (pk, []) >>= _ = (A pk).serve ((c.ring O).side n b).host (pk, []) >>= _
  refine congrArg (· >>= _) (congrArg (Prog.serve · (A pk) (pk, [])) (funext₂ fun x s => ?_))
  rcases x with y | (e | (⟨i, l, x, m, a⟩ | i) | p) | ⟨i, l, x, m, a⟩ <;> rfl
theorem anonymous_eq (E : Env P O) (A : _ → Prog _ ((c.ring O).Sides n) Prop) : (c'.ring O).anonymous n E A =
    ((c'.ring O).system n false).real E (((c.ring O).side n true).run A) - ((c'.ring O).system n false).real E (((c.ring O).side n false).run A) := by
  rw [← side_code c c', ← side_code c c']; rfl
theorem side_calls {A : _ → Prog _ ((c.ring O).Sides n) Prop} {pk o o' m} (e : (A pk).Calls o m) (e₁ : ∀ y, o' (.inl y) = o (.inl y))
    (e₂ : ∀ c c', o' (.inr c) → o (.inr c')) : (((c.ring O).side n b).run A pk).Calls o' m := by
  show ((A pk).serve ((c.ring O).side n b).host (pk, []) >>= _).Calls _ _
  refine Prog.Calls.bind (b := 0) ((Prog.Calls.serve (k := 1) (fun x s => ?_) e _).mono (one_mul m).le) fun _ => trivial
  have j (c c') : (o' (.inr c)).toNat ≤ 1 * (o (.inr c')).toNat := by
    cases u : o' (.inr c)
    exacts [Nat.zero_le _, by rw [e₂ c c' u]; rfl]
  rcases x with y | (e | (⟨i, l, x, m, a⟩ | i) | p) | ⟨i, l, x, m, a⟩
  exacts [⟨by rw [e₁, one_mul], fun _ => trivial⟩, ⟨j .., fun _ => trivial⟩, ⟨j .., fun _ => trivial⟩, ⟨j .., fun _ => trivial⟩, p.elim,
    .ite ⟨j .., fun _ => trivial⟩ trivial]
theorem fresh_code {P' : Type} (O' : P' → Type) : System.Fresh (S := (c'.ring O').system n false) = System.Fresh (S := (c.ring O).system n false) := by
  funext l e
  have : System.acts (S := (c'.ring O').system n false) l = System.acts (S := (c.ring O).system n false) l :=
    congrArg (List.filterMap · l) (funext fun | ⟨.output _, _⟩ | ⟨.act (.prove ..), _⟩ | ⟨.act (.corrupt _), _⟩ | ⟨.peek _, _⟩ => rfl)
  exact congrArg (fun a => ¬ System.Opened (S := (c.ring O).system n false) a e ∧ ∀ r, ⟨.output e, r⟩ ∉ l) this
variable (μ : PMF M.Out)
theorem answers_lift {Q : Type} {R : Q → Type} (k : (y : P) → Prog Q R (O y)) (A : ((c.ring O).system n false).Tester) (pk) :
    ((((c.ring O).system n false).answers (fun _ => μ) b).run A pk).via (lift k) =
      (((c'.ring R).system n false).answers (fun _ => μ) b).run (fun pk => (A pk).via (lift k)) pk := by
  let h := (((c'.ring R).system n false).answers (fun _ => μ) b).host
  show ((A pk).serve (((c.ring O).system n false).answers (fun _ => μ) b).host ([], ∅, fun _ => none) >>= _).via _ =
    ((A pk).via _).serve h ([], ∅, fun _ => none) >>= _
  erw [via_bind, via_serve, serve_via]
  refine congrArg₂ (· >>= ·) (congrArg (Prog.serve · (A pk) ([], ∅, fun _ => none)) (funext₂ fun x s => ?_))
    (funext fun r => ?_)
  swap
  · simp only [System.answers, via_pure]
    erw [fresh_code (O := O) c c' R]
  rcases x with y | (e | (⟨i, l, x, m, a⟩ | i) | p) | e
  · refine (via_map ..).trans ((congrArg _ (via_call ..)).trans (Eq.symm ((serve_via ..).trans ?_)))
    exact (congrArg (Prog.serve · (k y) s) (funext₂ fun z s => serve_call h (.inl z) s)).trans (serve_still ..)
  · exact (via_map ..).trans ((congrArg _ (via_call ..)).trans (serve_call h (.inr (.inl (.output e))) s).symm)
  · exact (via_map ..).trans ((congrArg _ (via_call ..)).trans (serve_call h (.inr (.inl (.act (.prove i l x m a)))) s).symm)
  · exact (via_map ..).trans ((congrArg _ (via_call ..)).trans (serve_call h (.inr (.inl (.act (.corrupt i)))) s).symm)
  · exact p.elim
  · refine Eq.trans ?_ (serve_call h (.inr (.inr e)) s).symm
    refine (via_bind ..).trans (congrArg₂ (· >>= ·) (via_call ..) (funext fun y => (via_ite ..).trans (if_congr Iff.rfl rfl ?_)))
    refine (via_map ..).trans (congrArg _ ?_)
    cases s.2.2 e <;> rfl
theorem answers_ideal (B : M.Blind n) (y : M.Out) (E : Env Q R) (k : (y : P) → Prog Q R (O y)) (A : ((c.ring O).system n false).Tester) :
    E.Pr (((w.blind B c).game μ).run (fun pk => ((((c.ring O).system n false).answers (fun _ => μ) true).run A pk).via (lift k)) ()) =
      E.Pr (((w.blind B c).game μ).run (fun pk => ((((c.ring O).system n false).answers (fun _ => μ) false).run A pk).via (lift k)) ()) := by
  rw [funext (answers_lift c c true μ k A), funext (answers_lift c c false μ k A), ← sim_run (w.blind B c) μ y, ← sim_run (w.blind B c) μ y]
  exact Proof.ideal_eq (S := (c.ring R).system n false) (M := (w.blind B c).sim y) (fun _ => μ) E fun pk => (A pk).via (lift k)
theorem pseudorandom_eq (E : Env P O) (A : ((c.ring O).system n false).Tester) :
    ((c'.ring O).system n false).pseudorandom E (fun _ => μ) A =
      ((c'.ring O).system n false).real E ((((c.ring O).system n false).answers (fun _ => μ) true).run A) -
        ((c'.ring O).system n false).real E ((((c.ring O).system n false).answers (fun _ => μ) false).run A) := by
  have e (b) : (((c.ring O).system n false).answers (fun _ => μ) b).run A = (((c'.ring O).system n false).answers (fun _ => μ) b).run A :=
    funext fun pk => by simpa only [via_lift] using answers_lift c c' b μ call A pk
  rw [e, e]
  have k (b) := ((Proof.deltaHides _ _ ((c'.ring O).system n false) fun _ => μ).2 b).1 E A
  rw [System.pseudorandom, k, k]
theorem answers_calls {A : ((c.ring O).system n false).Tester} {pk o o' m} (e : (A pk).Calls o m) (e₁ : ∀ y, o' (.inl y) = o (.inl y))
    (e₂ : ∀ c c', o' (.inr c) → o (.inr c')) : ((((c.ring O).system n false).answers (fun _ => μ) b).run A pk).Calls o' m := by
  show ((A pk).serve (((c.ring O).system n false).answers (fun _ => μ) b).host ([], ∅, fun _ => none) >>= _).Calls _ _
  refine Prog.Calls.bind (b := 0) ((Prog.Calls.serve (k := 1) (fun x s => ?_) e _).mono (one_mul m).le) fun _ => trivial
  have j (c c') : (o' (.inr c)).toNat ≤ 1 * (o (.inr c')).toNat := by
    cases u : o' (.inr c)
    exacts [Nat.zero_le _, by rw [e₂ c c' u]; rfl]
  rcases x with y | c | e
  · exact ⟨by rw [e₁, one_mul], fun _ => trivial⟩
  · exact ⟨j .., fun _ => trivial⟩
  · refine Prog.Calls.bind (b := 0) ((Prog.Calls.call _).mono (j ..)) fun y => .ite trivial (.map ?_)
    cases s.2.2 e
    exacts [fun _ => trivial, trivial]
end VrfRefine.AsconRing.Wire
