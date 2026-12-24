import Vrf.Ring.Statement.Hashed
import Vrf.Ring.Proof.HonestBase
import Vrf.Nizk.Proof.Digests
/-! # Proper adversaries: the tables fixed one at a time, and the reductions of Theorem 1 -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
variable {W : Ideal.World} {K X M V Y B α β : Type}
/-- The world with one draw. -/
@[reducible] def only (W : Ideal.World) (ω : W.Ω) : Ideal.World := { W with μ := .pure ω }
theorem law_only {Z : Type} {R : Z → Type} (ν : (z : Z) → PMF (R z)) (ω : W.Ω) (p : Prog (W.Z ⊕ Z) (Two W.R R) α) :
    (rom (only W ω).env ν).law p = (lawWith (both (W.g ω) ν) p fun _ => none).map Prod.fst :=
  (rom_law (only W ω) ν p).trans (PMF.pure_bind ..)
theorem pr_sub_le {Z : Type} {R : Z → Type} (ν : (z : Z) → PMF (R z)) {p p' : Prog (W.Z ⊕ Z) (Two W.R R) Prop} {ε : ℝ} (h0 : 0 ≤ ε)
    (h : ∀ ω, (rom (only W ω).env ν).Pr p - (rom (only W ω).env ν).Pr p' ≤ ε) : (rom W.env ν).Pr p - (rom W.env ν).Pr p' ≤ ε := by
  have e : ∀ p : Prog (W.Z ⊕ Z) (Two W.R R) Prop, (rom W.env ν).law p True = mean W.μ fun ω => (rom (only W ω).env ν).law p True :=
    fun p => by simp only [rom_law, ← mean_ind_true, mean_bind, mean_pure]
  have : (rom W.env ν).law p True ≤ (rom W.env ν).law p' True + .ofReal ε := by
    rw [e, e, ← mean_add_const]
    refine mean_mono _ fun ω _ => ?_
    rw [← Env.ofReal_pr, ← Env.ofReal_pr, ← ENNReal.ofReal_add (Env.pr_nonneg ..) h0]
    exact ENNReal.ofReal_le_ofReal (by linarith [h ω])
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) this
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h0] at this
  unfold Env.Pr; linarith
theorem lawWith_host {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q') → τ → PMF (R' x × τ)}
    {k k' : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ x s u, lawWith h (k x s) u = lawWith h (k' x s) u) (p : Prog Q R α) (s u) :
    lawWith h (p.serve k s) u = lawWith h (p.serve k' s) u := by
  induction p generalizing s u with
  | ret a => rfl
  | draw q f ih => exact congrArg q.bind (funext fun b => ih b s u)
  | ask x f ih =>
    show lawWith h (_ >>= _) u = lawWith h (_ >>= _) u
    rw [lawWith_seq, lawWith_seq, e]; exact congrArg _ (funext fun r => ih ..)
namespace Scheme
variable (S : Scheme W K X M V) (ω : W.Ω)
theorem ideal_settle (T : Trier W.R S.RZ (S.St × S.C) S.Wit S.Pf S.G α) (f : α × S.Γ.State → Prop) :
    (rom (only W ω).env S.ν).Pr (f <$> S.Γ.ideal true (T.via (S.settleTry ω))) = (rom (only W ω).env S.ν).Pr (f <$> S.Γ.ideal true T) := by
  rw [Env.Pr, Env.Pr, law_only, law_only]
  simp only [lawWith_map, System.ideal, serve_via]
  rw [lawWith_host fun c t u => ?_]
  cases c <;> simp only [settleTry, serve_call]
  simp [System.idealHost, lawWith_map, lawWith_call, both, PMF.pure_map]; rfl
theorem real_settle (T : Asker W.R S.RZ (S.St × S.C) S.Wit S.Pf Prop) :
    (rom (only W ω).env S.ν).Pr (S.Γ.real (T.via (S.settleAsk ω))) = (rom (only W ω).env S.ν).Pr (S.Γ.real T) := by
  rw [Env.Pr, Env.Pr, law_only, law_only]
  simp only [lawWith_map, System.real, serve_via]
  rw [lawWith_host fun c t u => ?_]
  cases c <;> simp only [settleAsk, serve_call]
  simp [System.realHost, lawWith_map, lawWith_call, both, PMF.pure_map]; rfl
theorem orGuessed_settle (T : Asker W.R S.RZ (S.St × S.C) S.Wit S.Pf Prop) :
    S.Γ.orGuessed (T.via (S.settleAsk ω)) = (S.Γ.orGuessed T).via (S.settleTry ω) := by
  simp only [System.orGuessed, System.forget, via_bind, via_serve, serve_via, via_call, settleTry, via_pure]
  congr 2
  funext c L
  cases c <;> simp only [settleAsk, serve_call, System.forgetHost, serve_pure, via_map, via_call, settleTry, map_pure]
  split <;> rfl
theorem fits_settleTry {T : Trier W.R S.RZ (S.St × S.C) S.Wit S.Pf S.G α} {q n m} (f : T.Fits q n m) :
    Trier.Fits (T.via (S.settleTry ω)) q n m := f.via fun c => by cases c <;> first | exact .pure _ | exact .call _
theorem fits_settleAsk {T : Asker W.R S.RZ (S.St × S.C) S.Wit S.Pf α} {q n} (f : T.Fits q n) :
    Asker.Fits (T.via (S.settleAsk ω)) q n :=
  ⟨calls_via_one (fun c => by cases c <;> first | trivial | exact Hop.calls_call _ le_rfl) f.1,
    calls_via_one (fun c => by cases c <;> first | trivial | exact Hop.calls_call _ le_rfl) f.2⟩
/-- A bound for all adversaries whose statements have the data of one draw is a bound for proper adversaries. -/
theorem simExt_proper {T : Trier W.R S.RZ (S.St × S.C) S.Wit S.Pf S.G α} {ε : ℝ} (h0 : 0 ≤ ε)
    (h : ∀ ω, S.Γ.simExt (rom (only W ω).env S.ν) (T.via (S.settleTry ω)) ≤ ε) : S.Γ.simExt S.env T ≤ ε := by
  have z : ∀ E : Env (W.Z ⊕ S.Z) (Two W.R S.RZ), E.Pr (pure False) = 0 := fun E => by rw [pr_pure]; simp
  have := pr_sub_le S.ν (p := (·.2.failed) <$> S.Γ.ideal true T) (p' := pure False) h0 fun ω => by rw [z, sub_zero, ← S.ideal_settle ω]; exact h ω
  rwa [z, sub_zero] at this
theorem slack_proper {T : Asker W.R S.RZ (S.St × S.C) S.Wit S.Pf Prop} {ε : ℝ} (h0 : 0 ≤ ε)
    (h : ∀ ω, S.Γ.slack (rom (only W ω).env S.ν) (T.via (S.settleAsk ω)) ≤ ε) : S.Γ.slack S.env T ≤ ε :=
  pr_sub_le S.ν h0 fun ω => by rw [← S.ideal_settle ω, ← S.real_settle ω, ← S.orGuessed_settle]; exact h ω

/-! ## The reductions -/
section Spotless
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (o : Q' → Bool) (k : (x : Q) → Prog Q' R' (R x))
/-- No marked call, once the calls are answered by `k`. -/
def Spotless (p : Prog Q R α) : Prop := Law.Calls o (p.via k) 0
variable {o k}
theorem Spotless.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Spotless o k p) (h' : ∀ a, Spotless o k (f a)) : Spotless o k (p >>= f) := by
  unfold Spotless; rw [via_bind]; exact Hop.calls_add h h'
theorem Spotless.map {p : Prog Q R α} (f : α → β) (h : Spotless o k p) : Spotless o k (f <$> p) := h.bind fun _ => trivial
theorem Spotless.via {Q₀ : Type} {R₀ : Q₀ → Type} {g : (x : Q₀) → Prog Q R (R₀ x)} (h : ∀ x, Spotless o k (g x)) (p : Prog Q₀ R₀ α) :
    Spotless o k (p.via g) := by unfold Spotless; rw [via_via]; exact calls_via_zero h p
theorem Spotless.serve {Q₀ : Type} {R₀ : Q₀ → Type} {g : (x : Q₀) → σ → Prog Q R (R₀ x × σ)} (h : ∀ x s, Spotless o k (g x s))
    (p : Prog Q₀ R₀ α) (s) : Spotless o k (p.serve g s) := by unfold Spotless; rw [via_serve]; exact calls_serve_zero h p s
theorem Spotless.each {n} {f : Fin n → Prog Q R α} (h : ∀ i, Spotless o k (f i)) : Spotless o k (each n f) := by
  unfold Spotless; rw [via_each]; exact Hop.calls_each (n := 0) h
theorem Spotless.forEach (l : List β) {f : β → Prog Q R α} (h : ∀ i, Spotless o k (f i)) : Spotless o k (forEach l f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact (h a).bind fun _ => ih.bind fun _ => trivial
theorem Spotless.calc {j : (z : W.Z) → Prog Q R (W.R z)} {ω} (e : ∀ z, (j z).via k = pure (W.g ω z)) (c : Calc W α)
    {f : α → Prog Q R β} (h : Spotless o k (f (c.val ω))) : Spotless o k (c.prog.via j >>= f) := by
  have : ∀ p : Prog W.Z W.R α, (∀ a ∈ (fixed (W.g ω) p).support, Spotless o k (f a)) → Spotless o k (p.via j >>= f) := fun p => by
    induction p with
    | ret a => exact fun h => h a (by simp [fixed])
    | draw q g ih => exact fun h b hb => ih b fun a ha => h a ((PMF.mem_support_bind_iff ..).2 ⟨b, hb, ha⟩)
    | ask z g ih =>
      intro h
      show Law.Calls o (((j z >>= fun r => (g r).via j) >>= f).via k) 0
      rw [LawfulMonad.bind_assoc, via_bind, e, pure_bind]
      exact ih _ h
  exact this _ fun a ha => by rw [c.runs, PMF.mem_support_pure_iff] at ha; exact ha ▸ h
end Spotless
def offTry : Try W.Z S.Z (S.St × S.C) S.Pf → Bool := fun | .simulate s | .check s _ => decide (S.Off ω s) | _ => false
variable {E : Type} {RE : E → Type} (h : (e : E) → Prog W.Z W.R (RE e))
/-- The calls of the simulated world after `close` and `settleTry`. -/
def closed (c : Try (W.Z ⊕ E) S.Z (S.St × S.C) S.Pf) := (S.close h (call c)).via (S.settleTry ω)
theorem close_spotless {p : S.Sim E RE α} (c : Spotless (S.offTry ω) (S.closed ω h) p) : Spotless (S.offTry ω) (S.settleTry ω) (S.close h p) := by
  unfold Spotless at *
  rw [close, via_via]
  exact (congrArg (fun k => Law.Calls _ (p.via k) 0) (funext fun c => by rw [closed, close, via_call])).mp c
theorem spotless_pub (p : Prog W.Z W.R α) : Spotless (S.offTry ω) (S.closed ω h) (S.pub p) := Spotless.via (fun _ => by trivial) p
theorem spotless_further (e : E) : Spotless (S.offTry ω) (S.closed ω h) (S.further e) := by
  unfold Spotless further; rw [via_call, closed, close, via_call]
  exact Spotless.via (k := S.settleTry ω) (fun _ => by trivial) _
theorem spotless_check (s π) : Spotless (S.offTry ω) (S.closed ω h) (S.check s π) := by
  refine Spotless.calc (fun _ => rfl) _ (Spotless.bind ⟨by simp [offTry, Off], fun _ => trivial⟩ fun r => ?_)
  split
  · trivial
  · split
    exacts [(S.spotless_pub ω h _).map _, trivial]
theorem spotless_lookup {Q Q' A B : Type} {R : Q → Type} {R' : Q' → Type} {o : Q' → Bool} {k : (x : Q) → Prog Q' R' (R x)} [Fintype B]
    [Nonempty B] (a : A) (T : A → Option B) : Spotless o k (lookup a T) := by
  unfold lookup; split
  exacts [trivial, fun _ _ => trivial]
theorem spotless_simulated {U} (h : (e : Fin U × Option X) → Prog W.Z W.R V) (A : S.Attacker U α) :
    Spotless (S.offTry ω) (S.closed ω h) (S.simulated A) := by
  refine (Spotless.each fun _ => S.spotless_further ω h _).bind fun pk => (Spotless.via (fun c => ?_) _).map _
  cases c with
  | world z => exact S.spotless_pub ω h _
  | hash z => exact ⟨le_rfl, fun _ => trivial⟩
  | value i x => exact S.spotless_further ω h _
  | prove i root p x m =>
    refine (S.spotless_pub ω h _).bind fun b => ?_
    split
    · exact (S.spotless_further ω h _).bind fun v => Spotless.calc (fun _ => rfl) _ ⟨by simp [offTry, Off], fun _ => trivial⟩
    · trivial
end Scheme
open Scheme in
theorem reductionsProper : ReductionsProper := fun W K X M V Y B _ _ S => by
  refine ⟨fun β A ω => S.close_spotless ω _ ((Spotless.serve (fun c T => ?_) _ _).bind fun r => .forEach _ fun u =>
    (S.spotless_pub ω _ _).bind fun _ => (S.spotless_check ω _ _ _).map _), fun U => ⟨fun A ω => ?_, fun A ω => ?_⟩⟩
  · cases c with
    | world z => exact (S.spotless_pub ω _ _).map _
    | hash z => exact ⟨le_rfl, fun _ => trivial⟩
    | out x v => exact (S.spotless_further ω _ _).bind fun _ => spotless_lookup ..
    | «show» pk => exact (S.spotless_further ω _ _).map _
    | coin => exact fun _ _ => trivial
  · have pub : ∀ {α o} (p : Prog W.Z W.R α), Spotless o (S.settleAsk ω) (p.via fun z => call (R := Nizk.Ask.Reply W.R S.RZ S.Pf) (.other z)) :=
      fun p => Spotless.via (fun _ => by trivial) p
    refine Spotless.bind (fun _ _ => trivial) fun k => Spotless.bind (.each fun _ => pub _) fun pk => Spotless.via (fun c => ?_) _
    cases c with
    | world z => exact pub _
    | hash z => exact ⟨le_rfl, fun _ => trivial⟩
    | value i x => exact pub _
    | prove i root p x m =>
      refine (pub _).bind fun b => ?_
      split
      · exact (pub _).bind fun v => Spotless.calc (fun _ => rfl) _ ((pub _).bind fun _ => ⟨by simp [Off], fun _ => trivial⟩)
      · trivial
  · exact fun k _ => (S.close_spotless ω _ ((S.spotless_simulated ω _ _).bind fun _ => (S.spotless_check ω _ _ _).map _)).map _
end Vrf.Ring
