import Vrf.Hash.Audit.Proof.Hidden
import Quantum.Proof.HideTop
import Common.OracleGames.Proof.Chains
import Common.Hops.Witness.Attackers
/-! SM-TCR for a random oracle, and the audited key. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Vrf.Core Function Ahead
open Quantum hiding mean mean_const mean_add mean_bind mean_map mean_mul mean_mono
open scoped ENNReal
variable {X Y Par T In N α : Type}

theorem lazy_known {V : X → Type} (ν : (x : X) → PMF (V x)) (T₀ : Tab V) (p : Prog X V α) (T : Tab V) :
    lazy ν p (fun x => (T₀ x).or (T x)) = lazy ν (p.via fun x => (T₀ x).elim (call x) pure) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw p k ih => simp only [lazy, Prog.via, ih]
  | ask x k ih =>
    rw [Prog.via, lazy]
    cases h : T₀ x with
    | some v => exact ih v T
    | none =>
      show _ = lazy ν (.ask x _) T
      rw [lazy, Option.none_or]
      cases T x with
      | some v => exact ih v T
      | none =>
        refine congrArg (ν x).bind (funext fun v => Eq.trans (congrArg _ (funext fun y => ?_)) (ih v (update T x (some v))))
        by_cases c : y = x
        · subst c; simp [h]
        · simp [update_of_ne c]
theorem fixed_via {Q : Type} {R : Q → Type} {V : X → Type} (g : (x : X) → V x) {f : (x : Q) → Prog X V (R x)} {a : (x : Q) → R x}
    (h : ∀ x, fixed g (f x) = .pure (a x)) (p : Prog Q R α) : fixed g (p.via f) = fixed a p := by
  induction p with
  | ret b => rfl
  | draw p k ih => simp only [Prog.via, fixed, ih]
  | ask x k ih => exact (fixed_bind g (f x) _).trans (by rw [h, PMF.pure_bind]; exact ih _)
variable [Fintype Y] [Nonempty Y] [Fintype Par] [Nonempty Par] [Fintype T] [Fintype In] (e : Par × T × In ↪ X) (π : Y → N)
abbrev cutAt (P : Par) (t : T) (x : In) : Prog X (fun _ => Y) N := π <$> call (e (P, t, x))
/-- The game once the parameter is drawn. -/
def after' (p : Prog (X ⊕ Move T In) (Two (fun _ => Y) (Move.Reply Par N)) (T × In)) (s : Par × List (T × In) × Bool) :
    Prog X (fun _ => Y) Prop :=
  p.serve (challenge (cutAt e π)).host s >>= fun r => (challenge (cutAt e π)).last r.1 r.2
/-- A bound for each G, with the table under the parameter drawn whole, bounds the game. -/
theorem smtcr_le (B : Finder (fun _ => Y) Par T In N) {c : ℝ≥0∞} (h : ∀ G, mean (unif Par) (fun P => mean (unif (T × In → Y))
    fun U => fixed (laid e G P U) (after' e π (B ()) (P, [], false)) True) ≤ c) :
    (Env.random fun _ => unif Y).law ((challenge (cutAt e π)).run B ()) True ≤ c := by
  let T₀ (P : Par) (U : T × In → Y) : Tab fun _ : X => Y := fun x => if h : ∃ z, e (P, z) = x then some (U h.choose) else none
  let p : Prog X (fun _ => Y) Prop := .draw (unif Par) fun P => .draw (unif (T × In → Y)) fun U =>
    (after' e π (B ()) (P, [], false)).via fun x => (T₀ P U x).elim (call x) pure
  have : (Env.random fun _ => unif Y).law ((challenge (cutAt e π)).run B ()) = (Env.random fun _ => unif Y).law p := by
    rw [Env.law_random, Env.law_random]
    refine congrArg (unif Par).bind (funext fun P => ?_)
    refine (Hop.Moment.fill_all (F := T × In) (e := fun z => e (P, z)) (fun _ _ t => (Prod.mk.inj (e.injective t)).2) (fun _ => rfl)
      (fun _ => rfl) (T₀ P) (fun U z => ?_) (fun U x n => dif_neg fun ⟨z, t⟩ => n z t) _).symm.trans ?_
    · have h : ∃ z', e (P, z') = e (P, z) := ⟨z, rfl⟩
      simp only [T₀]; rw [dif_pos h, (Prod.mk.inj (e.injective h.choose_spec)).2]
    · refine (congrArg₂ PMF.bind (by congr!) (funext fun U => ?_))
      rw [← lazy_known]; simp only [Option.or_none]; rfl
  rw [this, ← mean_ind_true, ← mean_const ((Env.random fun _ : X => unif Y).law (pure ())) c]
  refine tabled_mean (Lifting.tabled_random ..) fun G => ?_
  rw [mean_const]
  refine le_trans (le_of_eq ?_) (h G)
  simp only [p, fixed, mean_bind, mean_ind_true]
  refine congrArg _ (funext fun P => congrArg _ (funext fun U => ?_))
  rw [fixed_via G (a := laid e G P U) fun x => ?_]
  by_cases h : ∃ z, e (P, z) = x <;> simp only [T₀, laid, h, dite_true, dite_false] <;> rfl
variable [∀ y', Nonempty {y // π y ≠ π y'}]
def won (a : T × In) (s : St Par T In π) : Prop :=
  ∃ x, (a.1, x) ∈ s.2.2.1 ∧ (s.2.2.1.map Prod.fst).Nodup ∧ a.2 ≠ x ∧ π (s.2.1 a).1 = π (s.2.1 (a.1, x)).1
theorem real_eq (G : X → Y) (P) (W : T × In → Y × Other π) (p) (l b) : fixed (laid e G P fun z => (W z).1) (after' e π p (P, l, b)) True =
    Ahead.val (world e G true) (fun a s => ind (won π a s)) p (P, W, l, b) := by
  induction p generalizing l b with
  | ret a =>
    refine (congrArg (· True) (fixed_last (Th := cutAt e π) (g := laid e G P fun z => (W z).1)
      (f := fun P' t x => π (laid e G P (fun z => (W z).1) (e (P', t, x)))) (fun _ _ _ => rfl) a P l b)).trans ?_
    rw [← mean_ind_true, mean_pure]; simp only [laid_at]; rfl
  | draw q k ih => exact (mean_ind_true _).symm.trans ((mean_bind ..).trans (congrArg _ (funext fun a => (mean_ind_true _).trans (ih a l b))))
  | ask x k ih =>
    rw [val_ask]
    refine (congrArg (fixed _ · True) (serve_ask (challenge (cutAt e π)).host x k (P, l, b) _)).trans ?_
    rcases x with x | ⟨t', x⟩ | _
    · exact ih _ l b
    · cases b
      · refine Eq.trans ?_ (ih _ ((t', x) :: l) false)
        show fixed _ (after' e π (k (some (π (laid e G P _ (e (P, t', x)))))) _) True = _
        rw [laid_at]; rfl
      · exact ih _ l true
    · exact ih _ l true
theorem won_sec {a} {s : St Par T In π} (h : won π a s) : Sec s.2.1 s.2.2.1 a := by
  obtain ⟨x, m, n, d, q⟩ := h
  refine ⟨_, ?_, q⟩
  rw [aim, if_neg fun t : a ∈ _ => d (congrArg Prod.snd (List.inj_on_of_nodup_map n t m rfl)), lookup_of_mem n m]; rfl
theorem quantum_le {μ : ℝ} (h0 : 0 ≤ μ) (hP : Spread (unif Par) μ) (hY : Spread ((unif Y).map π) μ) (B : Attacker ..) (q d c : ℕ)
    (hB : B.Caps Sum.isLeft 1 q d c) : smtcr (.random fun _ => unif Y) (cutAt e π) B.shadow ≤ work q d (c + 1) * μ := by
  have le {β : Type} {l : PMF β} (h : Spread l μ) (a) : l a ≤ .ofReal μ :=
    (ENNReal.ofReal_toReal (l.apply_ne_top a)).ge.trans (ENNReal.ofReal_le_ofReal (h a))
  have hπ (y') : mean (unif Y) (fun y => ind (π y = π y')) ≤ .ofReal μ := by
    have := le hY (π y'); rwa [← mean_ind_eq, mean_map] at this
  refine Env.pr_le_ofReal _ (by unfold work; positivity) (smtcr_le e π _ fun G => ?_)
  let ν : PMF (St Par T In π) := (unif Par).bind fun P => (unif _).map fun W => (P, W, [], false)
  have u : T × In → Y × Other π := fun _ => Nonempty.some inferInstance
  have R := Ahead.bridged _ _ _ _ _ _ _ _ h0 (hidePlayer _ _ _ B _ 1 q d c μ hB) _ ν (world e G) (hit e) (won π) (pair e G) fun p _ => by
    simp only [ν, mean_bind, mean_map]
    refine hidden_le e G hπ _ (fun r P => r.bind fun | .inl x => if h : ∃ z, e (P, z) = x then some h.choose else none | _ => none)
      (fun r l u => ?_) ?_ p [] u
    · rw [mean_comm]
      refine mean_le _ fun W _ => ?_
      by_cases n : ∃ P z, r = some (.inl (e (P, z)))
      · obtain ⟨P₀, z₀, rfl⟩ := n
        refine le_trans (mean_mono _ fun P _ => ind_mono ?_) ((mean_ind_eq _ P₀).trans_le (le hP P₀))
        rintro ⟨_, ⟨⟩, -, z, t, -⟩
        exact (Prod.mk.inj (e.injective (Sum.inl.inj t))).1.symm
      · exact mean_le _ fun P _ => (ind_neg fun ⟨y, a, _, z, t, _⟩ => n ⟨P, z, t ▸ a⟩).trans_le zero_le
    · rintro _ P W l ⟨_, rfl, -, z, rfl, t⟩
      have h : ∃ z', e (P, z') = e (P, z) := ⟨z, rfl⟩
      exact ⟨z, by simp only [Option.bind_some, dif_pos h, (Prod.mk.inj (e.injective h.choose_spec)).2]; rfl, t rfl⟩
  have z : mean ν (Ahead.val (world e G false) (fun a s => ind (won π a s)) (B.shadow ())) ≤ .ofReal μ := by
    simp only [ν, mean_bind, mean_map]
    refine hidden_le e G hπ _ (fun a _ => some a) (fun a l u => mean_le _ fun P _ => ?_) (fun a P W l h => ⟨a, rfl, won_sec π h⟩) _ [] u
    refine le_trans (mean_mono _ fun W _ => ?_) (named_le hπ l u fun _ => .pure (some a))
    rw [mean_pure]; exact ind_mono fun h => ⟨a, rfl, won_sec π h⟩
  have r : mean (unif Par) (fun P => mean (unif (T × In → Y)) fun U => fixed (laid e G P U) (after' e π (B.shadow ()) (P, [], false)) True) =
      mean ν (Ahead.val (world e G true) (fun a s => ind (won π a s)) (B.shadow ())) := by
    simp only [ν, mean_bind, mean_map, ← real_eq]
    refine congrArg _ (funext fun P => ?_)
    rw [← mean_unif_congr (Equiv.arrowProdEquivProdArrow ..).symm, mean_unif_prod]
    simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, mean_const]
  have f : mean ν (Ahead.val (world e G true) (fun a s => ind (won π a s)) (B.shadow ())) ≠ ⊤ :=
    r ▸ mean_ne_top _ fun _ => mean_le_one _ fun _ => PMF.coe_le_one ..
  rw [r, ← ENNReal.ofReal_toReal f]
  refine ENNReal.ofReal_le_ofReal ((chains.2.2.2 _ _ _ _ ENNReal.toReal_nonneg (chains.2.2.1 _ _ μ _ _ _ _
    (add_le_add_left (ENNReal.toReal_le_of_le_ofReal h0 z) _) le_rfl R)).trans (le_of_eq ?_))
  rw [work, show μ + c * μ = (c + 1) * μ by ring, show ((1 : ℕ) : ℝ) * d * q * μ = q * d * μ by push_cast; ring,
    Real.sqrt_mul' _ h0, Real.sqrt_mul' _ h0, ← mul_assoc, ← add_mul, mul_pow, Real.sq_sqrt h0]
theorem work_zero (c : ℝ) (h : 0 ≤ c) : work ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) c = c := by simp [work, Real.sq_sqrt h]
theorem randomOracle : RandomOracle := fun X Y Par T In N _ _ _ _ _ _ e π μ hP hY => by
  have h0 : 0 ≤ μ := ENNReal.toReal_nonneg.trans (hP (Nonempty.some inferInstance))
  have key (B : Attacker ..) (q d c : ℕ) (hB : B.Caps Sum.isLeft 1 q d c) :
      smtcr (.random fun _ => unif Y) (cutAt e π) B.shadow ≤ work q d (c + 1) * μ := by
    by_cases n : ∀ y', Nonempty {y // π y ≠ π y'}
    · exact quantum_le e π h0 hP hY B q d c hB
    · obtain ⟨y', n⟩ := not_forall.1 n
      have one : 1 ≤ μ := by
        refine le_trans (le_of_eq ?_) (hY (π y'))
        rw [← mean_ind_eq, mean_map, mean_congr _ fun y _ => ind_pos (by_contra fun t => n ⟨y, t⟩), mean_const]; rfl
      have : 1 ≤ work q d (c + 1) := one_le_pow₀ (le_add_of_le_of_nonneg (Real.one_le_sqrt.2 (by linarith [c.cast_nonneg (α := ℝ)])) (by positivity))
      exact (Env.pr_le_one ..).trans (one_le_mul_of_one_le_of_one_le this one)
  refine ⟨fun B q hB => ?_, key⟩
  obtain ⟨A, c, rfl⟩ := Hop.Witness.embeds _ _ _ _ _ B q fun _ => hB
  exact (key A 0 0 q c).trans_eq (by rw [work_zero _ (by positivity)])
end Vrf.Hash.Audit
