import Vrf.Hash.Bias.Proof.Late
import Vrf.Hash.Bias.Proof.AnyKey
/-! Rules for checked verifiers, and bounds on the ideal chance. -/
noncomputable section
namespace Vrf.Hash.Bias
open Classical Common Quantum Quantum.Textbook
open scoped ENNReal
variable {X Y Key In Lab Lab' Show K B : Type} {S : Paths X Y Key In} {place : Lab → Option (Key × In)} {n m : ℕ}
  {V V' : Program X Y (List (Lab × Y))}
namespace Paths
theorem Backs.mono {H T T' a y} (h : S.Backs H T a y) (i : T ⊆ T') : S.Backs H T' a y :=
  let ⟨s, U, a, b, c, d⟩ := h; ⟨s, U, i a, b, c, fun x hx p => i (d x hx p)⟩
theorem Checks.nil : S.Checks n place (pure []) := ⟨_, fun _ => rfl, trivial, by rintro H L T ⟨⟩; simp⟩
theorem Checks.congr (h : S.Checks n place V') (e : ∀ H, fixed H V = fixed H V') : S.Checks n place V :=
  let ⟨U, a, b⟩ := h; ⟨U, fun H => (e H).trans (a H), b⟩
theorem Checks.mono (h : S.Checks n place V) (l : n ≤ m) : S.Checks m place V :=
  let ⟨U, a, b, c⟩ := h; ⟨U, a, b.mono l, c⟩
theorem Checks.relabel {place' : Lab' → Option (Key × In)} (h : S.Checks n place V) (f : Lab → Lab')
    (e : ∀ l, place' (f l) = place l) : S.Checks n place' (List.map (Prod.map f id) <$> V) := by
  obtain ⟨U, a, b, c⟩ := h
  refine ⟨List.map (Prod.map f id) <$> U, fun H => by rw [fixed_map, fixed_map, a], b.bind (b := 0) fun _ => trivial, fun H L T h z hz => ?_⟩
  obtain ⟨w, hw, ⟨⟩⟩ := Option.map_eq_some_iff.1 ((run_map ..).symm.trans h)
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
  exact e u.1 ▸ c H _ _ hw u hu
theorem Checks.append (h : S.Checks n place V) (h' : S.Checks m place V') :
    S.Checks (n + m) place (do let a ← V; (a ++ ·) <$> V') := by
  obtain ⟨U, a, b, c⟩ := h
  obtain ⟨U', a', b', c'⟩ := h'
  refine ⟨do let a ← U; (a ++ ·) <$> U', fun H => by simp only [fixed_seq, fixed_map, a, a'],
    b.bind fun _ => b'.bind (b := 0) fun _ => trivial, fun H L T h z hz => ?_⟩
  obtain ⟨w, hw⟩ := run_some H b
  obtain ⟨w', hw'⟩ := run_some H b'
  simp only [run_bind, run_map, hw, hw', Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rcases List.mem_append.1 hz with k | k
  · exact (c H _ _ hw z k).imp fun _ k => ⟨k.1, k.2.mono (List.subset_append_left ..)⟩
  · exact (c' H _ _ hw' z k).imp fun _ k => ⟨k.1, k.2.mono (List.subset_append_right ..)⟩
theorem Checks.each {k : ℕ} {V : Fin k → Program X Y (List (Lab × Y))} (h : ∀ j, S.Checks n place (V j)) :
    S.Checks (k * n) place ((fun v => (List.ofFn v).flatten) <$> each k V) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    have := (h 0).append (ih fun j => h j.succ)
    rw [show n + k * n = (k + 1) * n by ring] at this
    refine this.congr fun H => congrArg _ ?_
    simp [each_succ]
end Paths
variable [Fintype Y] [Nonempty Y]
theorem env_pr (p : Program X Y Prop) : (Env.random fun _ : X => unif Y).Pr p = pr (random p) id := by
  rw [Env.Pr, Env.law_random, pr_mean, ← mean_ind_true]; rfl
theorem late_le (β : K → PMF B) (A : Owner X Y K B Show) {last last' : K × B → Show → Program X Y Prop}
    (h : ∀ f σ g, Common.mean (fixed g (last f σ)) (fun a => Common.ind (id a)) ≤
      Common.mean (fixed g (last' f σ)) fun a => Common.ind (id a)) : late β last A ≤ late β last' A := by
  refine pr_le_of (random_le fun g => ?_)
  simp only [fixed_seq, Common.mean_bind]
  refine Common.mean_mono _ fun r _ => ?_
  rcases r with ⟨p, _ | f⟩
  · exact le_rfl
  · exact h ..
theorem state_le (β : K → PMF B) (A : Owner X Y K B Show) {φ : Option (K × B) → ℝ≥0∞} {e} (h0 : φ none = 0)
    (h : ∀ k, Common.mean (β k) (fun b => φ (some (k, b))) ≤ e) (T) :
    Common.mean (lazy (fun _ => unif Y) (A.serve (register β) none) T) (fun r => φ r.2) ≤ e := by
  induction A generalizing T with
  | ret a => show Common.mean (.pure _) _ ≤ _; simp [h0]
  | draw q k ih => show Common.mean (q.bind _) _ ≤ _; rw [Common.mean_bind]; exact mean_le _ fun b _ => ih b T
  | ask c k ih =>
    cases c with
    | inl x =>
      show Common.mean (lazy _ (.ask x fun y => (k y).serve _ none) T) _ ≤ _
      cases h : T x with
      | some y => rw [ask_some _ h]; exact ih ..
      | none => rw [ask_none _ h, Common.mean_bind]; exact mean_le _ fun b _ => ih ..
    | inr c =>
      show Common.mean ((β c).bind fun b => lazy _ ((k b).serve _ (some (c, b))) T) _ ≤ _
      simpa only [real_some, Common.mean_bind, Common.mean_map, lazy_map, Common.mean_const] using h c
/-- If each registration has chance at most ε under a random function, so has the run. -/
theorem allowed_le [Fintype Lab] {β : K → PMF B} {W : K × B → List (Lab × Y) → Prop} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, Common.mean (β k) (fun b => Common.mean (unif (Lab → Y)) fun g => ind (Meets (W (k, b)) g)) ≤ .ofReal ε)
    (A : Owner X Y K B Show) : allowed β W A ≤ ε :=
  (ENNReal.ofReal_le_ofReal_iff hε).1 ((allowed_eq A).symm.trans_le (state_le β A rfl h _))
theorem pr_coord {t : ℕ} (j : Fin t) (c : Y) : pr (unif (Fin t → Y)) (fun b => c = b j) = 1 / Fintype.card Y := by
  rw [← pr_eq_value c, pr_mean, pr_mean, ← mean_unif_congr (Equiv.funUnique Unit Y),
    ← mean_comp (s := fun _ : Unit => j) fun _ _ _ => rfl]
  simp [eq_comm]
theorem card_node : (Fintype.card (Fin 32 → Fin 256) : ℝ) = 2 ^ 256 := by simp; norm_num
omit [Fintype Y] [Nonempty Y] in
theorem Within.mono {N c μ P P' e e' : ℝ} {b} (h : Within N c μ b P e) (l : P' ≤ P) (l' : e ≤ e') : Within N c μ b P' e' := by
  cases b <;> simp only [Within, if_true, Bool.false_eq_true, if_false] at * <;>
    linarith [Real.sqrt_le_sqrt l, Real.sqrt_le_sqrt l']
end Vrf.Hash.Bias
