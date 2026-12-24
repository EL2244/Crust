import Vrf.Hash.Bias.Statement.Paths
import Common.Tools.Prog
import Common.Tools.Law
import Common.OracleGames.Proof.Law
import Common.OracleGames.Proof.Mean
/-! Chances, uniform functions, and runs at a fixed hash. -/
noncomputable section
namespace Vrf.Hash.Bias
open Classical Common Quantum Quantum.Textbook Function
open scoped ENNReal
variable {X Y A B α β : Type}

theorem pr_mean (p : PMF α) (E : α → Prop) : pr p E = (mean p fun a => ind (E a)).toReal := by rw [mean_ind]; rfl
theorem pr_pos (p : PMF α) (E : α → Prop) : 0 ≤ pr p E := ENNReal.toReal_nonneg
theorem pr_le_of {p : PMF α} {p' : PMF β} {E : α → Prop} {E' : β → Prop}
    (h : mean p (fun a => ind (E a)) ≤ mean p' fun a => ind (E' a)) : pr p E ≤ pr p' E' := by
  rw [pr_mean, pr_mean]; exact ENNReal.toReal_mono (mean_ind_ne_top _ _) h
theorem pr_mono (p : PMF α) {E E' : α → Prop} (h : ∀ a, E a → E' a) : pr p E ≤ pr p E' :=
  pr_le_of (mean_ind_mono p fun a _ => h a)
theorem pr_one (p : PMF α) (E : α → Prop) : pr p E ≤ 1 := by
  rw [pr_mean]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using mean_ind_le_one p E)
theorem pr_false (p : PMF α) {E : α → Prop} (h : ∀ a, ¬ E a) : pr p E = 0 := by simp [pr_mean, ind_neg (h _)]
theorem pr_or (p : PMF α) (E E' : α → Prop) : pr p (fun a => E a ∨ E' a) ≤ pr p E + pr p E' := by
  simp only [pr_mean]; exact toReal_le_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _) (mean_ind_or_le ..)
theorem pr_exists {ι : Type} (s : Finset ι) (p : PMF α) (E : ι → α → Prop) {c : ℝ} (h : ∀ i ∈ s, pr p (E i) ≤ c) :
    pr p (fun a => ∃ i ∈ s, E i a) ≤ s.card * c := by
  induction s using Finset.induction_on with
  | empty => simp [pr_false]
  | insert i s hi ih =>
    simp only [Finset.mem_insert, exists_eq_or_imp, Finset.card_insert_of_notMem hi]
    refine (pr_or ..).trans ?_
    have := h i (by simp); have := ih fun j hj => h j (by simp [hj]); push_cast; linarith
theorem pr_map (p : PMF α) (f : α → β) (E : β → Prop) : pr (p.map f) E = pr p fun a => E (f a) := by
  simp only [pr_mean, mean_map]
theorem ofReal_pr (p : PMF α) (E : α → Prop) : .ofReal (pr p E) = mean p fun a => ind (E a) := by
  rw [pr_mean, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
theorem pr_le_iff {p : PMF α} {E : α → Prop} {c : ℝ} (hc : 0 ≤ c) : pr p E ≤ c ↔ mean p (fun a => ind (E a)) ≤ .ofReal c := by
  rw [← ofReal_pr, ENNReal.ofReal_le_ofReal_iff hc]
variable [Fintype Y] [Nonempty Y]
theorem pr_eq_value (y : Y) : pr (unif Y) (· = y) = 1 / Fintype.card Y := by
  rw [pr_mean, mean_ind_eq, unif_apply]; simp
theorem mean_fst [Fintype A] [Nonempty A] (g : Y → ℝ≥0∞) : mean (unif (Y × A)) (fun u => g u.1) = mean (unif Y) g := by
  simp [mean_unif_prod]
theorem mean_snd [Fintype A] [Nonempty A] (g : A → ℝ≥0∞) : mean (unif (Y × A)) (fun u => g u.2) = mean (unif A) g := by
  simp [mean_unif_prod]
theorem pr_fst [Fintype A] [Nonempty A] (E : Y → Prop) : pr (unif (Y × A)) (fun u => E u.1) = pr (unif Y) E := by
  rw [pr_mean, pr_mean, mean_fst fun y => ind (E y)]
theorem pr_snd [Fintype A] [Nonempty A] (E : A → Prop) : pr (unif (Y × A)) (fun u => E u.2) = pr (unif A) E := by
  rw [pr_mean, pr_mean, mean_snd fun y => ind (E y)]
/-- A uniform function is uniform on distinct points. -/
theorem mean_comp [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {s : A → B} (hs : Injective s) (g : (A → Y) → ℝ≥0∞) :
    mean (unif (B → Y)) (fun f => g (f ∘ s)) = mean (unif (A → Y)) g := by
  let e : A ⊕ ((Set.range s)ᶜ : Set B) ≃ B := ((Equiv.ofInjective s hs).sumCongr (.refl _)).trans (Equiv.Set.sumCompl _)
  let e' := (Equiv.sumArrowEquivProdArrow A _ Y).symm.trans (e.arrowCongr (.refl Y))
  rw [← mean_unif_congr e', ← mean_fst (A := ((Set.range s)ᶜ : Set B) → Y) g]
  refine mean_congr _ fun u _ => congrArg g (funext fun a => ?_)
  have : e.symm (s a) = .inl a := e.symm_apply_eq.2 rfl
  simp [e', this]; rfl
theorem mean_split {Lab D S : Type} [Fintype Lab] [Fintype D] [Fintype S] (g : (Lab × (D ⊕ S) → Y) → ℝ≥0∞) : mean (unif (Lab × (D ⊕ S) → Y)) g =
    mean (unif (Lab × D → Y)) fun δ => mean (unif (Lab × S → Y)) fun o => g fun u => u.2.elim (fun d => δ (u.1, d)) fun s => o (u.1, s) := by
  let e : (Lab × D → Y) × (Lab × S → Y) ≃ (Lab × (D ⊕ S) → Y) :=
    (Equiv.sumArrowEquivProdArrow _ _ Y).symm.trans ((Equiv.prodSumDistrib ..).symm.arrowCongr (.refl Y))
  rw [← mean_unif_congr e, mean_unif_prod]
  refine mean_congr _ fun δ _ => mean_congr _ fun o _ => congrArg g (funext fun u => ?_)
  obtain ⟨l, d | s⟩ := u <;> rfl

omit [Fintype Y] [Nonempty Y]
theorem run_bind (H : X → Y) (p : Program X Y α) (f : α → Program X Y β) :
    run H (p >>= f) = (run H p).bind fun r => (run H (f r.1)).map fun u => (u.1, r.2 ++ u.2) := by
  induction p with
  | ret a => show run H (f a) = _; simp [run]
  | draw q k ih => rfl
  | ask x k ih =>
    show (run H (k (H x) >>= f)).map _ = _
    rw [ih]; simp only [run]
    cases run H (k (H x)) <;> simp [Function.comp_def]
theorem run_map (H : X → Y) (p : Program X Y α) (f : α → β) : run H (f <$> p) = (run H p).map fun r => (f r.1, r.2) := by
  rw [← bind_pure_comp, run_bind]; cases run H p <;> simp [Prog.pure_eq, run]
/-- A run reads the hash at its points alone. -/
theorem run_congr {H H' : X → Y} {p : Program X Y α} {r} (h : run H p = some r) (e : ∀ x ∈ r.2, H' x = H x) :
    run H' p = some r := by
  induction p generalizing r with
  | ret a => exact h
  | draw => cases h
  | ask x k ih =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [run, e x (by simp), ih _ hu fun z hz => e z (by simp [hz])]; rfl
theorem run_some (H : X → Y) {p : Program X Y α} {o n} (h : Law.Plain o p n) : ∃ r, run H p = some r := by
  induction p generalizing n with
  | ret a => exact ⟨_, rfl⟩
  | draw => cases h
  | ask x k ih => obtain ⟨r, hr⟩ := ih _ (h.2.2 (H x)); exact ⟨_, by rw [run, hr]; rfl⟩
theorem fixed_run {H : X → Y} {p : Program X Y α} {r} (h : run H p = some r) : fixed H p = .pure r.1 := by
  induction p generalizing r with
  | ret a => cases h; rfl
  | draw => cases h
  | ask x k ih => obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h; exact ih _ (r := u) hu
theorem fixed_seq {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
theorem fixed_map {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (f : α → β) :
    fixed g (f <$> p) = (fixed g p).map f := by rw [← bind_pure_comp, fixed_seq]; rfl
/-- A bound at each fixed hash holds for the random oracle. -/
theorem random_le [Fintype Y] [Nonempty Y] {p : Program X Y α} {p' : Program X Y β} {φ : α → ℝ≥0∞} {φ' : β → ℝ≥0∞}
    (h : ∀ g, mean (fixed g p) φ ≤ mean (fixed g p') φ') : mean (random p) φ ≤ mean (random p') φ' :=
  averaged X α β _ _ p p' φ φ' h
end Vrf.Hash.Bias
