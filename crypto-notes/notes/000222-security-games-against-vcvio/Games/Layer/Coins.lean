import Games.Dice
import Games.Layer.Subst
/-! Coins do not help an adversary bounded only in its queries; in a game against one oracle with a
payoff of at most 1, some choice of the coins does as well. -/
open Sylvanite ENNReal
namespace Games
variable {Q M PK SK S α β σ : Type} {R : Q → Type}

theorem Ex_pure (a : α) (f : α → ℝ≥0∞) : Ex (PMF.pure a) f = f a := by
  classical
  rw [Ex, tsum_eq_single a] <;> simp +contextual [PMF.pure_apply]

theorem Ex_bind (p : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) : Ex (p.bind k) f = Ex p fun a => Ex (k a) f := by
  simp only [Ex, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem Ex_map (p : PMF α) (m : α → β) (f : β → ℝ≥0∞) : Ex (p.map m) f = Ex p fun a => f (m a) := by
  simp only [← PMF.bind_pure_comp, Ex_bind, Function.comp, Ex_pure]

theorem Ex_le_one (p : PMF α) {f : α → ℝ≥0∞} (h : ∀ a, f a ≤ 1) : Ex p f ≤ 1 :=
  (ENNReal.tsum_le_tsum fun a => mul_le_of_le_one_right' (h a)).trans_eq p.tsum_coe

open Classical in
theorem Pr_eq_Ex (p : PMF α) (E : α → Prop) : Pr p E = Ex p fun a => if E a then 1 else 0 := by
  rw [Pr, PMF.toOuterMeasure_apply]; exact tsum_congr fun a => by by_cases h : E a <;> simp [Set.indicator, h]

theorem true_eq_Ex (p : PMF Bool) : p true = Ex p fun b => if b then 1 else 0 := by simp [Ex]

theorem exists_ge_Ex (p : PMF α) (f : α → ℝ≥0∞) (h : Ex p f ≠ ∞) : ∃ a, Ex p f ≤ f a := by
  by_contra! lt
  obtain ⟨a, ha⟩ := p.support_nonempty
  refine lt_irrefl (Ex p f) (lt_of_lt_of_eq (ENNReal.tsum_lt_tsum (i := a) h (fun b => mul_le_mul_right (lt b).le _) ?_) ?_)
  · exact ENNReal.mul_lt_mul_right ha (p.apply_ne_top a) (lt a)
  · rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

/-- The second program is the first with all coins fixed. -/
inductive Fix : Comp Q R α → Dice Q R α → Prop
  | pure (a) : Fix (.pure a) (.pure a)
  | query (q k k') : (∀ r, Fix (k r) (k' r)) → Fix (.query q k) (.query q k')
  | sample {β : Type} (p : PMF β) (k b d) : Fix (k b) d → Fix (.sample p k) d

theorem Fix.det {c : Comp Q R α} {d} (h : Fix c d) : (dice d).Det := by
  induction h with
  | pure a => exact .pure a
  | query q k k' _ ih => exact .query _ _ ih
  | sample p k b d _ ih => exact ih

theorem cost_query {w : Q → ℕ} {q : Q} {k : R q → Comp Q R α} {n} :
    (Comp.query q k).Cost w n ↔ w q ≤ n ∧ ∀ r, (k r).Cost w (n - w q) := by
  constructor
  · intro h
    generalize hc : Comp.query q k = c at h
    cases h with
    | pure => cases hc
    | sample => cases hc
    | query q' k' n' h => cases hc; exact ⟨by simp, fun u => by simpa using h u⟩
  · rintro ⟨h0, h⟩
    rw [show n = w q + (n - w q) by omega]; exact .query _ _ _ h

theorem cost_sample {w : Q → ℕ} {p : PMF β} {k : β → Comp Q R α} {n} : (Comp.sample p k).Cost w n ↔ ∀ b, (k b).Cost w n :=
  ⟨fun h => by cases h with | sample _ _ _ h => exact h, .sample _ _ _⟩

theorem Fix.cost {c : Comp Q R α} {d} (h : Fix c d) {w n} (hc : c.Cost w n) : (dice d).Cost w n := by
  induction h generalizing n with
  | pure a => exact .pure _ _
  | query q k k' _ ih => exact cost_query.2 ⟨(cost_query.1 hc).1, fun r => ih r ((cost_query.1 hc).2 r)⟩
  | sample p k b d _ ih => exact ih (cost_sample.1 hc b)

/-- Against any oracle whose state is drawn with weights `ν`, some choice of coins gains at least as much as the program. -/
theorem exists_fix (h : ∀ q, σ → PMF (R q × σ)) {g : α × σ → ℝ≥0∞} (hg : ∀ x, g x ≤ 1) (c : Comp Q R α) (ν : σ → ℝ≥0∞)
    (hν : ∑' s, ν s ≠ ∞) : ∃ d, Fix c d ∧ ∑' s, ν s * Ex (c.run h s) g ≤ ∑' s, ν s * Ex ((dice d).run h s) g := by
  induction c generalizing ν with
  | pure a => exact ⟨_, .pure a, le_rfl⟩
  | sample p k ih =>
    have e : ∑' s, ν s * Ex ((Comp.sample p k).run h s) g = Ex p fun b => ∑' s, ν s * Ex ((k b).run h s) g := by
      simp only [Comp.run, Ex_bind]
      simp only [Ex, ← ENNReal.tsum_mul_left (a := p _), ← ENNReal.tsum_mul_left (a := ν _), mul_left_comm (ν _)]
      exact ENNReal.tsum_comm
    obtain ⟨b, hb⟩ := exists_ge_Ex p (fun b => ∑' s, ν s * Ex ((k b).run h s) g) (e ▸ ne_top_of_le_ne_top hν
      (ENNReal.tsum_le_tsum fun s => mul_le_of_le_one_right' (Ex_le_one _ hg)))
    obtain ⟨d, hd, le⟩ := ih b ν hν
    exact ⟨d, .sample p k b d hd, e ▸ hb.trans le⟩
  | query q k ih =>
    have e : ∀ k : R q → Comp Q R α, ∑' s, ν s * Ex ((Comp.query q k).run h s) g =
        ∑' r, ∑' t, (∑' s, ν s * h q s (r, t)) * Ex ((k r).run h t) g := fun k => by
      simp only [Comp.run, Ex_bind]
      rw [← ENNReal.tsum_prod (f := fun r t => (∑' s, ν s * h q s (r, t)) * Ex ((k r).run h t) g)]
      simp only [← ENNReal.tsum_mul_right, mul_assoc]
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun s => ENNReal.tsum_mul_left.symm
    choose d hd le using fun r => ih r (fun t => ∑' s, ν s * h q s (r, t)) (ne_top_of_le_ne_top hν (by
      rw [ENNReal.tsum_comm]
      refine ENNReal.tsum_le_tsum fun s => ?_
      rw [ENNReal.tsum_mul_left]
      refine mul_le_of_le_one_right' (le_of_le_of_eq ?_ (h q s).tsum_coe)
      exact ENNReal.tsum_comp_le_tsum_of_injective (Prod.mk_right_injective r) _))
    exact ⟨.query q d, .query q k d hd, by rw [e]; exact (ENNReal.tsum_le_tsum le).trans_eq (e fun r => dice (d r)).symm⟩

theorem run_index {ι : Type} (h : ι → ∀ q, σ → PMF (R q × σ)) (c : Comp Q R α) (i : ι) (s : σ) :
    c.run (fun q (u : ι × σ) => (h u.1 q u.2).map fun o => (o.1, u.1, o.2)) (i, s) = (c.run (h i) s).map fun o => (o.1, i, o.2) := by
  induction c generalizing s <;> simp_all [Comp.run, PMF.pure_map, PMF.map_bind, PMF.bind_map, Function.comp_def]

/-- The same when a world `i` is drawn first and the adversary sees `v i`. -/
theorem exists_fix_seen {ι V : Type} (p : PMF ι) (v : ι → V) (h : ι → ∀ q, σ → PMF (R q × σ)) (s : ι → σ) {g : ι → α × σ → ℝ≥0∞}
    (hg : ∀ i x, g i x ≤ 1) (A : V → Comp Q R α) : ∃ d : V → Dice Q R α, (∀ x, Fix (A x) (d x)) ∧
      Ex p (fun i => Ex ((A (v i)).run (h i) (s i)) (g i)) ≤ Ex p fun i => Ex ((dice (d (v i))).run (h i) (s i)) (g i) := by
  classical
  let ν : V → ι × σ → ℝ≥0∞ := fun x u => if u.2 = s u.1 then if x = v u.1 then p u.1 else 0 else 0
  have one : ∀ x (F : ι × σ → ℝ≥0∞), ∑' u, ν x u * F u = ∑' i, if x = v i then p i * F (i, s i) else 0 := fun x F => by
    rw [ENNReal.tsum_prod']
    exact tsum_congr fun i => by rw [tsum_eq_single (s i)] <;> simp +contextual [ν]
  have all : ∀ B : V → Comp Q R α, Ex p (fun i => Ex ((B (v i)).run (h i) (s i)) (g i)) = ∑' x, ∑' u, ν x u *
      Ex ((B x).run (fun q (u : ι × σ) => (h u.1 q u.2).map fun o => (o.1, u.1, o.2)) u) fun o => g o.2.1 (o.1, o.2.2) := fun B => by
    simp only [one, run_index, Ex_map]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun i => by rw [tsum_eq_single (v i)] <;> simp +contextual
  choose d hd le using fun x => exists_fix (fun q (u : ι × σ) => (h u.1 q u.2).map fun o => (o.1, u.1, o.2))
    (g := fun o => g o.2.1 (o.1, o.2.2)) (fun _ => hg _ _) (A x) (ν x) (ne_top_of_le_ne_top one_ne_top (by
      simpa using (one x fun _ => 1).trans_le ((ENNReal.tsum_le_tsum fun i => by split <;> simp).trans_eq p.tsum_coe)))
  exact ⟨d, hd, by rw [all, all fun x => dice (d x)]; exact ENNReal.tsum_le_tsum le⟩

/-- Every forger is matched by one without coins that asks along the same paths. -/
theorem Scheme.exists_fix [DecidableEq Q] (D : ∀ q, PMF (R q)) (X : Scheme Q R M PK SK S) (fresh) (A : Forger Q R M PK S) :
    ∃ d : PK → Dice (Q ⊕ M) (SumR R fun _ => S) (M × S), (∀ pk, Fix (A pk) (d pk)) ∧
      rom D (X.forge fresh A) true ≤ rom D (X.forge fresh fun pk => dice (d pk)) true := by
  obtain ⟨d, hd, le⟩ := exists_fix_seen (X.keygen.run (ro D) []) (·.1.1) (fun i q (u : List (M × S) × Log Q R) =>
    ((X.signer i.1.1 i.1.2 q u.1).run (ro D) u.2).map fun o => (o.1.1, o.1.2, o.2)) (fun i => ([], i.2))
    (g := fun i o => Ex ((X.verify i.1.1 o.1.1 o.1.2).run (ro D) o.2.2) fun v => if (fresh o.2.1 o.1 && v.1) then 1 else 0)
    (fun _ _ => Ex_le_one _ fun _ => by split <;> simp) A
  refine ⟨d, hd, ?_⟩
  simpa only [rom, Scheme.forge, true_eq_Ex, Ex_map, run_bind, run_sim, Ex_bind, Comp.run, Ex_pure] using le

/-- The same for a program that is the whole experiment. -/
theorem rom_exists_fix [DecidableEq Q] (D : ∀ q, PMF (R q)) {τ} (g : ∀ q, τ → Comp Q R (R q × τ)) (t : τ) (c : Comp Q R α) (E : α × τ → Prop) :
    ∃ d, Fix c d ∧ Pr (rom D (c.sim g t)) E ≤ Pr (rom D ((dice d).sim g t)) E := by
  simp only [rom, Pr_eq_Ex, Ex_map, run_sim]
  obtain ⟨d, hd, le⟩ := exists_fix_seen (PMF.pure ()) id
    (fun _ q (u : τ × Log Q R) => ((g q u.1).run (ro D) u.2).map fun o => (o.1.1, o.1.2, o.2)) (fun _ => (t, []))
    (g := fun _ o => open Classical in if E (o.1, o.2.1) then 1 else 0) (fun _ _ => by split <;> simp) fun _ => c
  exact ⟨d (), hd (), by simpa only [Ex_pure] using le⟩

end Games
