import Games.VCVio.Layer
import ToMathlib.Probability.ProbabilityMassFunction.TotalVariation
/-! Left open by `references/` of note 000005: statistical distance, runs on a table, and query bounds and the lazy oracle for programs
and answers with arbitrary laws. -/
open OracleComp OracleSpec Sylvanite ENNReal References.Oracle
namespace Games.VCVio.N000005
variable {Q α : Type} {R : Q → Type}

theorem excess_comm (p q : PMF α) : ∑' x, (p x - q x) = ∑' x, (q x - p x) := by
  have h (p q : PMF α) : ∑' x, (p x - q x) + ∑' x, min (p x) (q x) = 1 := by
    rw [← ENNReal.tsum_add, ← p.tsum_coe]; exact tsum_congr fun x => tsub_add_min
  have fin : ∑' x, min (p x) (q x) ≠ ⊤ := ne_top_of_le_ne_top one_ne_top (le_add_self.trans (h p q).le)
  refine (ENNReal.add_left_inj fin).1 ((h p q).trans ?_)
  simp only [min_comm (p _)]; exact (h q p).symm

theorem etvDist_eq (p q : PMF α) : p.etvDist q = ∑' x, (p x - q x) := by
  simp only [PMF.etvDist, ENNReal.absDiff, ENNReal.tsum_add, excess_comm q p, ← two_mul]
  rw [mul_comm, ENNReal.mul_div_cancel_right (by simp) (by simp)]

theorem pr_le (p q : PMF α) (E : α → Prop) : Sylvanite.Pr p E ≤ Sylvanite.Pr q E + p.etvDist q := by
  simp only [etvDist_eq, Sylvanite.Pr, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun x => by by_cases h : E x <;> simp [Set.indicator, h, le_add_tsub]

/-- `Close` bounds VCVio's total variation distance. -/
theorem close_iff (ε : ℝ≥0∞) (p q : PMF α) : Close ε p q ↔ p.etvDist q ≤ ε := by
  refine ⟨fun h => ?_, fun h E => ⟨(pr_le p q E).trans (by gcongr), (pr_le q p E).trans (by rw [q.etvDist_comm]; gcongr)⟩⟩
  have e : Sylvanite.Pr p (fun x => q x ≤ p x) = Sylvanite.Pr q (fun x => q x ≤ p x) + p.etvDist q := by
    simp only [etvDist_eq, Sylvanite.Pr, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    refine tsum_congr fun x => ?_
    rcases le_or_gt (q x) (p x) with h | h
    · simp [Set.indicator, h]
    · simp [Set.indicator, h.not_ge, tsub_eq_zero_of_le h.le]
  have fin : Sylvanite.Pr q (fun x => q x ≤ p x) ≠ ⊤ := by
    rw [Sylvanite.Pr, PMF.toOuterMeasure_apply]; exact q.tsum_coe_indicator_ne_top _
  exact (ENNReal.add_le_add_iff_left fin).1 (e ▸ (h _).1)

/-- `adv` is the total variation distance of two bits. -/
theorem adv_eq_etvDist (p q : PMF Bool) : adv p q = p.etvDist q := by
  have h := excess_comm p q
  rw [etvDist_eq, adv]
  simp only [tsum_fintype, Fintype.sum_bool] at h ⊢
  have s (p : PMF Bool) : p true + p false = 1 := by simpa using p.tsum_coe
  have flip (p q : PMF Bool) (h : p true ≤ q true) : q false ≤ p false :=
    (ENNReal.add_le_add_iff_left (p.apply_ne_top true)).1 (by rw [s, ← s q]; gcongr)
  rcases le_total (p true) (q true) with o | o
  · simp only [tsub_eq_zero_of_le o, tsub_eq_zero_of_le (flip p q o), zero_add, add_zero] at h ⊢; simp [h]
  · simp [tsub_eq_zero_of_le o, tsub_eq_zero_of_le (flip q p o)]

/-- For every program, `Cost` is the bound that VCVio's `IsQueryBound` unfolds to, where coins are free and the query `q` costs `w q`.
`IsQueryBound` itself is stated for one universe only. -/
theorem cost_iff (w : Q → ℕ) (c : Comp Q R α) (n : ℕ) :
    PFunctor.FreeM.IsRollBound (P := (laws + hs R).toPFunctor) (ofComp c) n (fun t b => Sum.elim (fun _ => 0) w t ≤ b) (fun t b => b - Sum.elim (fun _ => 0) w t) ↔ c.Cost w n := by
  induction c generalizing n with
  | pure a => exact ⟨fun _ => .pure _ _, fun _ => trivial⟩
  | sample p k ih =>
    exact ⟨fun h => .sample _ _ _ fun b => (ih b _).1 (h.2 b), fun h => by
      cases h with | sample _ _ _ h => exact ⟨Nat.zero_le _, fun b => (ih b _).2 (h b)⟩⟩
  | query q k ih =>
    constructor
    · rintro ⟨h0, h⟩
      rw [show n = w q + (n - w q) from (Nat.add_sub_cancel' h0).symm]; exact .query _ _ _ fun r => (ih r _).1 (h r)
    · intro h
      generalize hc : Comp.query q k = c at h
      cases h with
      | pure => cases hc
      | sample => cases hc
      | query q' k' n' h => cases hc; exact ⟨Nat.le_add_right .., fun u => (ih u _).2 (by simpa using h u)⟩

/-- `Det` says that no coin is asked for. -/
theorem det_iff (c : Comp Q R α) : 
    PFunctor.FreeM.IsRollBound (P := (laws + hs R).toPFunctor) (ofComp c) () (fun t _ => Sum.isRight t) (fun _ b => b) ↔ c.Det := by
  induction c with
  | pure a => exact ⟨fun _ => .pure _, fun _ => trivial⟩
  | sample p k ih => exact ⟨fun h => absurd h.1 Bool.false_ne_true, nofun⟩
  | query q k ih => exact ⟨fun h => .query _ _ fun r => (ih r).1 (h.2 r), fun h => by cases h with | query _ _ h => exact ⟨rfl, fun r => (ih r).2 (h r)⟩⟩

variable [DecidableEq Q]

/-- `evalLog` answers queries from the table, read as a cache of VCVio, and fails on coins and on missing entries. -/
theorem evalLog_eq (L : Log Q R) (c : Comp Q R α) :
    L.evalLog c = simulateQ (r := Option) (handler (fun _ => none) (L.get : (hs R).QueryCache)) (ofComp c) := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Option.bind _) (funext ih)
  | sample p k ih => rfl

theorem get_cons (L : Log Q R) (q : Q) (u : R q) : Log.get (⟨q, u⟩ :: L) = QueryCache.cacheQuery (spec := hs R) L.get q u := by
  funext x
  by_cases e : x = q
  · subst e; simp [Log.get]
  · exact (List.dlookup_cons_ne L ⟨q, u⟩ e).trans (QueryCache.cacheQuery_of_ne (spec := hs R) L.get u e).symm

/-- For every program and all laws of answers, `ro D` is VCVio's caching of an oracle that draws from `D`. -/
theorem ro_eq (D : ∀ q, PMF (R q)) (c : Comp Q R α) (L : Log Q R) :
    (simulateQ (r := StateT (hs R).QueryCache PMF)
        (handler (fun p s => p.map (·, s)) (QueryImpl.withCaching (spec := hs R) (m := PMF) D)) (ofComp c)).run L.get =
      (c.run (ro D) L).map fun o => (o.1, o.2.get) := by
  rw [← run_eq]
  induction c generalizing L with
  | pure a => simp [Comp.run, PMF.pure_map]
  | sample p k ih => simp only [Comp.run, PMF.map_bind, ih]
  | query q k ih =>
    simp only [Comp.run, PMF.map_bind, ← ih, ro]
    cases h : L.get q with
    | some r => exact (congrArg (PMF.bind · _) (QueryImpl.withCaching_run_some (spec := hs R) (m := PMF) D h)).trans (by simp [pure])
    | none =>
      refine (congrArg (PMF.bind · _) (QueryImpl.withCaching_run_none (spec := hs R) (m := PMF) D h)).trans ?_
      simp only [PMF.monad_map_eq_map, PMF.bind_map, Function.comp_def, get_cons]

end Games.VCVio.N000005
