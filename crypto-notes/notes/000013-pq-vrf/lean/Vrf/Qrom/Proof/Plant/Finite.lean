import Vrf.Qrom.Proof.Plant.Top
import Common.OracleGames.Proof.Law
/-! # Random oracles on any domain, through finitely many points

Each run calls finitely many points. On the runs that stay in a list l, random oracles act as one table that is drawn on
l and fixed elsewhere. A chance is the supremum of such parts, so no measure on tables is needed. -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum Function
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

/-- The table drawn on l, with a fixed possible answer elsewhere. -/
def drawOn : List Z → PMF (Table V)
  | [] => .pure fun z => (ν z).support_nonempty.some
  | z :: l => (drawOn l).bind fun g => (ν z).map (update g z)
theorem fits_update {g : Table V} (f : Fits ν g) {z v} (hv : v ∈ (ν z).support) : Fits ν (update g z v) := fun y => by
  by_cases e : y = z
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact f y
theorem drawOn_fits (l : List Z) : ∀ g ∈ (drawOn ν l).support, Fits ν g := by
  induction l with
  | nil => intro g hg; rw [drawOn, PMF.mem_support_pure_iff] at hg; subst hg; exact fun z => Set.Nonempty.some_mem _
  | cons z l ih =>
    intro g hg
    rw [drawOn, PMF.mem_support_bind_iff] at hg
    obtain ⟨g', h', hg⟩ := hg
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hg
    exact fits_update ν (ih g' h') hv
theorem redraw {l : List Z} {z : Z} (hz : z ∈ l) (F : Table V → ℝ≥0∞) :
    mean (drawOn ν l) F = mean (drawOn ν l) fun g => mean (ν z) fun v => F (update g z v) := by
  induction l generalizing F with
  | nil => cases hz
  | cons y l ih =>
    simp only [drawOn, Common.mean_bind, Common.mean_map]
    by_cases e : z = y
    · subst e; simp only [update_idem, Common.mean_const]
    · rw [ih ((List.mem_cons.1 hz).resolve_left e)]
      conv_rhs => rw [ih ((List.mem_cons.1 hz).resolve_left e)]
      refine congrArg _ (funext fun g => ?_)
      simp only [update_comm e, mean_comm (ν y) (ν z), update_idem, Common.mean_const]
theorem fixed_map (g : Table V) (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f :=
  fixed_bind' g p _
theorem lazy_map (f : α → β) (p : Prog Z V α) (T) : lazy ν (f <$> p) T = (lazy ν p T).map f := by
  rw [lazy_eq_law, lazy_eq_law, lawWith_map, PMF.map_comp, PMF.map_comp]; rfl
theorem logged_fst (p : Prog Z V α) : Prod.fst <$> logged p = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun v => (Law.map_bind _ _ _).trans (ih v))
theorem mean_logged_ask (g : Table V) (z : Z) (k : V z → Prog Z V α) (φ) :
    mean (fixed g (logged (.ask z k))) φ = mean (fixed g (logged (k (g z)))) fun r => φ (r.1, z :: r.2) := by
  rw [logged, fixed, fixed_map, Common.mean_map]
theorem mean_logged_draw (g : Table V) (p : PMF β) (k : β → Prog Z V α) (φ) :
    mean (fixed g (logged (.draw p k))) φ = mean p fun b => mean (fixed g (logged (k b))) φ := by
  rw [logged, fixed, Common.mean_bind]
theorem lazy_on (l : List Z) (p : Prog Z V α) (φ : α × List Z → ℝ≥0∞) (inside : ∀ r, φ r ≠ 0 → ∀ z ∈ r.2, z ∈ l) (T) :
    mean (lazy ν (logged p) T) φ = mean (drawOn ν l) fun g => mean (fixed (cover T g) (logged p)) φ := by
  induction p generalizing T φ with
  | ret a => simp [logged, lazy, fixed]
  | draw p k ih =>
    simp only [mean_logged_draw]
    rw [logged, lazy, Common.mean_bind, mean_comm]
    exact congrArg _ (funext fun b => ih b φ inside T)
  | ask z k ih =>
    have sub : ∀ r : α × List Z, φ (r.1, z :: r.2) ≠ 0 → ∀ y ∈ r.2, y ∈ l :=
      fun r h y hy => inside _ h y (List.mem_cons_of_mem _ hy)
    simp only [mean_logged_ask]
    cases e : T z with
    | some v =>
      rw [logged, lazy_ask_some _ e, lazy_map, Common.mean_map, ih v _ sub]
      simp only [cover, e, Option.getD_some]
    | none =>
      rw [logged, lazy_ask_none _ e, Common.mean_bind]
      simp only [lazy_map, Common.mean_map]
      by_cases hz : z ∈ l
      · rw [redraw ν hz, mean_comm]
        refine congrArg _ (funext fun v => ?_)
        rw [ih v _ sub]
        refine congrArg _ (funext fun g => ?_)
        rw [cover_update e, show cover (update T z (some v)) g z = v by simp [cover]]
      · have (r : α × List Z) : φ (r.1, z :: r.2) = 0 := by
          by_contra h; exact hz (inside _ h z List.mem_cons_self)
        simp [this]
/-- A bound on each part of the runs, for tables drawn on l and results whose listed points lie in l, bounds the mean. -/
theorem random_le (p : Prog Z V α) (φ : α → ℝ≥0∞) (need : α → List Z) {c : ℝ≥0∞}
    (h : ∀ l : List Z, mean (drawOn ν l) (fun g => mean (fixed g p) fun y => φ y * ind (∀ z ∈ need y, z ∈ l)) ≤ c) :
    mean ((Env.random ν).law p) φ ≤ c := by
  rw [Lifting.law_random, ← logged_fst p, lazy_map, Common.mean_map, Common.mean, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let l : List Z := s.toList.flatMap fun r => need r.1 ++ r.2
  let φ' (r : α × List Z) := φ r.1 * ind (∀ z ∈ need r.1, z ∈ l) * ind (∀ z ∈ r.2, z ∈ l)
  have a : ∑ r ∈ s, lazy ν (logged p) (fun _ => none) r * φ r.1 ≤ mean (lazy ν (logged p) fun _ => none) φ' := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun r hr => ?_)) (ENNReal.sum_le_tsum s)
    have m (z) (hz : z ∈ need r.1 ++ r.2) : z ∈ l := List.mem_flatMap.2 ⟨r, Finset.mem_toList.2 hr, hz⟩
    simp only [φ']
    rw [ind_pos fun z hz => m z (List.mem_append_left _ hz), ind_pos fun z hz => m z (List.mem_append_right _ hz), mul_one, mul_one]
  refine a.trans ((lazy_on ν l p φ' (fun r hr => by_contra fun n => hr (by simp only [φ', ind_neg n, mul_zero])) _).le.trans
    (le_trans (Common.mean_mono _ fun g _ => ?_) (h l)))
  conv_rhs => rw [← logged_fst p, fixed_map, Common.mean_map]
  exact Common.mean_mono _ fun r _ => mul_le_of_le_one_right' (ind_le_one _)
/-- Runs that do not call z do not see its answer. -/
theorem unseen (g : Table V) (z v) (p : Prog Z V α) (φ : α × List Z → ℝ≥0∞) (off : ∀ r, z ∈ r.2 → φ r = 0) :
    mean (fixed (update g z v) (logged p)) φ = mean (fixed g (logged p)) φ := by
  induction p generalizing φ with
  | ret a => rfl
  | draw p k ih => simp only [mean_logged_draw, ih _ φ off]
  | ask y k ih =>
    simp only [mean_logged_ask]
    by_cases e : y = z
    · subst e; simp [off]
    · rw [update_of_ne e]; exact ih _ _ fun r hr => off _ (List.mem_cons_of_mem _ hr)
/-- The chance that a run calls z does not depend on the answer at z. -/
theorem seen (g : Table V) (z v) (p : Prog Z V α) :
    mean (fixed (update g z v) (logged p)) (fun r => ind (z ∈ r.2)) = mean (fixed g (logged p)) fun r => ind (z ∈ r.2) := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp only [mean_logged_draw, ih]
  | ask y k ih =>
    simp only [mean_logged_ask]
    by_cases e : y = z
    · subst e; simp
    · rw [update_of_ne e]; simpa [Ne.symm e] using ih _
theorem calls_sum (g : Table V) (o : Z → Bool) (F : Finset Z) {p : Prog Z V α} {n : ℕ} (c : Law.Calls o p n) :
    ∑ z ∈ F, ind (o z) * mean (fixed g (logged p)) (fun r => ind (z ∈ r.2)) ≤ n := by
  induction p generalizing n with
  | ret a => simp [logged, fixed]
  | draw p k ih =>
    simp only [mean_logged_draw, ← Common.mean_mul p, ← mean_sum _ p]
    exact Common.mean_le _ fun b hb => ih b (c b hb)
  | ask y k ih =>
    simp only [mean_logged_ask]
    have := cast_split c.1 1 1
    simp only [mul_one] at this
    rw [← this]
    refine le_trans (Finset.sum_le_sum (g := fun z => ind (o z) * ind (z = y) + _) fun z _ => ?_)
      (Finset.sum_add_distrib.le.trans (add_le_add ?_ (ih _ (c.2 (g y)))))
    · rw [← mul_add, add_comm, ← mean_add_const]
      exact mul_le_mul_right (Common.mean_mono _ fun r _ => by rw [List.mem_cons, add_comm]; exact ind_or_le _ _) _
    · refine (Finset.sum_le_sum_of_subset (Finset.subset_insert y F)).trans ?_
      rw [Finset.sum_eq_single y (fun z _ h => by simp [ind_neg h]) (by simp)]
      cases o y <;> simp [ind]
end Vrf.Qrom
