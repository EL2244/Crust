import EkexMemory.Fingerprint.Trees

/-! # Climbing the chain

We start from an inverter for the permutations of the first `c` coordinates, and free the other coordinates in one or two steps. An
inverter may fail at some codes, so we also follow the share of these. -/

noncomputable section
namespace EkexMemory
open Matrix Complexity Shared.Quantum Assertion
open Equiv (Perm)

/-- A step frees `v` coordinates, with a list of `L` entries and `s + 1` swap tests against `w` references each. It finds the order of these
coordinates either before it makes the fingerprints of the list, or (`nested`) in each comparison. If another step follows, it is repeated
`m + 1` times, and a code counts as good if all but a share `β` of its images were good. -/
structure Step : Type where
  {v : ℕ}
  tree : Tree v
  nested : Bool
  (L s w m : ℕ)
  β : ℚ

/-- The gates of an inverter, and its error at the good codes. -/
structure Bill : Type where
  (P R ε : ℚ)

/-- The gates for `l` fingerprints of one code. -/
def Bill.fingerprints (b : Bill) (l : ℕ) : ℚ := b.P + l * (2 * b.R + 5 * largeCost)

def Bill.prod (b : Bill) (o : StateBill) : Bill :=
  ⟨b.fingerprints o.r + o.P, b.fingerprints o.k + o.R + b.R + 2 * largeCost, (2 * root o.r + 2 * root o.k + 1) * b.ε + o.ε⟩

/-- The collision search among `I` cosets. Here the last number is the probability of failure that the search adds. -/
def Bill.collision (b : Bill) (o : StateBill) (I L s w a length : ℕ) : Bill :=
  let k := o.k + s
  let r := o.r + s * w
  let comparison := o.P + o.R + (s * a + testGates s w length + 2 ^ 22 : ℕ)
  let trial := (2 * root k + 1) * b.ε + 2 * root ((2 * root r * b.ε + o.ε) ^ 2 + L / ((w + 1) ^ s : ℕ))
  ⟨L * (b.fingerprints r + largeCost) + 4 * largeCost,
    trialsUp (I / L) * (b.fingerprints k + b.R + 71 * largeCost + L * (2 * comparison + 2 ^ 28)) + 3 * largeCost, up (trial ^ 2 + 4 * L / I)⟩

def Step.bill (S : Step) (N rows c : ℕ) (b : Bill) : Bill :=
  let order := S.tree.bill (actCost rows S.v) (6 * N * rows)
  if S.nested then b.collision order ((c + S.v).fast_choose S.v) S.L (S.s + 1) S.w (actCost rows S.v) (6 * N * rows)
  else (b.prod order).collision ⟨0, 0, 0, 0, 0⟩ ((c + S.v).fast_choose S.v) S.L (S.s + 1) S.w 0 (6 * N * rows)

/-- The paper's condition (Chain): from an inverter for `c` coordinates that fails at a share `ς` of the codes, the steps reach all `N`
coordinates within the budget, and succeed more than half of the time. -/
def climbs (N rows : ℕ) (budget : ℚ) : List Step → (c : ℕ) → Bill → (ς : ℚ) → Bool
  | [], _, _, _ => false
  | S :: later, c, b, ς =>
    let b' := S.bill N rows c b
    decide (c + S.v ≤ N ∧ 0 < S.L ∧ S.L ≤ (c + S.v).fast_choose S.v) &&
      if c + S.v = N then decide (b'.P + b'.R ≤ budget ∧ ς + b'.ε ≤ 0.4999) else
        decide (0 < S.β) && climbs N rows budget later (c + S.v)
          ⟨(S.m + 1) * (b'.P + largeCost), (S.m + 1) * (b'.R + 6 * largeCost), up (root (S.β + b'.ε) ^ (S.m + 1))⟩ (ς / S.β)

variable [Model] {Γ G Q X : Type} [Group Γ] [Group G] [Group Q] [Register Γ] [Register G] [Register Q] [Register X]
  {N rows u c : ℕ} {b : Bill} {good : Oracle → X → Prop}

theorem HasInverter.nonneg {ρ : Γ →* Perm X} {P R : ℝ} {error : Oracle → X → ℝ} : HasInverter ρ P R error → 0 ≤ P ∧ 0 ≤ R
  | ⟨_, _, pre, run, hP, hR, _⟩ => ⟨pre.cost_nonneg.trans hP, run.cost_nonneg.trans hR⟩

def Bill.Pays (b : Bill) (ρ : Γ →* Perm X) (good : Oracle → X → Prop) : Prop := 0 ≤ (b.ε : ℝ) ∧ HasInverter ρ b.P b.R (errorOn good b.ε)

/-- The inverter fails with probability `b.ε` more than the share of bad images. -/
def Bill.PaysOnAverage (b : Bill) (ρ : Γ →* Perm X) (good : Oracle → X → Prop) : Prop :=
  0 ≤ (b.ε : ℝ) ∧ HasInverter ρ b.P b.R fun H Y => √(((unif Γ).pr fun x => ¬good H (ρ x Y)) + b.ε)

theorem Bill.Pays.collision {ρ : Γ →* Perm X} {f : G × Q →* Γ} {o : StateBill} {I L a length : ℕ} (pays : b.Pays (firstFactor (ρ.comp f)) good)
    (orders : o.Pays (secondFactor (ρ.comp f))) (acts : Acts a (secondFactor (ρ.comp f))) (invariant : ∀ H Y h, good H Y → good H (ρ (f h) Y))
    (ext : Extension largeCost I ρ f) (pos : 0 < L) (le : L ≤ I) (short : len X ≤ length) (small : len Γ ≤ 14 * 2 ^ 14 ∧ len Q ≤ 14 * 256) (s w : ℕ) :
    (b.collision o I L (s + 1) w a length).PaysOnAverage ρ good := by
  obtain ⟨ε0, inverter⟩ := pays
  obtain ⟨ε0', R0', orders⟩ := orders
  obtain ⟨P0, R0⟩ := inverter.nonneg
  have P0' := orders.nonneg
  have small : (len Γ : ℝ) ≤ 14 * 2 ^ 14 ∧ (len Q : ℝ) ≤ 14 * 256 := by exact_mod_cast small
  have error : trialError (o.k + (s + 1)) (o.r + (s + 1) * w) L b.ε o.ε (testError (s + 1) w) ^ 2 + 4 * L / I ≤
      (b.collision o I L (s + 1) w a length).ε := by
    refine le_trans ?_ (le_up _)
    generalize o.k + (s + 1) = k, o.r + (s + 1) * w = r
    have scan := sqrt_le_root (y := (2 * √r * b.ε + o.ε) ^ 2 + L * testError (s + 1) w ^ 2)
      (x := (2 * root r * b.ε + o.ε) ^ 2 + L / ((w + 1) ^ (s + 1) : ℕ)) (by positivity) (by
        rw [testError_sq, mul_one_div]; push_cast; gcongr; exact sqrt_natCast_le_root r)
    generalize root (_ + _) = bound at scan ⊢
    push_cast
    refine add_le_add (pow_le_pow_left₀ (by unfold trialError; positivity) ?_ 2) le_rfl
    rw [trialError]; linarith [mul_le_mul_of_nonneg_right (sqrt_natCast_le_root k) ε0]
  refine ⟨le_trans (by positivity) error, (inverter.collision (orders.comparison acts s.succ_pos w) invariant ext pos (by exact_mod_cast le)).mono
    ?_ ?_ fun H Y => (min_le_left _ _).trans (Real.sqrt_le_sqrt (by linarith))⟩ <;> simp only [Bill.collision, Bill.fingerprints] <;> push_cast
  · rfl
  · have count : trials (I / L) ≤ trialsUp (I / L) := by simpa using trials_le (I := I / L) (by push_cast; positivity)
    refine add_le_add (le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ L.cast_nonneg)) (trials_nonneg _))
      (mul_le_mul_of_nonneg_right count (by positivity))) le_rfl
    linarith [testCost_le (s := s + 1) (w := w) short, small.1, small.2]

/-- The other kind of step: first erase the order, and then search with plain swap tests. -/
theorem Bill.Pays.ordered {ρ : Γ →* Perm X} {f : G × Q →* Γ} {o : StateBill} {I L length : ℕ} (pays : b.Pays (firstFactor (ρ.comp f)) good)
    (orders : o.Pays (secondFactor (ρ.comp f))) (invariant : ∀ H Y h, good H Y → good H (ρ (f h) Y)) (nested : Extension largeCost I ρ f)
    (plain : Extension largeCost I ρ (f.comp (.fst _ (Perm (Fin 0))))) (undo : Computes largeCost fun x : Q × X => ρ (f (1, x.1⁻¹)) x.2)
    (pos : 0 < L) (le : L ≤ I) (short : len X ≤ length) (small : len Γ ≤ 14 * 2 ^ 14) (s w : ℕ) :
    ((b.prod o).collision ⟨0, 0, 0, 0, 0⟩ I L (s + 1) w 0 length).PaysOnAverage ρ good := by
  have error : 2 * √o.r * b.ε + (2 * √o.k * b.ε + o.ε + b.ε) ≤ (b.prod o).ε := by
    simp only [Bill.prod]; push_cast
    linarith [mul_le_mul_of_nonneg_right (sqrt_natCast_le_root o.r) pays.1, mul_le_mul_of_nonneg_right (sqrt_natCast_le_root o.k) pays.1]
  have both : (b.prod o).Pays (ρ.comp f) good :=
    ⟨le_trans (by have := pays.1; have := orders.1; positivity) error, (pays.2.prod orders.2.2 invariant nested.free nested.inner undo).mono
      (by simp [Bill.prod, Bill.fingerprints]) (by simp [Bill.prod, Bill.fingerprints]) fun H Y => (min_le_left _ _).trans (by
        unfold errorOn; split_ifs; exacts [error, le_rfl])⟩
  rw [show ρ.comp f = firstFactor (ρ.comp (f.comp (.fst _ (Perm (Fin 0))))) from MonoidHom.ext fun _ => rfl] at both
  exact both.collision (o := ⟨0, 0, 0, 0, 0⟩) (a := 0) ⟨by simp, by simp, (HasStateInverter.trivial _).mono (by simp) (by simp [len_perm_zero]) (by simp)⟩
    ((runs_one.reads.mono (by simp)).congr fun _ g => by rw [Subsingleton.elim g 1, map_one]; exact basisMap_id.symm)
    (fun H Y h => invariant H Y h.1) plain pos le short ⟨small, by rw [len_perm_zero]; omega⟩ s w

variable {ρ : Perm (Fin N) →* Perm X}

/-- A good code stays good when its first `c` coordinates are permuted, and when the others are. -/
structure Symmetric (ρ : Perm (Fin N) →* Perm X) (le : c ≤ N) (good : Oracle → X → Prop) : Prop where
  unfixed : ∀ H Y g, good H Y → good H (ρ (widen le g) Y)
  fixed : ∀ H Y (π : Perm (Fin N)), (∀ i : Fin N, i < c → π i = i) → good H Y → good H (ρ π Y)

/-- **One step.** -/
theorem Step.pays (S : Step) (tower : Tower ρ rows u) (le : c + S.v ≤ N) (late : N ≤ c + u) (pays : b.Pays (ρ.comp (widen (by omega : c ≤ N))) good)
    (symmetric : Symmetric ρ (by omega : c ≤ N) good) (pos : 0 < S.L) (short : S.L ≤ (c + S.v).fast_choose S.v) :
    (S.bill N rows c b).PaysOnAverage (ρ.comp (widen le)) good := by
  have few : S.v ≤ 256 := by have := tower.few; omega
  have small : len (Perm (Fin (c + S.v))) ≤ 14 * 2 ^ 14 := (len_perm_le (le.trans tower.short)).trans (by have := tower.short; omega)
  have orders := S.tree.pays few (tower.acts le late) tower.length
  have invariant H Y (h : _ × _) (hY : good H Y) : good H (ρ (widen le (join c S.v h)) Y) := by
    rw [show h = (1, h.2) * (h.1, 1) by simp, map_mul, map_mul, ← act_act, widen_join_first]
    exact symmetric.fixed _ _ _ (widen_join_second le _) (symmetric.unfixed _ _ _ hY)
  rw [show ρ.comp (widen _) = firstFactor ((ρ.comp (widen le)).comp (join c S.v)) from
    MonoidHom.ext fun g => congrArg ρ (widen_join_first le g).symm] at pays
  rw [← Nat.choose_eq_fast_choose] at short
  rw [Step.bill, ← Nat.choose_eq_fast_choose]
  generalize S.tree.bill _ _ = o at orders ⊢
  split_ifs
  · exact pays.collision (ρ := ρ.comp (widen le)) (f := join c S.v) orders (tower.acts le late) invariant (tower.nested le) pos short tower.length
      ⟨small, (len_perm_le (by omega)).trans (by omega)⟩ S.s S.w
  · exact pays.ordered (ρ := ρ.comp (widen le)) (f := join c S.v) orders invariant (tower.nested le) (tower.plain le) (tower.undo le) pos short
      tower.length small S.s S.w

/-- **An inverter for all permutations.** With every oracle for which the given inverter is good at all but a share `ς` of the codes, it
fails less than half of the time. -/
theorem climb (tower : Tower ρ rows u) {μ : Law X} (uniform : ∀ π, μ.map (ρ π) = μ) {usual : Oracle → Prop} {budget ς : ℚ} {chain : List Step}
    (checked : climbs N rows budget chain c b ς) (le : c ≤ N) (late : N ≤ c + u) (pays : b.Pays (ρ.comp (widen le)) good)
    (symmetric : Symmetric ρ le good) (rare : ∀ H, usual H → μ.pr (¬good H ·) ≤ ς) :
    ∃ P R error, P + R ≤ (budget : ℝ) ∧ HasInverter ρ P R error ∧ ∀ H, usual H → μ.ex (error H · ^ 2) ≤ 0.4999 := by
  induction chain generalizing c b ς good with
  | nil => cases checked
  | cons S later ih =>
    simp only [climbs, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨le', pos, short⟩, checked⟩ := checked
    obtain ⟨d0, inverter⟩ := S.pays tower le' late pays symmetric pos short
    generalize S.bill N rows c b = b' at checked d0 inverter
    have mean H (h : usual H) : (μ.ex fun Y => (unif (Perm (Fin (c + S.v)))).pr fun x => ¬good H (ρ (widen le' x) Y)) ≤ ς :=
      (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun x => (congrArg (Law.pr · (¬good H ·)) (uniform (widen le' x))).trans_le (rare H h))
    split_ifs at checked with last
    · generalize c + S.v = n at *
      subst last
      obtain ⟨cheap, likely⟩ := of_decide_eq_true checked
      refine ⟨_, _, _, by exact_mod_cast cheap, (show ρ.comp (widen le') = ρ from MonoidHom.ext fun g => congrArg ρ (widen_self g)) ▸ inverter,
        fun H h => ?_⟩
      have mean := mean H h
      have likely := (Rat.cast_le (K := ℝ)).2 likely
      simp only [widen_self] at mean
      rw [Law.ex_congr _ fun Y => Real.sq_sqrt (add_nonneg (Law.pr_nonneg _ _) d0), Law.ex_add, Law.ex_const]
      push_cast at likely; linarith
    rw [Bool.and_eq_true, decide_eq_true_eq] at checked
    have β0 : (0 : ℝ) < S.β := by exact_mod_cast checked.1
    have small {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ S.β) : √(x + b'.ε) ^ (S.m + 1) ≤ up (root (S.β + b'.ε) ^ (S.m + 1)) :=
      le_trans (by rw [Rat.cast_pow]; gcongr; exact sqrt_le_root (by linarith) (by push_cast; linarith)) (le_up _)
    refine ih (good := fun H Y => ((unif (Perm (Fin (c + S.v)))).pr fun x => ¬good H (ρ (widen le' x) Y)) ≤ S.β) checked.2 le' (by omega)
      ⟨le_trans (by positivity) (small le_rfl β0.le), (inverter.repeated (tower.nested le').outer S.m.succ_pos).mono (by simp) (by simp) fun H Y => ?_⟩
      ⟨fun H Y g hY => le_of_eq_of_le ?_ hY, fun H Y π fixes hY => le_trans (Law.pr_mono _ fun x => mt fun h => ?_) hY⟩ fun H h => ?_
    · unfold errorOn
      split_ifs with hY
      exacts [(min_le_left _ _).trans (small (Law.pr_nonneg _ _) hY), min_le_right _ _]
    · simp only [act_act, ← map_mul]
      exact pr_unif_comp (law_mul_right g) fun x => ¬good H (ρ (widen le' x) Y)
    · rw [act_act, widen_comm le' x fixes, ← act_act]
      exact symmetric.fixed _ _ _ (fun i hi => fixes i (by omega)) h
    · simp only [not_le, Rat.cast_div]
      exact (μ.pr_gt_le (fun _ => Law.pr_nonneg _ _) β0).trans (div_le_div_of_nonneg_right (mean H h) β0.le)

end EkexMemory
