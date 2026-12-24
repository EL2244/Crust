import Vrf.Hash.Delay.Main
/-! # Witnesses and controls: the terms hδ and ε are needed. `Pins` has the term in quantum queries. -/
noncomputable section
namespace Vrf.Hash.Delay.Witness
open Classical Common Quantum.Textbook Function
/-- One secret bit, and tips at the point f of it. -/
def one {X : Type} (κ : Type) (f : Bool → X) (good : Prop) : Family X Unit κ Bool :=
  ⟨fun _ => False, fun _ => 0, fun _ => .univ, fun _ v => f (v ()), ∅, fun _ => good⟩
/-- Compares the answers to two calls. -/
def same {X κ : Type} (a b : Call X Unit κ) : Program (Call X Unit κ) Bool Prop := .ask a fun y => .ask b fun y' => .ret (y = y')
/-- A point that holds no secret is found by one ask, so δ is 1, and the games differ by 1/2. -/
def NeedsHidden : Prop := let F := one Unit (fun _ => ()) True; let p := same (.ask ()) (.tip ())
  F.Ok 0 1 ∧ (∀ δ < 1, ¬ F.Ok 0 δ) ∧ Law.Calls Call.asks p 1 ∧ pr (F.real p) (·.1) = 1 ∧ pr (F.ideal p) (·.1) = 1 / 2
/-- Two tips at one point differ in the ideal game alone, with no ask. -/
def NeedsApart : Prop := let F := one Bool (fun _ => ()) False; let p := same (.tip true) (.tip false)
  F.Ok 1 0 ∧ Law.Calls Call.asks p 0 ∧ pr (F.real p) (·.1) = 1 ∧ pr (F.ideal p) (·.1) = 1 / 2
/-- A point that holds the secret bit is hidden at 1/2. Once the bit is shown, the ideal oracle gives the tip there.
No program guesses it unless it is shown. -/
def Programs : Prop := let F := one Unit id True
  F.Ok 0 (1 / 2) ∧ pr (F.ideal (.ask (.show ()) fun s => same (.ask s) (.tip ()))) (·.1) = 1 ∧
    pr (F.ideal (call (.show ()))) (fun r => r.1 = r.2.2 ()) = 1 ∧
    ∀ p, pr (F.ideal p) (fun r => () ∉ r.2.1 ∧ r.1 = r.2.2 ()) ≤ 1 / 2
/-- A shown value gives away the hashes of it, and not the values under it. -/
def Closure : Prop := let F : Family Bool Bool Empty Bool := ⟨(· = true), Bool.toNat, fun _ => {false},
    fun _ v => v false, ∅, fun _ => True⟩
  F.Known {false} true ∧ ¬ F.Known {true} false

variable {X κ α : Type} {f : Bool → X} {good : Prop}
theorem known_one {S} : (one κ f good).Known S () ↔ () ∈ S :=
  ⟨fun h => by cases h with | pub a => exact a.elim | shown a => exact a | hash a _ => exact a.elim, .shown⟩
theorem open_one {S n} : (one κ f good).Open S n ↔ () ∈ S := ⟨fun h => known_one.1 (h _ trivial), fun h _ _ => .shown h⟩
theorem ok_one {ε δ : ℝ} (h0 : 0 ≤ δ) (a : good → Subsingleton κ) (r : (one κ f good).Rare ε) (h : good → Spread f δ) :
    (one κ f good).Ok ε δ where
  nonneg := h0
  reads _ _ _ h := congrArg f (h () trivial)
  below _ h := h.elim
  apart := fun | _, .inr _, .inr _, g, _, _, _ => congrArg _ ((a g).elim ..)
  rare := r
  hidden S w x := by
    by_cases g : good
    · exact le_trans (pr_mono _ fun u ⟨_, _, _, no, e⟩ => ⟨(), fun k => no fun _ _ => k, e⟩)
        ((pr_guess_of (h g) ((one κ f good).Known S) w (fun u : Unit => u) x).trans (by simp))
    · exact (pr_none _ fun _ a => g a.1).trans_le h0
theorem pr_le_one (p : PMF α) (E) : pr p E ≤ 1 := pr_le_of_mean zero_le_one (by simpa using mean_ind_le_one p E)
theorem pr_all (p : PMF α) {E : α → Prop} (h : ∀ a, E a) : pr p E = 1 := by simp [pr_mean, ind_pos (h _), mean_const]
theorem pr_real (p : Program (Call X Unit κ) Bool Prop) (h : ∀ g v, fixed ((one κ f good).table g v) p = .pure True) {ε δ}
    (ok : (one κ f good).Ok ε δ) : pr ((one κ f good).real p) (·.1) = 1 := by
  have := ties _ _ _ _ _ ε δ ok _ p (pure True) (fun _ s => s) (fun _ _ _ => (if_neg id).symm) fun g => by
    simp only [h, PMF.bind_const]; rfl
  rw [← show _ = pr _ (fun r : Family.End Unit Bool Prop => r.1) from pr_map _ Prod.fst id, ← this]
  simp [random, lazy_pure, pr_mean, mean_pure, ind_pos]
theorem half {Z : Type} {z z' : Z} (h : z' ≠ z) : mean (lazy (fun _ => unif Bool)
    (.ask z fun y => .ask z' fun y' => .ret (y = y', (∅ : Set Unit)) : Program Z Bool _) fun _ => none)
      (fun r => Common.ind r.1) = 1 / 2 := by
  rw [lazy_ask_none _ rfl, mean_bind, ← mean_const (unif Bool) (1 / 2)]
  refine mean_congr _ fun y _ => ?_
  rw [lazy_ask_none _ (update_of_ne h ..), mean_bind]
  simp only [lazy_ret, mean_pure, eq_comm (a := y), mean_ind_eq, unif_apply]; simp
theorem read_closed (w x) : (one κ f good).read w ∅ x = call (.inl x) := dif_neg fun ⟨_, _, a, _⟩ => open_one.1 a
theorem needsHidden : NeedsHidden := by
  have ok : (one Unit (fun _ => ()) True).Ok 0 1 := ok_one zero_le_one (fun _ => inferInstance) (pr_none _ fun _ a => a trivial).le
    fun _ _ => pr_le_one ..
  refine ⟨ok, fun δ l h => l.not_ge ((pr_all _ fun _ => ⟨trivial, .inr (), trivial, fun a => open_one.1 a, rfl⟩).symm.trans_le
    (h.hidden ∅ (fun _ => true) ())), ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, pr_real _ (fun _ _ => congrArg _ (eq_true rfl)) ok, ?_⟩
  rw [pr_mean, mean_ideal]
  simp only [same, Prog.serve, Family.delayed, read_closed]
  exact (congrArg ENNReal.toReal ((mean_congr _ fun _ _ => half (by simp)).trans (mean_const ..))).trans (by simp)
theorem needsApart : NeedsApart := by
  have ok : (one Bool (fun _ => ()) False).Ok 1 0 := ok_one le_rfl False.elim (pr_le_one ..) False.elim
  refine ⟨ok, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, pr_real _ (fun _ _ => congrArg _ (eq_true rfl)) ok, ?_⟩
  rw [pr_mean, mean_ideal]
  exact (congrArg ENNReal.toReal ((mean_congr _ fun _ _ => half (by simp)).trans (mean_const ..))).trans (by simp)
theorem spread_bit : Spread (id : Bool → Bool) (1 / 2) := fun b => by simp [pr_mean, mean_ind_eq]
theorem programs : Programs := by
  have ok : (one Unit id True).Ok 0 (1 / 2) := ok_one (by norm_num) (fun _ => inferInstance) (pr_none _ fun _ a => a trivial).le
    fun _ => spread_bit
  refine ⟨ok, ?_, ?_, fun p => unseen _ _ _ _ _ _ _ ok _ p _ _ fun a S w => ?_⟩
  · have r (w : Unit → Bool) : (one Unit id True).read w (insert () ∅) (w ()) = call (.inr ()) := by
      have c : ∃ n, (one Unit id True).Live n ∧ (one Unit id True).Open (insert () ∅) n ∧ (one Unit id True).point n w = w () :=
        ⟨.inr (), trivial, open_one.2 (.inl rfl), rfl⟩
      rw [Family.read, dif_pos c]
      have := c.choose_spec.1
      generalize c.choose = n at this
      cases n; exacts [this.elim, rfl]
    rw [pr_mean, mean_ideal, (mean_congr _ fun w _ => ?_).trans (mean_const _ 1), ENNReal.toReal_one]
    show mean (lazy _ (Prog.bind (_ <$> (one Unit id True).read w _ _) _) _) _ = _
    rw [r]
    show mean (lazy _ (.ask _ fun _ => .ask _ _) _) _ = _
    rw [lazy_ask_none _ rfl, mean_bind, ← mean_const (unif Bool) 1]
    exact mean_congr _ fun y _ => by rw [lazy_ask_some _ Hop.Moment.upd_self]; exact (mean_pure ..).trans (ind_pos rfl)
  · rw [pr_mean, mean_ideal, (mean_congr _ fun w _ => ?_).trans (mean_const _ 1), ENNReal.toReal_one]
    exact (mean_pure ..).trans (ind_pos rfl)
  · exact le_trans (pr_mono _ fun u x => ⟨(), fun k => x.1 (known_one.1 k), x.2.symm⟩)
      ((pr_guess_of spread_bit ((one Unit id True).Known S) w (fun u : Unit => u) a).trans (by simp))
theorem closure : Closure :=
  ⟨.hash rfl fun _ a => .shown a, fun h => by cases h with | pub a => exact a | shown a => cases a | hash a _ => cases a⟩
theorem witnesses : NeedsHidden ∧ NeedsApart ∧ Programs ∧ Closure := ⟨needsHidden, needsApart, programs, closure⟩
end Vrf.Hash.Delay.Witness
