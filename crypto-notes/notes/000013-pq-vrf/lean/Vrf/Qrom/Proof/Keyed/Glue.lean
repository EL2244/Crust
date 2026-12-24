import Vrf.Qrom.Proof.Keyed.Plan
import Vrf.Qrom.Proof.Keyed.Rounds
import Quantum.Lift.Proof.Mixture
import Common.Tools.Law
import Vrf.Qrom.Proof.Keyed.Calls
/-! # From the core claim on trees to the games -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Qrom.Keyed
open Classical Common Quantum MeasureTheory
open scoped ENNReal
variable {K Sec T G α σ : Type} {M : K → Type} {U : T → Type} {RG : G → Type}
variable [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)] (ν : PMF Sec) (test : Option Sec → (x : T) → U x)

theorem under_host (g : (x : G) → σ → PMF (RG x × σ)) (real : Bool) (P : Fam M) (s : Sec) :
    under g (host test real P s) = ans test g real P s := by
  funext x u
  cases x with
  | fwd k a => exact PMF.pure_map _ _
  | inv k b => exact PMF.pure_map _ _
  | test x => exact PMF.pure_map _ _
  | keyed n c =>
    cases real
    · show (lawWith g (_ <$> sample _) _).map _ = _
      rw [lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
    · show (PMF.pure _).map _ = (PMF.pure _).map _
      rw [PMF.pure_map, PMF.pure_map]
  | side x =>
    show (lawWith g (_ <$> call x) _).map _ = _
    rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem still_ans {g : (x : G) → σ → PMF (RG x × σ)} {a : G → Bool} (hg : Still a g) (real : Bool) (P : Fam M) (s : Sec) :
    Still (Call.oracle a) (ans test g real P s) := by
  intro x u hx
  cases x with
  | fwd k a => exact ⟨_, rfl⟩
  | inv k b => exact ⟨_, rfl⟩
  | test x => exact ⟨_, rfl⟩
  | keyed n c => exact absurd hx (by simp [Call.oracle])
  | side x =>
    obtain ⟨r, e⟩ := hg x u.2 hx
    exact ⟨r, by show (g x u.2).map _ = _; rw [e, PMF.pure_map]⟩
theorem reads_value {Q β : Type} {R : Q → Type} [Zero β] {h : (x : Q) → σ → PMF (R x × σ)} {a o : Q → Bool} (hs : Still a h)
    {f : Prog Q R β} {j : ℕ} (u : Reads a o f j) (s : σ) : lawWith h f s = .pure (value h s f, s) := by
  induction f generalizing j with
  | ret a => rfl
  | draw p k ih => exact u.elim
  | ask x k ih =>
    obtain ⟨r, e⟩ := hs x s u.1
    have m : (h x s).support_nonempty.some = (r, s) := by
      have := (h x s).support_nonempty.some_mem
      generalize (h x s).support_nonempty.some = y at this
      rw [e] at this
      exact (PMF.mem_support_pure_iff _ _).1 this
    rw [value, m, lawWith, e, PMF.pure_bind]
    exact ih r (u.2.2 r)
theorem chance_same (E : Env G RG) (real) {p p' : Prog (Call M Sec T G) (Call.Reply U RG) α} (e : Same p p') (V) :
    chance ν test E real p V = chance ν test E real p' V := by
  have this (P s w) : lawWith E.answer (p.serve (host test real P s) []) w = lawWith E.answer (p'.serve (host test real P s) []) w := by
    rw [lawWith_serve, lawWith_serve, e]
  simp only [chance, Env.law, game, lawWith_seq, this]
/-- The chance of an event as a sum. -/
def wt (E : Env G RG) (real : Bool) (p : Prog (Call M Sec T G) (Call.Reply U RG) α) (V : α × Sec × Log M Sec → Prop) : ℝ≥0∞ :=
  ∑' r, E.law (game ν test real p) r * if V r then 1 else 0
theorem chance_eq (E : Env G RG) (real) (p : Prog (Call M Sec T G) (Call.Reply U RG) α) (V) :
    chance ν test E real p V = (wt ν test E real p V).toReal := by
  rw [chance, Core.mass, PMF.toOuterMeasure_apply, wt]
  exact congrArg _ (tsum_congr fun r => by by_cases h : V r <;> simp [Set.indicator, h])
theorem wt_le_one (E : Env G RG) (real) (p : Prog (Call M Sec T G) (Call.Reply U RG) α) (V) : wt ν test E real p V ≤ 1 :=
  (ENNReal.tsum_le_tsum fun r => mul_le_of_le_one_right' (by split <;> simp)).trans (PMF.tsum_coe _).le
theorem wt_ne_top (E : Env G RG) (real) (p : Prog (Call M Sec T G) (Call.Reply U RG) α) (V) : wt ν test E real p V ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (wt_le_one ..)
theorem wt_still (E : Env G RG) {a} (hE : Still a E.answer) (real) (A : Attacker Unit (Call M Sec T G) (Call.Reply U RG) α)
    {q d h} (hA : A.Meets Call.counted (Reads (Call.oracle a) Call.counted · 1) q d h) (V) :
    wt ν test E real (A.shadow ()) V = ∑' w, E.start w * ∑' s, ν s * ∑' P, unif (Fam M) P *
      run test E.answer V real P s (A.tree ()) A.start ([], w) := by
  rw [wt, Lifting.mean_law]
  refine tsum_congr fun w => congrArg _ ?_
  show Common.mean (lawWith _ (sample ν >>= _) w) _ = _
  rw [mean_lawWith_sample_seq]
  refine tsum_congr fun s => congrArg _ ?_
  show Common.mean (lawWith _ (sample _ >>= _) w) _ = _
  rw [mean_lawWith_sample_seq]
  refine tsum_congr fun P => congrArg _ ?_
  show Common.mean (lawWith _ (Prog.serve _ _ _ >>= _) w) _ = _
  rw [mean_lawWith_seq, mean_lawWith_serve, under_host]
  simp only [mean_lawWith_pure]
  exact mean_eq_form _ _ _ (hA.2 ()) (fun f s u => reads_value (still_ans test hE real P _) u s) hA.1 _

theorem best {x y A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ t, 0 < t → x ≤ y + (A * t + B / t)) : x ≤ y + 2 * √(A * B) := by
  rcases hA.eq_or_lt with rfl | hA
  · refine le_of_forall_pos_le_add fun e he => (h ((B + 1) / e) (by positivity)).trans ?_
    have : B / ((B + 1) / e) ≤ e := by
      rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    simp only [zero_mul, Real.sqrt_zero]; linarith
  rcases hB.eq_or_lt with rfl | hB
  · refine le_of_forall_pos_le_add fun e he => (h (e / A) (by positivity)).trans ?_
    rw [mul_div_cancel₀ _ hA.ne']; simp
  have a := Real.sqrt_pos.2 hA; have b := Real.sqrt_pos.2 hB
  refine (h (√B / √A) (by positivity)).trans (le_of_eq ?_)
  rw [Real.sqrt_mul hA.le]
  have ea := Real.mul_self_sqrt hA.le; have eb := Real.mul_self_sqrt hB.le
  generalize √A = u at *; generalize √B = v at *
  subst ea eb; field_simp; ring

theorem one_side (H : Core) (E : Env G RG) {a} (tab : Tabled E a) (A : Attacker Unit (Call M Sec T G) (Call.Reply U RG) α)
    {q d h b Q : ℕ} {ε η : ℝ} (hε : 0 ≤ ε) (hη : ∀ x, Core.mass ν {s | test (some s) x ≠ test none x} ≤ η)
    (hA : A.Meets Call.counted (Reads (Call.oracle a) Call.counted · 1) q d h) (hb : Law.Calls Call.batch (A.tree ()).skel b) (V) :
    chance ν test E false (A.shadow ()) (fun r => V r ∧ ¬ Bad ν Q ε r.2.1 r.2.2) ≤ chance ν test E true (A.shadow ()) V +
      (2 * √(max (2 * ε) η * q * d) + √(8 * ε * q * b) + max (2 * ε) η * h + 2 * Q * ε) := by
  obtain ⟨X⟩ := tab
  set μ := max (2 * ε) η
  have μ0 : 0 ≤ μ := le_trans (by linarith) (le_max_left _ _)
  have key (t₁ t₂ : ℝ) (h₁ : 0 < t₁) (h₂ : 0 < t₂) :
      chance ν test E false (A.shadow ()) (fun r => V r ∧ ¬ Bad ν Q ε r.2.1 r.2.2) ≤ chance ν test E true (A.shadow ()) V +
        (d * t₁ + b * t₂ + q * (4 * μ * (1 / (4 * t₁)) + 8 * ε * (1 / (4 * t₂))) + h * μ + Q * (2 * ε)) := by
    set c : ℝ := d * t₁ + b * t₂ + q * (4 * μ * (1 / (4 * t₁)) + 8 * ε * (1 / (4 * t₂))) + h * μ + Q * (2 * ε)
    have c0 : 0 ≤ c := by positivity
    have ec : (d * .ofReal t₁ + b * .ofReal t₂ + q * (4 * .ofReal μ * .ofReal (1 / (4 * t₁)) + 8 * .ofReal ε * .ofReal (1 / (4 * t₂))) +
        h * .ofReal μ + Q * (2 * .ofReal ε) : ℝ≥0∞) = .ofReal c := by
      simp (disch := positivity) only [c, ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    have part (ω : X.Ω) : wt ν test (X.part ω) false (A.shadow ()) (fun r => V r ∧ ¬ Bad ν Q ε r.2.1 r.2.2) ≤
        wt ν test (X.part ω) true (A.shadow ()) V + .ofReal c := by
      rw [wt_still ν test _ (X.still ω) _ A hA, wt_still ν test _ (X.still ω) _ A hA]
      refine (ENNReal.tsum_le_tsum fun w => mul_le_mul_right (H K Sec T G α _ M U RG A.S ν test (X.part ω).answer a (A.tree ())
        A.start w q d h b Q ε t₁ t₂ (.ofReal μ) V (X.still ω) hε h₁ h₂ ?_ (fun x => ?_) (hA.2 ()) hb) _).trans (le_of_eq ?_)
      · rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
      · rw [← ENNReal.ofReal_toReal (a := ν.toOuterMeasure _) (ne_top_of_le_ne_top ENNReal.one_ne_top (by
          rw [← (ν.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)]
          exact ν.toOuterMeasure.mono (Set.subset_univ _)))]
        exact ENNReal.ofReal_le_ofReal ((hη x).trans (le_max_right _ _))
      · rw [ec]
        simp only [hA.1, ENNReal.ofReal_one, mul_one, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have whole : wt ν test E false (A.shadow ()) (fun r => V r ∧ ¬ Bad ν Q ε r.2.1 r.2.2) ≤
        wt ν test E true (A.shadow ()) V + .ofReal c := by
      rw [wt, wt, X.mean, X.mean]
      refine (lintegral_mono part).trans (le_of_eq ?_)
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]; rfl
    rw [chance_eq, chance_eq, ← ENNReal.toReal_ofReal c0, ← ENNReal.toReal_add (wt_ne_top _ _ _ _ _ _) ENNReal.ofReal_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨wt_ne_top _ _ _ _ _ _, ENNReal.ofReal_ne_top⟩) whole
  generalize chance ν test E false (A.shadow ()) _ = x at key ⊢
  generalize chance ν test E true (A.shadow ()) V = y at key ⊢
  have s2 (t₁ : ℝ) (h₁ : 0 < t₁) : x ≤ (y + (d * t₁ + μ * q / t₁) + μ * h + 2 * Q * ε) + 2 * √(b * (2 * ε * q)) :=
    best (by positivity) (by positivity) fun t₂ h₂ => (key t₁ t₂ h₁ h₂).trans (le_of_eq (by field_simp; ring))
  have s1 : x ≤ (y + μ * h + 2 * Q * ε + 2 * √(b * (2 * ε * q))) + 2 * √(d * (μ * q)) :=
    best (by positivity) (by positivity) fun t₁ h₁ => (s2 t₁ h₁).trans (le_of_eq (by ring))
  have e1 : √(8 * ε * q * b) = 2 * √(b * (2 * ε * q)) := by
    rw [show 8 * ε * q * b = 2 ^ 2 * (b * (2 * ε * q)) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e1, show μ * q * d = d * (μ * q) by ring]
  linarith
theorem chance_split (E : Env G RG) (real) (p : Prog (Call M Sec T G) (Call.Reply U RG) α) (V B : _ → Prop) :
    chance ν test E real p V ≤ chance ν test E real p (fun r => V r ∧ ¬ B r) + chance ν test E real p B := by
  rw [chance_eq, chance_eq, chance_eq, ← ENNReal.toReal_add (wt_ne_top _ _ _ _ _ _) (wt_ne_top _ _ _ _ _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨wt_ne_top _ _ _ _ _ _, wt_ne_top _ _ _ _ _ _⟩) ?_
  rw [wt, wt, wt, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun r => by by_cases a : V r <;> by_cases b : B r <;> simp [a, b]
theorem chance_not (E : Env G RG) (real) (p : Prog (Call M Sec T G) (Call.Reply U RG) α) (V : _ → Prop) :
    chance ν test E real p V + chance ν test E real p (fun r => ¬ V r) = 1 := by
  rw [chance_eq, chance_eq, ← ENNReal.toReal_add (wt_ne_top _ _ _ _ _ _) (wt_ne_top _ _ _ _ _ _), wt, wt, ← ENNReal.tsum_add,
    ← ENNReal.toReal_one, ← (E.law (game ν test real p)).tsum_coe]
  exact congrArg _ (tsum_congr fun r => by by_cases a : V r <;> simp [a])
theorem played_of_core (H : Core) : InGames := by
  refine (fun h => ⟨h, rounds_of_split h⟩) ?_
  intro K Sec T G α M U RG _ _ _ ν test E a p q d h b Q ε η V tab hε hη hp hb
  have : Nonempty α := ⟨(E.law (game ν test true p)).support_nonempty.some.1⟩
  obtain ⟨A, hA, hb, e⟩ := hp.withCalls (fun x => (ans test E.answer false 1 ν.support_nonempty.some x
    ([], E.start.support_nonempty.some)).support_nonempty.some.1) hb
  simp only [chance_same ν test E _ e]
  have p1 := one_side (Q := Q) ν test H E tab A hε hη hA hb V
  have p2 := one_side (Q := Q) ν test H E tab A hε hη hA hb fun r => ¬ V r
  have s1 := chance_split ν test E false (A.shadow ()) V fun r => Bad ν Q ε r.2.1 r.2.2
  have s2 := chance_split ν test E false (A.shadow ()) (fun r => ¬ V r) fun r => Bad ν Q ε r.2.1 r.2.2
  have n1 := chance_not ν test E false (A.shadow ()) V
  have n2 := chance_not ν test E true (A.shadow ()) V
  rw [abs_le]; constructor <;> linarith
theorem within_of_played {bound} (H : Played bound) : Within bound := by
  intro K Sec T G α M U RG _ _ _ ν test E a A q d h b Q ε η V tab hε hη hA hb
  refine H K Sec T G α M U RG ν test E a _ q d h b Q ε η V tab hε hη ⟨A, ⟨hA.1, fun i => (hA.2 i).mono
    (fun _ u => .of_plain u fun _ => id) le_rfl le_rfl le_rfl⟩, fun _ _ _ => rfl⟩ (calls_shadow_skel (hA.2 ()) (fun f u => ?_) hb _)
  cases f with
  | ret => trivial
  | draw => exact u.elim
  | ask x k =>
    have : Call.batch x = false := by cases x <;> simp_all [Call.batch, Call.oracle, Law.Plain]
    refine ⟨by simp [this], fun r => ?_⟩
    have := u.2.2 r
    cases e : k r with
    | ret => trivial
    | draw => rw [e] at this; exact this.elim
    | ask => rw [e] at this; exact absurd this.2.1 (by simp)
end Vrf.Qrom.Keyed
