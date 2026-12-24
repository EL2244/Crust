import Vrf.Qrom.Proof.KeyedSearch.Batch
import Vrf.Qrom.Proof.Keyed.Glue
/-! # From the claim on trees to the games -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Qrom.Keyed.Root
open Classical Common Quantum MeasureTheory Filter Topology
open scoped ENNReal
variable {K Sec T G α σ : Type} {M : K → Type} {U : T → Type} {RG : G → Type}
variable [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)] (ν : PMF Sec) (B : Probes M Sec U)

/-- The best weights. -/
theorem best_root {x y A C d c : ℝ} (hy : 0 ≤ y) (hA : 0 ≤ A) (hC : 0 ≤ C) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (h : ∀ a b, 0 < a → 0 < b → x ≤ (1 + d * a + c * b) * (y + A / a + C / b)) : x ≤ (√y + √(A * d) + √(C * c)) ^ 2 := by
  have near (e : ℝ) (he : 0 < e) : x ≤ (√(y + e) + √(A + e) * √(d + e) + √(C + e) * √(c + e)) ^ 2 := by
    have p1 := Real.sqrt_pos.2 (show 0 < y + e by linarith); have p2 := Real.sqrt_pos.2 (show 0 < A + e by linarith)
    have p3 := Real.sqrt_pos.2 (show 0 < d + e by linarith); have p4 := Real.sqrt_pos.2 (show 0 < C + e by linarith)
    have p5 := Real.sqrt_pos.2 (show 0 < c + e by linarith)
    have q1 := Real.sq_sqrt (show 0 ≤ y + e by linarith); have q2 := Real.sq_sqrt (show 0 ≤ A + e by linarith)
    have q3 := Real.sq_sqrt (show 0 ≤ d + e by linarith); have q4 := Real.sq_sqrt (show 0 ≤ C + e by linarith)
    have q5 := Real.sq_sqrt (show 0 ≤ c + e by linarith)
    generalize √(y + e) = u, √(A + e) = v, √(d + e) = r, √(C + e) = w, √(c + e) = t at *
    refine (h (v / (r * u)) (w / (t * u)) (by positivity) (by positivity)).trans ?_
    calc _ ≤ (1 + r ^ 2 * (v / (r * u)) + t ^ 2 * (w / (t * u))) * (u ^ 2 + v ^ 2 / (v / (r * u)) + w ^ 2 / (w / (t * u))) := by
          gcongr <;> linarith
      _ = _ := by field_simp
  have lim : Tendsto (fun e : ℝ => (√(y + e) + √(A + e) * √(d + e) + √(C + e) * √(c + e)) ^ 2) (𝓝[>] 0)
      (𝓝 ((√(y + 0) + √(A + 0) * √(d + 0) + √(C + 0) * √(c + 0)) ^ 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
  rw [Real.sqrt_mul hA, Real.sqrt_mul hC]
  simpa only [add_zero] using ge_of_tendsto lim (eventually_nhdsWithin_of_forall near)
abbrev End (M : K → Type) (Sec α : Type) := (α × Sec × Log M Sec) × ∀ k, Equiv.Perm (M k)
def wt' (E : Env G RG) (real : Bool) (p : Prog (Call M Sec T G) (Call.Reply U RG) α) (V : End M Sec α → Prop) : ℝ≥0∞ :=
  ∑' r, E.law (B.game ν real p) r * if V r then 1 else 0
theorem chance_eq' (E : Env G RG) (real) (p : Prog (Call M Sec T G) (Call.Reply U RG) α) (V) :
    B.chance ν E real p V = (wt' ν B E real p V).toReal := by
  rw [Probes.chance, Core.mass, PMF.toOuterMeasure_apply, wt']
  exact congrArg _ (tsum_congr fun r => by by_cases h : V r <;> simp [Set.indicator, h])
theorem wt_ne_top' (E : Env G RG) (real) (p : Prog (Call M Sec T G) (Call.Reply U RG) α) (V) : wt' ν B E real p V ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.tsum_le_tsum fun r => mul_le_of_le_one_right' (by split <;> simp)).trans (PMF.tsum_coe _).le)
theorem under_probes (g : (x : G) → σ → PMF (RG x × σ)) (real : Bool) (P : Fam M) (s : Sec) :
    under g (fun x l => host (B.at P l) real P s x l) = if real then yes B g P s else ans (no B) g false P s := by
  funext x u
  refine (congrFun₂ (under_host (B.at P u.1) g real P s) x u).trans ?_
  cases real
  · cases x <;> rfl
  · rfl
theorem wt_still' (E : Env G RG) {a} (hE : Still a E.answer) (real) (A : Attacker Unit (Call M Sec T G) (Call.Reply U RG) α)
    {j q d h} (hA : A.Meets Call.counted (Reads (Call.oracle a) Call.counted · j) q d h) (V) :
    wt' ν B E real (A.shadow ()) V = ∑' w, E.start w * on ν (fun _ _ => True) fun s P =>
      if real then real' B E.answer (fun r => V (r, P)) (A.tree ()) s P A.start ([], w)
      else run (no B) E.answer (fun r => V (r, P)) false P s (A.tree ()) A.start ([], w) := by
  rw [wt', Lifting.mean_law]
  simp only [on, ind_true, one_mul]
  refine tsum_congr fun w => congrArg _ ?_
  show Common.mean (lawWith _ (sample ν >>= _) w) _ = _
  rw [mean_lawWith_sample_seq]
  refine tsum_congr fun s => congrArg _ ?_
  show Common.mean (lawWith _ (sample _ >>= _) w) _ = _
  rw [mean_lawWith_sample_seq]
  refine tsum_congr fun P => congrArg _ ?_
  show Common.mean (lawWith _ (Prog.serve _ _ _ >>= _) w) _ = _
  rw [mean_lawWith_seq, mean_lawWith_serve, under_probes]
  simp only [mean_lawWith_pure]
  cases real
  · exact mean_eq_form _ _ _ (hA.2 ()) (fun f s u => reads_value (still_ans _ hE false P _) u s) hA.1 _
  · exact mean_eq_form _ _ _ (hA.2 ()) (fun f s u => reads_value (fun x u hx => still_ans _ hE true P _ x u hx) u s) hA.1 _
theorem search_lin (E : Env G RG) {o : G → Bool} (p : Prog (Call M Sec T G) (Call.Reply U RG) α) {j q d h b : ℕ} (Q : ℕ) {ε : ℝ} (η : ℝ)
    (V : α × Sec × Log M Sec → Prop) (tab : Tabled E o) (hε : 0 ≤ ε) (hp : Counted (Call.oracle o) Call.counted j q d h p)
    (hb : Law.Calls Call.batch p b) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    let μ := max (2 * ε) η + B.chance ν E false p fun r => B.Spoilt ν η r.2 r.1.2.2
    B.chance ν E true p (V ·.1) ≤ (1 + d * a + b * c) *
      (B.chance ν E false p (fun r => V r.1 ∨ Bad ν Q ε r.1.2.1 r.1.2.2) + μ * h + 2 * Q * ε + 4 * (μ * (j * q)) / a + 8 * ε * (j * q) / c) := by
  obtain ⟨X⟩ := tab
  have : Nonempty α := ⟨(E.law (B.game ν true p)).support_nonempty.some.1.1⟩
  obtain ⟨A, hA, hb, e⟩ := hp.withCalls (fun x => (ans (no B) E.answer false 1 ν.support_nonempty.some x
    ([], E.start.support_nonempty.some)).support_nonempty.some.1) hb
  have same (real W) : B.chance ν E real p W = B.chance ν E real (A.shadow ()) W := by
    have this (P s w) : lawWith E.answer (p.serve (fun x l => host (B.at P l) real P s x l) []) w =
        lawWith E.answer ((A.shadow ()).serve (fun x l => host (B.at P l) real P s x l) []) w := by rw [lawWith_serve, lawWith_serve, e]
    simp only [Probes.chance, Env.law, Probes.game, lawWith_seq, this]
  simp only [same, chance_eq']
  set m := max (2 * ε) η
  have m0 : 0 ≤ m := le_trans (by linarith) (le_max_left _ _)
  set y := wt' ν B E false (A.shadow ()) fun r => V r.1 ∨ Bad ν Q ε r.1.2.1 r.1.2.2
  set z := wt' ν B E false (A.shadow ()) fun r => B.Spoilt ν η r.2 r.1.2.2
  have y0 : 0 ≤ y.toReal := ENNReal.toReal_nonneg
  have z0 : 0 ≤ z.toReal := ENNReal.toReal_nonneg
  let w : ℝ≥0∞ := wgt (.ofReal a) (.ofReal c) d b
  let k₁ : ℝ≥0∞ := (j * q : ℕ) * (4 * .ofReal m * (.ofReal a)⁻¹ + 8 * .ofReal ε * (.ofReal c)⁻¹) + h * .ofReal m + Q * (2 * .ofReal ε)
  let k₂ : ℝ≥0∞ := (j * q : ℕ) * (4 * (.ofReal a)⁻¹) + h
  have part (ω : X.Ω) : wt' ν B (X.part ω) true (A.shadow ()) (V ·.1) ≤ w * (wt' ν B (X.part ω) false (A.shadow ())
      (fun r => V r.1 ∨ Bad ν Q ε r.1.2.1 r.1.2.2) + k₁ + k₂ * wt' ν B (X.part ω) false (A.shadow ()) fun r => B.Spoilt ν η r.2 r.1.2.2) := by
    rw [wt_still' ν B _ (X.still ω) _ A hA, wt_still' ν B _ (X.still ω) _ A hA, wt_still' ν B _ (X.still ω) _ A hA]
    have := Common.mean_mono (X.part ω).start fun u _ => claim' (ν := ν) (B := B) (X := ⟨o, Q, ε, .ofReal m, _, _, _, _, by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _),
        by simp, tilt one_pos, tilt one_pos⟩) (V := V) (g := (X.part ω).answer) (η := η) (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      (ENNReal.ofReal_pos.2 ha).ne' (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (A.tree ()) q d h b [] u []
      (fun _ => A.start) ⟨hA.2 (), hb⟩ ⟨Nat.zero_le _, fun _ => zero_le, fun _ => zero_le⟩ fun _ _ => nofun
    simp only [Common.mean_mul, Common.mean_add, Common.mean_const, err', rate', pot, spread, infl, due, tot, planted, List.map_nil,
      show New ([] : Log M Sec) = fun _ _ => True from funext₂ fun _ _ => eq_true List.nodup_nil,
      sub_self, nm_zero, mul_zero, Finset.sum_const_zero, add_zero, List.sum_nil, List.length_nil, Nat.sub_zero, late,
      show nm A.start = 1 by simp [nm, hA.1], mul_one] at this
    exact this
  have whole : wt' ν B E true (A.shadow ()) (V ·.1) ≤ w * (y + k₁ + k₂ * z) := by
    have comb (E' : Env G RG) (V₁ V₂) : w * (wt' ν B E' false (A.shadow ()) V₁ + k₁ + k₂ * wt' ν B E' false (A.shadow ()) V₂) =
        ∑' r, E'.law (B.game ν false (A.shadow ())) r * (w * ((if V₁ r then 1 else 0) + k₁ + k₂ * if V₂ r then 1 else 0)) := by
      show _ = Common.mean _ _
      rw [Common.mean_mul, Common.mean_add, Common.mean_add, Common.mean_mul, Common.mean_const]; rfl
    rw [comb, wt', X.mean, X.mean]
    exact lintegral_mono fun ω => (part ω).trans_eq (comb ..)
  have fin : w * (y + k₁ + k₂ * z) = .ofReal ((1 + d * a + b * c) * (y.toReal + (m + z.toReal) * h + 2 * Q * ε +
      4 * ((m + z.toReal) * (j * q)) / a + 8 * ε * (j * q) / c)) := by
    have ey : y = .ofReal y.toReal := (ENNReal.ofReal_toReal (wt_ne_top' ν B _ _ _ _)).symm
    have ez : z = .ofReal z.toReal := (ENNReal.ofReal_toReal (wt_ne_top' ν B _ _ _ _)).symm
    generalize y.toReal = y', z.toReal = z' at *
    simp only [ey, ez, w, k₁, k₂, wgt, ← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hc,
      div_eq_mul_inv]
    simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
    push_cast; ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (whole.trans_eq fin)
theorem two_root (x d : ℝ) : 2 * √(x * d) = √(4 * x * d) := by
  rw [show 4 * x * d = 2 ^ 2 * (x * d) by ring, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
theorem search : Search := by
  intro K Sec T G α M U RG _ _ _ ν B E o p j q d h b Q ε η V tab hε hp hb μ
  have m0 : 0 ≤ μ := add_nonneg (le_trans (by linarith) (le_max_left _ _)) (mass_nonneg' ..)
  have y0 : 0 ≤ B.chance ν E false p fun r => V r.1 ∨ Bad ν Q ε r.1.2.1 r.1.2.2 := mass_nonneg' ..
  rw [two_root]
  exact best_root (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) fun a c ha hc =>
    search_lin ν B E p Q η V tab hε hp hb ha hc
end Vrf.Qrom.Keyed.Root
