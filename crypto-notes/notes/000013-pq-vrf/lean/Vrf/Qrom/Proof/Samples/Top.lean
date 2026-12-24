import Vrf.Qrom.Proof.Samples.Plan
import Vrf.Qrom.Proof.Samples.Counts
import Quantum.Proof.Side
import Quantum.Lift.Proof.Mixture
import Quantum.Lift.Proof.Layers
/-! # Samples: from the inequality between quadratic forms to the chances -/
noncomputable section
namespace Vrf.Qrom.Samples
open Classical Common Quantum Finset MeasureTheory Function
open scoped ENNReal
variable {I G X Y α β γ σ : Type} {RG : G → Type} {η η' : ℝ}

/-! ## The true oracle is a table of independent samples -/
section Table
variable [Fintype X] [Fintype Y] (ν : PMF Y)
theorem sum_redraw (x : X) (F : (X → Y) → ℝ≥0∞) :
    ∑ O, iid X ν O * F O = ∑ v, ν v * ∑ O, iid X ν O * F (update O x v) := by
  let e : Y × (X → Y) → Y × (X → Y) := fun y => (y.2 x, update y.2 x y.1)
  have he : Involutive e := fun y => by simp [e]
  have w (v : Y) (O : X → Y) : ν v * iid X ν O = ν (O x) * iid X ν (update O x v) := by
    simp only [iid, PMF.ofFintype_apply]
    rw [← mul_prod_erase univ _ (mem_univ x), ← mul_prod_erase univ (fun j => ν (update O x v j)) (mem_univ x), update_self,
      mul_left_comm]
    congr 2
    exact prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  have one : ∑ v, ν v = 1 := (tsum_fintype _).symm.trans ν.tsum_coe
  calc _ = ∑ y : Y × (X → Y), ν y.1 * iid X ν y.2 * F y.2 := by
        simp only [Fintype.sum_prod_type, mul_assoc, ← mul_sum, ← sum_mul, one, one_mul]
    _ = ∑ y : Y × (X → Y), ν y.1 * iid X ν y.2 * F (update y.2 x y.1) :=
        (Fintype.sum_bijective e he.bijective _ _ fun y => by rw [w]).symm
    _ = _ := by simp only [Fintype.sum_prod_type, mul_assoc, ← mul_sum]
variable (h : (x : G) → σ → PMF (RG x × σ)) (φ : α × σ → ℝ≥0∞)
theorem mean_table (p : Prog (G ⊕ X) (Both RG X Y) α) (T : X → Option Y) (u : σ) :
    mean h (low (fun _ => ν) p T) u φ = ∑ O, iid X ν O * mean h (fixSide (fun x => (T x).getD (O x)) p) u φ := by
  induction p generalizing T u with
  | ret a => simp only [low_ret, fixSide, mean_ret, ← sum_mul]; rw [(tsum_fintype _).symm.trans (iid X ν).tsum_coe, one_mul]
  | draw p k ih =>
    simp only [low_draw, fixSide, mean_draw, ih, mul_sum, ← ENNReal.tsum_mul_left]
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    simp only [mul_left_comm]
  | ask x k ih =>
    rcases x with x | z
    · simp only [low_left, fixSide, mean_ask, ih, mul_sum, ← ENNReal.tsum_mul_left]
      rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      simp only [mul_left_comm]
    · cases e : T z with
      | some v => simp only [low_some _ k e, fixSide, e, ih, Option.getD_some]
      | none =>
        rw [low_none _ k e, mean_draw, sum_redraw ν z, tsum_fintype]
        refine sum_congr rfl fun v _ => congrArg _ ((ih v _ u).trans (sum_congr rfl fun O _ => ?_))
        have : (fun x => (update T z (some v) x).getD (O x)) = fun x => (T x).getD (update O z v x) := by
          funext y
          by_cases w : y = z
          · subst w; simp [e]
          · simp [update_of_ne w]
        simp only [this, fixSide, e, update_self, Option.getD_none]
theorem mean_aside (p : Prog (G ⊕ X) (Both RG X Y) α) (u : σ) :
    mean h (aside (fun _ => ν) p) u φ = ∑ O, iid X ν O * mean h (fixSide O p) u φ := by
  rw [aside_eq_low]; exact mean_table ν h φ p _ u
end Table
theorem plain_fix {a : G → Bool} (O : X → Y) {f : Prog (G ⊕ X) (Both RG X Y) β} {k : ℕ}
    (u : Law.Plain (Sum.elim a fun _ => false) f k) : Law.Plain a (fixSide O f) k := by
  induction f generalizing k with
  | ret b => trivial
  | draw p g ih => exact u.elim
  | ask x g ih =>
    rcases x with x | x
    · exact ⟨u.1, u.2.1, fun v => ih v (u.2.2 v)⟩
    · exact absurd u.1 (by simp)
theorem lead_fix {a : G → Bool} (O : X → Y) {f : Prog (G ⊕ X) (Both RG X Y) β} {k : ℕ} (u : Lead a k f) :
    Law.Plain a (fixSide O f) k := by
  rcases f with b | ⟨p, g⟩ | ⟨x | x, g⟩
  · trivial
  · exact u.elim
  · exact plain_fix O u
  · exact plain_fix (f := g (O x)) O (u _)

/-! ## The linear form -/
/-- Each mean under `p` is at most the mean under `p'`, in the linear form of a distance `η`. -/
def Linear (p p' : PMF β) (η : ℝ) : Prop := ∀ (φ : β → ℝ≥0∞) (t : ℝ), (∀ y, φ y ≤ 1) → 0 < t →
  ∑' y, p y * φ y ≤ .ofReal (1 + t) * ∑' y, p' y * φ y + .ofReal ((1 + 1 / t) * η ^ 2)
theorem Linear.bind (w : PMF γ) {p p' : γ → PMF β} (u : ∀ c, Linear (p c) (p' c) η) : Linear (w.bind p) (w.bind p') η := by
  intro φ t hφ ht
  rw [tsum_bind_mul', tsum_bind_mul']
  refine (ENNReal.tsum_le_tsum fun c => mul_le_mul_right (u c φ t hφ ht) _).trans_eq ?_
  simp only [mul_add, ENNReal.tsum_add]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ← ENNReal.tsum_mul_left]
  simp only [mul_left_comm]
theorem Linear.law {E : Env G RG} {p p' : Prog G RG α} (u : ∀ s, Linear (lawWith E.answer p s) (lawWith E.answer p' s) η) :
    Linear (E.law p) (E.law p') η := by
  refine Linear.bind _ fun s φ t hφ ht => ?_
  rw [tsum_map_fst, tsum_map_fst]
  exact u s _ t (fun y => hφ y.1) ht
theorem Linear.mix {E : Env G RG} {a : G → Bool} (M : Mixture E a) {p p' : Prog G RG α}
    (u : ∀ ω, Linear ((M.part ω).law p) ((M.part ω).law p') η) : Linear (E.law p) (E.law p') η := by
  intro φ t hφ ht
  rw [M.mean, M.mean]
  refine (lintegral_mono fun ω => u ω φ t hφ ht).trans_eq ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
theorem outer_eq (p : PMF β) (T : Set β) : p.toOuterMeasure T = ∑' y, p y * T.indicator 1 y := by
  rw [PMF.toOuterMeasure_apply]
  exact tsum_congr fun y => by by_cases hy : y ∈ T <;> simp [hy]
theorem outer_compl (p : PMF β) (T : Set β) : p.toOuterMeasure T + p.toOuterMeasure Tᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← p.tsum_coe]
  exact tsum_congr fun y => by by_cases hy : y ∈ T <;> simp [hy]
theorem outer_ne_top (p : PMF β) (T : Set β) : p.toOuterMeasure T ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (outer_compl p T ▸ le_self_add)
theorem mass_compl (p : PMF β) (T : Set β) : Core.mass p T + Core.mass p Tᶜ = 1 := by
  rw [Core.mass, Core.mass, ← ENNReal.toReal_add (outer_ne_top p T) (outer_ne_top p _), outer_compl, ENNReal.toReal_one]
theorem mass_bounds (p : PMF β) (T : Set β) : 0 ≤ Core.mass p T ∧ Core.mass p T ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, mass_compl p T ▸ le_add_of_nonneg_right ENNReal.toReal_nonneg⟩
theorem Linear.root {p p' : PMF β} (u : Linear p p' η) (hη : 0 ≤ η) (T : Set β) : √(Core.mass p T) ≤ √(Core.mass p' T) + η := by
  have := sqrt_le_of_linear (x := Core.mass p T) (mass_bounds p' T).1 (sq_nonneg η) fun t ht => by
    have v := u (T.indicator 1) t (fun y => by by_cases hy : y ∈ T <;> simp [hy]) ht
    rw [← outer_eq, ← outer_eq] at v
    have top : ENNReal.ofReal (1 + t) * p'.toOuterMeasure T ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (outer_ne_top _ _)
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top, ENNReal.ofReal_ne_top⟩) v
    rwa [ENNReal.toReal_add top ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at this
  rwa [Real.sqrt_sq hη] at this
theorem sub_le_of_root {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hη : 0 ≤ η) (u : √x ≤ √y + η) : x - y ≤ 2 * η := by
  have a := Real.sq_sqrt hx.1; have b := Real.sq_sqrt hy.1
  have a0 := Real.sqrt_nonneg x; have b0 := Real.sqrt_nonneg y
  have a1 := Real.sqrt_le_one.2 hx.2; have b1 := Real.sqrt_le_one.2 hy.2
  generalize √x = c at *; generalize √y = d at *
  rcases le_total c d with w | w <;> nlinarith
theorem Linear.within {p p' : PMF β} (u : Linear p p' η) (hη : 0 ≤ η) (T : Set β) : Within (Core.mass p T) (Core.mass p' T) η := by
  have a := sub_le_of_root (mass_bounds p T) (mass_bounds p' T) hη (u.root hη T)
  have b := sub_le_of_root (mass_bounds p Tᶜ) (mass_bounds p' Tᶜ) hη (u.root hη Tᶜ)
  have := mass_compl p T; have := mass_compl p' T
  exact ⟨u.root hη T, abs_le.2 ⟨by linarith, a⟩⟩
theorem Within.mono {x y : ℝ} (u : Within x y η) (l : η ≤ η') : Within x y η' := ⟨by linarith [u.1], by linarith [u.2]⟩
theorem within_one (p p' : PMF β) (T : Set β) (l : 1 ≤ η) : Within (Core.mass p T) (Core.mass p' T) η := by
  have a := mass_bounds p T; have b := mass_bounds p' T
  exact ⟨by linarith [Real.sqrt_le_one.2 a.2, Real.sqrt_nonneg (Core.mass p' T)], abs_le.2 ⟨by linarith, by linarith⟩⟩

/-! ## The two claims -/
theorem linear_of (F : Forms) : Each fun {_ G _ Y _ RG} _ _ B a _ _ _ _ _ n => ∀ (ν : PMF Y) (m r : ℕ) b i (σ : Type)
    (h : (x : G) → σ → PMF (RG x × σ)) (u : σ), n + 2 * n * m ≤ r → Still a h →
    Linear (lawWith h (aside (fun _ => ν) (B.shadow i)) u)
      (lawWith h (sample (iid (Fin r) ν) >>= fun s => (simulator B n m r b).shadow (i, s)) u) (2 * √2 * n / (m + 1)) := by
  intro I G X Y α RG _ _ B a c k q d j n hB hn ν m r b i σ h u hr hs φ t hφ ht
  have v := F I G X Y α RG B a c k q d j n hB hn ν m r b i σ h φ u t hr hφ ht
  have w := keeps I G X Y α RG B a c k q d j n hB hn m r b hr
  have e₁ (O : X → Y) : mean h (fixSide O (B.shadow i)) u φ = ((B.tree i).fixSide O).form h (value h) φ B.start u := by
    rw [Attacker.shadow, ← shadow_fixSide]
    exact mean_eq_form _ _ _ (Lifting.caps_fixSide (c := c) (fun _ => rfl) O (fun _ => lead_fix O) (hB.2 i))
      (fun f s e => Lifting.law_value hs e s) hB.1 u
  have e₂ (s : Fin r → Y) := mean_eq_form h (value h) φ (w.2 (i, s)) (fun f s e => Lifting.law_value hs e s) w.1 u
  simp only [← e₁, ← e₂, ← mean_aside] at v
  refine v.trans_eq (congrArg (_ * · + _) ?_)
  exact ((mean_draw h _ _ u φ).trans (tsum_fintype _)).symm
theorem tested_of (F : Forms) : Tested := by
  intro I G X Y α RG _ _ B a c k q d j n hB hn ν m r b i E T hr hs
  rw [PMF.bind_comm]
  exact (Linear.bind _ fun u => linear_of F I G X Y α RG B a c k q d j n hB hn ν m r b i _ _ u hr hs).within (by positivity) T
theorem copies_le {n r : ℕ} (l : n ≤ r) : n + 2 * n * ((r - n) / (2 * n)) ≤ r := by
  have := Nat.mul_div_le (r - n) (2 * n); omega
theorem error_le {n r : ℕ} (l : n ≤ r) :
    2 * √2 * (n : ℝ) / (((r - n) / (2 * n) : ℕ) + 1) ≤ 6 * n ^ 2 / r ∨ (1 : ℝ) ≤ 6 * n ^ 2 / r := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (hn.trans_le l)
  rcases le_or_gt (r : ℝ) (6 * n ^ 2) with w | w
  · exact .inr ((one_le_div hr).2 w)
  left
  have a : r + 1 ≤ 2 * n * ((r - n) / (2 * n) + 1) + n := by
    have := Nat.lt_mul_div_succ (r - n) (show 0 < 2 * n by omega); omega
  generalize (r - n) / (2 * n) = m at a
  have a' : (r : ℝ) + 1 ≤ 2 * n * (m + 1) + n := by exact_mod_cast a
  have s : √2 ≤ 17 / 12 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [div_le_div_iff₀ (by positivity) hr]
  have b : 2 * √2 * r ≤ 6 * n * (m + 1) := by nlinarith [sq_nonneg ((n : ℝ) - 3 / 2)]
  nlinarith
theorem Linear.final {p p' : PMF β} {n r : ℕ} (l : n ≤ r) (u : Linear p p' (2 * √2 * n / (((r - n) / (2 * n) : ℕ) + 1)))
    (T : Set β) : Within (Core.mass p T) (Core.mass p' T) (6 * n ^ 2 / r) :=
  (error_le l).elim (u.within (by positivity) T).mono (within_one p p' T)
theorem simulates_of (F : Forms) : Simulates := by
  intro I G X Y α RG _ _ B a c k q d j n hB hn ν r b i E l real sim
  have v := fun σ h u => linear_of F I G X Y α RG B a c k q d j n hB hn ν _ r b i σ h u (copies_le l)
  exact ⟨fun hs => (Linear.bind _ fun u => v _ _ u hs).final l,
    fun ⟨M⟩ => (Linear.mix M fun ω => Linear.law fun u => v _ _ u (M.still ω)).final l⟩
theorem claim_of (F : Forms) : Claim := ⟨tested_of F, simulates_of F, keeps, counted, inside, fromPool⟩
end Vrf.Qrom.Samples
