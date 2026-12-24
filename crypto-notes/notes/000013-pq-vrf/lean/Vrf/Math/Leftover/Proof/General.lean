import Vrf.Math.Leftover.Proof.Forms
/-! The general bound, Lemma 8 and tests. -/
noncomputable section
namespace Vrf.Leftover.Proof
open Classical Common Finset
open scoped ENNReal NNReal
variable {A X Y S G : Type}

theorem law_test (p : PMF Y) (r : Y → ℝ≥0∞) (f : Y → X) (ψ : X → ℝ≥0∞) :
    ∑' x, law p r f x * ψ x = mean p fun y => r y * ψ (f y) := by
  simp only [law, ← mean_mul_const]
  unfold mean
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left]; congr 1
  rw [tsum_eq_single (f y) fun x hx => by simp [ind_neg (Ne.symm hx)]]
  simp [ind_pos]
theorem law_le_one (p : PMF Y) {r : Y → ℝ≥0∞} (hr : ∀ y, r y ≤ 1) (f : Y → X) (x : X) : law p r f x ≤ 1 :=
  mean_le_one _ fun y => mul_le_one' (hr y) (ind_le_one _)
theorem law_one (p : PMF Y) (f : Y → X) : law p 1 f = p.map f := by
  funext x; rw [← mean_ind_eq, mean_map]; simp [law]
theorem tsum_mean (p : PMF A) (g : A → X → ℝ≥0∞) : ∑' x, mean p (fun a => g a x) = mean p fun a => ∑' x, g a x := by
  unfold mean; rw [ENNReal.tsum_comm]; simp only [ENNReal.tsum_mul_left]

theorem gap_sq {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) : (x - y + (y - x)) ^ 2 + 2 * (x * y) = x ^ 2 + y ^ 2 := by
  wlog h : y ≤ x generalizing x y
  · rw [add_comm (x - y), mul_comm x, this hy hx (le_of_not_ge h), add_comm]
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  rw [ENNReal.add_sub_cancel_left hy, tsub_eq_zero_of_le le_self_add]; ring

variable [AddCommGroup G] [Fintype G] (K : AddSubgroup G)
/-- The average over translations, with no side value. -/
def avg (P : G → ℝ≥0∞) (g : G) : ℝ≥0∞ := mean (unif K) fun k => P (g + k)
theorem avg_add (P : G → ℝ≥0∞) (g : G) (k : K) : avg K P (g + k) = avg K P g := by
  unfold avg
  rw [← mean_unif_equiv (Equiv.addLeft k) fun k' : K => P (g + k')]
  simp [add_assoc]
theorem avg_dual (P ψ : G → ℝ≥0∞) : ∑' g, avg K P g * ψ g = ∑' g, P g * avg K ψ g := by
  simp only [avg, ← mean_mul_const, ← mean_mul, tsum_mean]
  rw [← mean_unif_equiv (Equiv.neg K)]
  refine mean_congr _ fun k _ => ?_
  rw [← (Equiv.addRight (k : G)).tsum_eq]
  simp
theorem avg_avg (P : G → ℝ≥0∞) : avg K (avg K P) = avg K P := by
  funext g; rw [avg]; simp only [avg_add, mean_const]

theorem sum_gap_sq {P : G → ℝ≥0∞} (h : ∀ g, P g ≤ 1) :
    ∑' g, (P g - avg K P g + (avg K P g - P g)) ^ 2 + ∑' g, P g * avg K P g = ∑' g, P g * P g := by
  have h' (g) : avg K P g ≤ 1 := mean_le_one _ fun _ => h _
  have t {x : ℝ≥0∞} (h : x ≤ 1) : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
  have e : ∑' g, _ = ∑' g, _ := tsum_congr fun g => gap_sq (t (h g)) (t (h' g))
  have fin : ∑' g, P g * avg K P g ≠ ⊤ := by
    rw [tsum_fintype]; exact ENNReal.sum_ne_top.2 fun g _ => ENNReal.mul_ne_top (t (h g)) (t (h' g))
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left] at e
  simp only [sq (avg K P _), sq (P _)] at e
  rw [avg_dual K P, avg_avg, two_mul, ← add_assoc] at e
  exact (ENNReal.add_left_inj fin).1 e

theorem avg_point (g g' : G) : mean (unif K) (fun k => ind (g' = g + k)) = ind (g - g' ∈ K) / Fintype.card K := by
  rw [mean_unif]; congr 1
  by_cases h : g - g' ∈ K
  · rw [ind_pos h, sum_eq_single ⟨-(g - g'), K.neg_mem h⟩ (fun k _ hk => ind_neg fun e => hk (Subtype.ext (by simp [e]))) (by simp)]
    exact ind_pos (by simp)
  · rw [ind_neg h]
    exact sum_eq_zero fun k _ => ind_neg fun e => h (by rw [e]; simp)

theorem core (κ : PMF A) (f : A → Y → G) (p : PMF Y) {r : Y → ℝ≥0∞} (B : Y → Y → Prop) (hr : ∀ y, r y ≤ 1)
    (hf : ∀ y ∈ p.support, ∀ y' ∈ p.support, ¬ B y y' → Flat K (κ.map fun a => f a y - f a y')) :
    mean κ (fun a => ∑' g, (law p r (f a) g - avg K (law p r (f a)) g + (avg K (law p r (f a)) g - law p r (f a) g)) ^ 2) ≤
      clash p r B := by
  have hK : (Fintype.card K : ℝ≥0∞) ≠ 0 := by simp
  let I (a) := ∑' g, law p r (f a) g * avg K (law p r (f a)) g
  have eI (a) : I a = mean p fun y => mean p fun y' => r y * r y' * (ind (f a y - f a y' ∈ K) / Fintype.card K) := by
    simp only [I, law_test]; simp only [avg, law, mul_assoc, mean_mul]
    refine mean_congr _ fun y _ => ?_
    rw [mean_comm]; simp only [mean_mul, avg_point]
  have eP (a) : ∑' g, law p r (f a) g * law p r (f a) g = mean p fun y => mean p fun y' => r y * r y' * ind (f a y - f a y' = 0) := by
    simp only [law_test]; simp only [law, mul_assoc, mean_mul, sub_eq_zero]
    exact mean_congr _ fun y _ => congrArg _ (mean_congr _ fun y' _ => by rw [ind_congr eq_comm])
  have fin : mean κ I ≠ ⊤ := mean_ne_top _ fun a => by
    rw [eI]
    refine mean_le_one _ fun y => mean_le_one _ fun y' => mul_le_one' (mul_le_one' (hr _) (hr _)) ?_
    exact ENNReal.div_le_of_le_mul ((ind_le_one _).trans (by simpa using Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero))
  refine (ENNReal.add_le_add_iff_right fin).1 ?_
  rw [← mean_add, mean_congr κ fun a _ => (sum_gap_sq K (law_le_one p hr _)).trans (eP a), funext eI, clash]
  rw [mean_comm, mean_comm κ, ← mean_add]
  refine mean_mono _ fun y hy => ?_
  rw [mean_comm, mean_comm κ, ← mean_add]
  refine mean_mono _ fun y' hy' => ?_
  rw [mean_mul, mean_mul, ← mul_add]
  gcongr
  by_cases h : B y y'
  · exact (mean_ind_le_one _ _).trans ((ind_pos h).ge.trans le_self_add)
  · have := hf y hy y' hy' h
    rw [Flat, ← mean_ind_eq, ← mean_ind_set, mean_map, mean_map] at this
    refine le_add_left ?_
    simp only [div_eq_mul_inv, mean_mul_const]
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl hK) (.inl (by simp)), mul_comm]
    exact this

theorem law_side (p : PMF Y) (r : Y → ℝ≥0∞) (s : Y → S) (f : Y → X) (z : S) (g : X) :
    law p r (fun y => (s y, f y)) (z, g) = law p (fun y => r y * ind (s y = z)) f g := by
  simp only [law, Prod.mk.injEq, ind_and, mul_assoc]

theorem general : General := fun A Y S G _ _ K κ f p r s ω B hr hf => by
  have hG : (Fintype.card G : ℝ≥0∞) ≠ 0 := by simp
  let ω' : PMF (S × G) := ω.bind fun z => (unif G).map (z, ·)
  have e (x : S × G) : ω' x = ω x.1 / Fintype.card G := by
    rw [← mean_ind_eq, mean_bind]
    obtain ⟨z, g⟩ := x
    simp only [mean_map]
    simp only [Prod.mk.injEq, ind_and, mean_mul, mean_mul_const, mean_ind_eq, unif_apply, div_eq_mul_inv]
  refine (mean_mono _ fun a _ => sq_tsum_le ω' _).trans ?_
  simp only [e, ENNReal.tsum_prod', ← tsum_mean, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  have c := core K κ f p (r := fun y => r y * ind (s y = z)) B (fun y => mul_le_one' (hr y) (ind_le_one _)) hf
  have c' : clash p (fun y => r y * ind (s y = z)) B = clash p r fun y y' => s y = z ∧ s y' = z ∧ B y y' := by
    simp only [clash, ind_and]; congr; funext y; congr; funext y'; ring
  have i : (ω z / Fintype.card G)⁻¹ = Fintype.card G * (ω z)⁻¹ := by
    rw [ENNReal.inv_div (.inl (by simp)) (.inl hG), div_eq_mul_inv]
  simp only [div_eq_mul_inv _ (ω z / _), i, mean_mul_const, ENNReal.tsum_mul_right, blur, law_side]
  rw [tsum_mean, ← c', mul_comm, div_eq_mul_inv, mul_assoc, mul_comm (ω z)⁻¹]
  gcongr
  exact c

theorem clash_le (p : PMF Y) {r : Y → ℝ≥0∞} (hr : ∀ y, r y ≤ 1) {B B' : Y → Y → Prop} (h : ∀ y y', B y y' → B' y y') :
    clash p r B ≤ clash p 1 B' :=
  mean_mono _ fun _ _ => mean_mono _ fun _ _ => mul_le_mul' (mul_le_mul' (hr _) (hr _)) (ind_mono (h _ _))
theorem tsum_clash (p : PMF Y) (r : Y → ℝ≥0∞) (s : Y → S) (B : Y → Y → Prop) :
    ∑' z, clash p r (fun y y' => s y = z ∧ s y' = z ∧ B y y') ≤ clash p r B := by
  simp only [clash, tsum_mean, ENNReal.tsum_mul_left]
  refine mean_mono _ fun y _ => mean_mono _ fun y' _ => ?_
  rw [tsum_eq_single (s y) fun z hz => ind_neg fun h => hz h.1.symm]
  exact mul_le_mul' le_rfl (ind_mono fun h => h.2.2)

theorem lemma8 : Lemma8 := fun A Y V G _ _ _ K κ L o Bad p v r hr hL => by
  intro f bad
  have g (S : Type) (s : Y → S) (ω) := general A Y S G K κ f p r s ω (fun y y' => v y - v y' ∈ Bad) hr fun y _ y' _ h => by
    simpa only [f, add_sub_add_right_eq_sub, ← map_sub] using hL _ h
  have fin (S : Type) [Fintype S] (s : Y → S) :
      mean κ (fun a => lumps K p r s (f a) ^ 2) ≤ Fintype.card G * Fintype.card S * bad := by
    haveI : Nonempty S := p.support_nonempty.elim fun y _ => ⟨s y⟩
    refine (g S s (unif S)).trans ?_
    simp only [unif_apply, div_eq_mul_inv, inv_inv, ENNReal.tsum_mul_right]
    rw [mul_assoc, mul_comm (Fintype.card S : ℝ≥0∞)]
    gcongr
    exact (tsum_clash ..).trans (clash_le p hr fun _ _ => id)
  have one : mean κ (fun a => lump K p r (f a) ^ 2) ≤ Fintype.card G * bad := by simpa using fin Unit fun _ => ()
  refine ⟨one, (forms _ _ _ _ one).1, fun S s ε h => (g S s (p.map s)).trans ?_, fin⟩
  gcongr
  calc _ ≤ ∑' z, ε * p.map s z := ENNReal.tsum_le_tsum fun z => ENNReal.div_le_of_le_mul
        ((clash_le p hr fun _ _ => id).trans ((h z).trans_eq (by ring)))
    _ = ε := by rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

theorem test_le (P P' ψ : X → ℝ≥0∞) (h : ∀ x, ψ x ≤ 1) :
    ∑' x, P x * ψ x ≤ ∑' x, P' x * ψ x + l1 P P' ∧ ∑' x, P' x * ψ x ≤ ∑' x, P x * ψ x + l1 P P' := by
  have k {a b c d : ℝ≥0∞} (hc : c ≤ 1) (hd : a - b ≤ d) : a * c ≤ b * c + d :=
    calc a * c ≤ (b + (a - b)) * c := mul_le_mul' le_add_tsub le_rfl
      _ ≤ b * c + d := by rw [add_mul]; gcongr; exact (mul_le_of_le_one_right' hc).trans hd
  rw [l1, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  exact ⟨ENNReal.tsum_le_tsum fun x => k (h x) le_self_add, ENNReal.tsum_le_tsum fun x => k (h x) le_add_self⟩

theorem blur_test (p : PMF Y) (r : Y → ℝ≥0∞) (s : Y → S) (f : Y → G) (ψ : S × G → ℝ≥0∞) :
    ∑' x, blur K (law p r fun y => (s y, f y)) x * ψ x = mean p fun y => r y * mean (unif K) fun k => ψ (s y, f y + k) := by
  rw [← law_test p r (fun y => (s y, f y)) fun x => mean (unif K) fun k => ψ (x.1, x.2 + k), ENNReal.tsum_prod', ENNReal.tsum_prod']
  exact tsum_congr fun z => avg_dual K (fun g => law p r (fun y => (s y, f y)) (z, g)) fun g => ψ (z, g)

theorem tests : Tests := fun Y S G _ _ K p r s f ψ h => by
  have := test_le (law p r fun y => (s y, f y)) (blur K (law p r fun y => (s y, f y))) (fun x => ψ x.1 x.2) fun x => h _ _
  rw [law_test, blur_test] at this
  refine ⟨this.1, this.2, ?_⟩
  have e : blur K (law p 1 fun y => (s y, f y)) = p.bind fun y => (unif K).map fun k : K => (s y, f y + k) := by
    funext x
    have := blur_test K p 1 s f fun x' => ind (x' = x)
    rw [tsum_eq_single x fun x' hx => by simp [ind_neg hx], ind_pos rfl, mul_one] at this
    rw [this, ← mean_ind_eq, mean_bind]; simp only [mean_map, Pi.one_apply, one_mul]
  rw [two_mul_excess, lumps, e, law_one, l1]
end Vrf.Leftover.Proof
