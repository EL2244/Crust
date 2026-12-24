import Vrf.Select.Proof.Cut
/-! # Tuples of points: the selection lemma, and the tuples in the database -/
noncomputable section
namespace Vrf.Select
open Classical Common Function Vrf.Qrom
open scoped ENNReal
variable {X Y α : Type} {V : X → Type} [Fintype X] [∀ x, Fintype (V x)] (ν : (x : X) → PMF (V x))
set_option linter.unusedSectionVars false
attribute [local irreducible] nsq tables

/-- The amplitudes of the answers that read y, scaled by the bound μ on their mass. -/
def amp (fits : X → Prop) (read : (x : X) → V x → Y) (μ : ℝ≥0∞) (y : Y) (x : X) (v : V x) : ℝ :=
  if fits x ∧ read x v = y then √((ν x v / μ).toReal) else 0
theorem amp_sq {fits read} {μ : ℝ≥0∞} {y : Y} {x} (v : V x) (le : fits x → (ν x).map (read x) y ≤ μ) :
    ENNReal.ofReal (amp ν fits read μ y x v ^ 2) = ind (fits x ∧ read x v = y) * (ν x v / μ) := by
  unfold amp ind; split_ifs with c
  · have : ν x v ≤ μ := le_trans (by rw [PMF.map_apply]; exact le_trans (by simp [c.2]) (ENNReal.le_tsum v)) (le c.1)
    rw [Real.sq_sqrt ENNReal.toReal_nonneg, one_mul, ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.div_le_of_le_mul' (by simpa using this)))]
  · simp
theorem amp_sum {fits read} {μ : ℝ≥0∞} {y : Y} (le : ∀ x, fits x → (ν x).map (read x) y ≤ μ) (x) :
    ∑ v, ENNReal.ofReal (amp ν fits read μ y x v ^ 2) ≤ 1 := by
  simp only [amp_sq ν _ (le x), div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul' ?_
  by_cases c : fits x
  · rw [mul_one]; refine le_trans (le_of_eq ?_) (le x c)
    rw [PMF.map_apply, tsum_fintype]
    exact Finset.sum_congr rfl fun v _ => by by_cases e : read x v = y <;> simp [ind, c, e, eq_comm (a := y)]
  · simp [c, ind]
theorem amp_back {fits read} {μ : Y → ℝ≥0∞} (top : ∀ y, μ y ≠ ⊤) {x} (c : fits x) (le : ∀ y, (ν x).map (read x) y ≤ μ y) (v : V x)
    (G : Y → ℝ≥0∞) : ν x v * G (read x v) = ∑' y, μ y * (.ofReal (amp ν fits read (μ y) y x v ^ 2) * G y) := by
  rw [tsum_eq_single (read x v) fun y hy => by simp [amp_sq ν v fun _ => le y, ind, Ne.symm hy], amp_sq ν v fun _ => le _]
  have : ν x v ≤ μ (read x v) := le_trans (by rw [PMF.map_apply]; exact le_trans (by simp) (ENNReal.le_tsum v)) (le _)
  rw [ind, if_pos ⟨c, rfl⟩, one_mul, ← mul_assoc, ENNReal.mul_div_cancel' (fun z => by simpa [z] using this) fun z => (top _ z).elim]
theorem regroup {n G : ℝ≥0∞} {μ a H : Y → ℝ≥0∞} (k : n * G = ∑' y, μ y * (a y * H y)) (w τ N : ℝ≥0∞) :
    w * (τ * (n * (G * N))) = ∑' y, μ y * (w * (τ * H y) * a y * N) := by
  rw [← mul_assoc n, k, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y => by ring
theorem tsum_cons {t : ℕ} (F : (Fin (t + 1) → Y) → ℝ≥0∞) : ∑' y, F y = ∑' y₀, ∑' y : Fin t → Y, F (Fin.cons y₀ y) := by
  rw [← ENNReal.tsum_prod' (f := fun p : Y × (Fin t → Y) => F (Fin.cons p.1 p.2)), ← (Fin.consEquiv fun _ => Y).tsum_eq]; rfl

/-- w weighs a tuple on a path. If b fails, the weights of a path add to 1 at most. -/
theorem tuples_le (b : Bool) (T : Skel X α) {q d h} (c : T.Caps q d h) (t : ℕ) (C : Places V Y t) (hC : C.Ok ν all)
    (top : ∀ i y, C.μ i y ≠ ⊤) (F : (Fin t → Y) → ℝ≥0∞) (w : T.Path → (Fin t → X) → ℝ≥0∞)
    (hw : ∀ π z, w π z ≠ 0 → Injective z ∧ ∀ i, C.fits i (z i)) (one : ∀ π, if b then ∀ z, w π z ≤ 1 else ∑ z, w π z ≤ 1)
    (B : Type) [Fintype B] (P : T.Ops V B) (ok : T.Ok P) (ψ : Vec B) :
    ∑' π, ∑ z, w π z * ∑ g, tables ν g * (F (fun i => C.read i (z i) (g (z i))) * nsq (cuts ν b z (fun g => T.fin P g π ψ) g)) ≤
      ((if b then 4 else 1) * wk q d h) ^ t * (∑' y, (∏ i, C.μ i (y i)) * F y) * nsq ψ := by
  induction t generalizing B with
  | zero =>
    have w1 : ∀ π z, w π z ≤ 1 := fun π z => by
      have := one π; cases b
      · exact (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ z)).trans this
      · exact this z
    rw [tsum_fintype (β := Fin 0 → Y)]
    simp only [Finset.univ_unique, Finset.sum_singleton, pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty, cuts]
    refine (ENNReal.tsum_le_tsum fun π => mul_le_of_le_one_left' (w1 π _)).trans ?_
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    simp only [ENNReal.tsum_mul_left]
    refine (Finset.sum_le_sum fun g _ => mul_le_mul_right (mul_le_mul (le_of_eq (congrArg F (Subsingleton.elim _ default)))
      (T.fin_le P ok g ψ) zero_le zero_le) _).trans ?_
    rw [← Finset.sum_mul, sum_pmf, one_mul]
  | succ t ih =>
    let C' : Places V Y t := ⟨fun i => C.fits i.succ, fun i => C.read i.succ, fun i => C.μ i.succ⟩
    let rd (z : Fin t → X) (g : Table V) := fun i => C'.read i (z i) (g (z i))
    let w' (π) (z : Fin t → X) := if b then ⨆ x, w π (Fin.cons x z) else ∑ x, w π (Fin.cons x z)
    have le : ∀ π x z, w π (Fin.cons x z) ≤ w' π z := fun π x z => by
      cases b
      · exact Finset.single_le_sum (f := fun x => w π (Fin.cons x z)) (fun _ _ => zero_le) (Finset.mem_univ x)
      · exact le_iSup (fun x => w π (Fin.cons x z)) x
    have flat : ∀ G : (Fin (t + 1) → X) → ℝ≥0∞, ∑ z, G z = ∑ z : Fin t → X, ∑ x, G (Fin.cons x z) := fun G => by
      rw [Finset.sum_comm]; simpa only [tsum_fintype] using tsum_cons G
    have IH := fun (y : Y) => ih C' (fun i => hC i.succ) (fun i => top i.succ) (fun y' => F (Fin.cons y y')) w'
      (fun π z hz => by
        obtain ⟨x, hx⟩ : ∃ x, w π (Fin.cons x z) ≠ 0 := by by_contra! k; cases b <;> simp [w', k] at hz
        exact ⟨(Fin.cons_injective_iff.1 (hw π _ hx).1).2, fun i => (hw π _ hx).2 i.succ⟩)
      (fun π => by
        have := one π; cases b
        · simpa [w', flat] using this
        · exact fun z => iSup_le fun x => this _)
    choose e he using fun z : Fin t → X => cuts_mix ν b z
    let a (y : Y) := amp ν (C.fits 0) (C.read 0) (C.μ 0 y) y
    let f (y : Y) (j : (Fin t → X) × Table V) := tables ν j.2 * F (Fin.cons y (rd j.1 j.2))
    have K := fun y => step T P c ok (fun _ => ψ) b (a y) (amp_sum ν fun x hx => (hC 0 x hx).2 y) (fun j => e j.1 j.2)
      (fun π j x => w π (Fin.cons x j.1) * f y j) (fun π j => w' π j.1 * f y j) (fun π j x => mul_le_mul_left (le π x j.1) _)
      (fun π j => by
        simp only [mul_right_comm _ (f y j), ← Finset.sum_mul, ← mul_assoc]
        refine mul_le_mul_left ?_ _
        cases b
        · simpa [w'] using Finset.sum_le_sum fun x _ => mul_le_of_le_one_right' (Common.ind_le_one _)
        · refine (Finset.sum_le_sum fun x _ => mul_le_mul_left (le π x j.1) _).trans ?_
          rw [← Finset.mul_sum, mul_comm]; exact mul_le_mul_left (by simpa using T.asks_le c π) _)
      (K := ((if b then 4 else 1) * wk q d h) ^ t * (∑' y', (∏ i, C'.μ i (y' i)) * F (Fin.cons y y')) * nsq ψ)
      (by simpa only [he, tsum_fintype, Fintype.sum_prod_type, f, Finset.mul_sum, mul_assoc] using IH y B P ok ψ)
      fun m => by
        simpa only [he, tsum_fintype, Fintype.sum_prod_type, f, Finset.mul_sum, mul_assoc, nsq_lift] using
          IH y _ _ (T.name_ok (D := d) (m := m) (amp_sum ν fun x hx => (hC 0 x hx).2 y) P ∅ c ok) (lift ψ)
    calc _ ≤ ∑' y, C.μ 0 y * ∑' π, ∑' j : (Fin t → X) × Table V, ∑ x, ∑ v, w π (Fin.cons x j.1) * f y j * .ofReal (a y x v ^ 2) *
          nsq (mix (e j.1 j.2) fun g => T.fin P (update g x v) π ψ - if b then T.fin P g π ψ else 0) := by
          simp only [← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm]
          refine ENNReal.tsum_le_tsum fun π => ?_
          simp only [tsum_fintype (β := _ × _), Fintype.sum_prod_type, Finset.mul_sum,
            Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          rw [flat]
          refine Finset.sum_le_sum fun z _ => ?_
          rw [Finset.sum_comm (s := (Finset.univ : Finset (Table V)))]
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases z0 : w π (Fin.cons x z) = 0
          · simp [z0]
          have hx : ∀ i, x ≠ z i := fun i k => (Fin.cons_injective_iff.1 (hw π _ z0).1).1 ⟨i, k.symm⟩
          have := cuts_cons ν b hx (fun g => T.fin P g π ψ) (fun v g => F (Fin.cons (C.read 0 x v) (rd z g)))
            fun v g u => by simp only [rd, update_of_ne (hx _).symm]
          rw [← Finset.mul_sum]
          refine le_trans (le_of_eq ?_) ((mul_le_mul_right this (w π (Fin.cons x z))).trans (le_of_eq ?_))
          · congr 2; funext g; congr 3; funext i; refine Fin.cases rfl (fun i => rfl) i
          · simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun v _ => ?_
            have f0 : C.fits 0 x := (hw π _ z0).2 0
            have k := amp_back ν (fits := C.fits 0) (read := C.read 0) (μ := C.μ 0) (top 0) f0 (hC 0 x f0).2 v
              fun y => F (Fin.cons y (rd z g))
            simp only [he]
            exact regroup k _ _ _
      _ ≤ ∑' y, C.μ 0 y * ((if b then 4 else 1) * wk q d h *
          (((if b then 4 else 1) * wk q d h) ^ t * (∑' y', (∏ i, C'.μ i (y' i)) * F (Fin.cons y y')) * nsq ψ)) :=
          ENNReal.tsum_le_tsum fun y => by
            have := K y
            refine mul_le_mul_right ?_ _
            convert this using 1
      _ = _ := by
          rw [tsum_cons, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun y => ?_
          simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc (C.μ 0 _), ENNReal.tsum_mul_left, C']
          ring

theorem wk_pow (q d h t : ℕ) : wk q d h ^ t = .ofReal (Core.work q d (h + 1) ^ t) :=
  (ENNReal.ofReal_pow (sq_nonneg _) t).symm
theorem coreTuples : CoreTuples := by
  intro X Y B α V _ _ _ ν t C S T P ψ points q d h hC c ok one
  let C' : Places V Y t := ⟨C.fits, C.read, fun i y => min (C.μ i y) 1⟩
  have := tuples_le ν false T c t C' (fun i z hz => ⟨rfl, fun y => le_min ((hC i z hz).2 y) (PMF.coe_le_one _ _)⟩)
    (fun i y => ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)) (fun y => ind (y ∈ S))
    (fun π z => ind (points (T.out π) = some z ∧ Injective z ∧ ∀ i, C.fits i (z i)))
    (fun π z hz => by by_contra k; exact hz (if_neg fun c => k c.2))
    (fun π => sum_ind_le_one fun z z' hz hz' => Option.some.inj (hz.1.symm.trans hz'.1)) B P ok ψ
  refine le_trans ?_ (this.trans ((mul_le_of_le_one_right' one).trans ?_))
  · simp only [Skel.score, Common.mean, tsum_fintype (β := Table V), ← ENNReal.tsum_mul_left, Finset.mul_sum, cuts_false]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine ENNReal.tsum_le_tsum fun π => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun g _ => ?_
    by_cases k : ∃ z, points (T.out π) = some z ∧ C.Hit S g z
    · obtain ⟨z, hz, k⟩ := k
      refine le_trans (mul_le_mul_right (mul_le_of_le_one_left' (Common.ind_le_one _)) _)
        (le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ z)))
      simp [ind, hz, k.1, k.2.1, C', k.2.2]
    · simp [ind, k]
  · rw [if_neg (by simp), one_mul, wk_pow]
    exact mul_le_mul_right (ENNReal.tsum_le_tsum fun y =>
      mul_le_mul_left (Finset.prod_le_prod' fun i _ => min_le_left _ _) _) _
end Vrf.Select
