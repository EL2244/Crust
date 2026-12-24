import Vrf.Qrom.Proof.Samples.Numbers
import Vrf.Qrom.Proof.Samples.Plan
import Quantum.Proof.BaseMean
/-! # Samples, part six: what each step does to the distance between the two runs -/
noncomputable section
namespace Vrf.Qrom.Samples
open Classical Common Finset Function Sum Quantum Quantum.Unrolled Matrix
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {G X Y α σ K J : Type} {RG : G → Type} {n m r : ℕ} [Fintype X] [Fintype Y] [Fintype K] [Fintype J] {S : Regs} {p : Y → ℝ}

/-! ## Operations beside the places -/
def onz (M : Matrix S.Basis S.Basis ℂ) (u : K × S.Basis → ℂ) (a : K × S.Basis) : ℂ := (M *ᵥ fun z => u (a.1, z)) a.2
theorem sq_onz {op : J → Matrix S.Basis S.Basis ℂ} (h : ∑ i, (op i)ᴴ * op i = 1) (w : K → ℝ) (u : K × S.Basis → ℂ) :
    ∑ j, sq (fun a => w a.1) (onz (op j) u) = sq (fun a => w a.1) u := by
  simp only [sq, Fintype.sum_prod_type (f := fun a : K × S.Basis => w a.1 * _), ← mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => by rw [← mul_sum]; exact congrArg _ (sum_mass_op h fun z => u (k, z))
def loc (res : K → X → Option Y) (c : (X → Option Y) → S.Basis → ℂ) (π : (X → Option Y) → Equiv.Perm S.Basis) (u : K × S.Basis → ℂ)
    (a : K × S.Basis) : ℂ := c (res a.1) a.2 * u (a.1, π (res a.1) a.2)
theorem sq_loc {c : J → (X → Option Y) → S.Basis → ℂ} (h : ∀ D z, ∑ j, ‖c j D z‖ ^ 2 ≤ 1) (res : K → X → Option Y) (π) {w : K → ℝ}
    (hw : ∀ k, 0 ≤ w k) (u : K × S.Basis → ℂ) : ∑ j, sq (fun a => w a.1) (loc res (c j) π u) ≤ sq (fun a => w a.1) u := by
  simp only [sq, Fintype.sum_prod_type (f := fun a : K × S.Basis => w a.1 * _), ← mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum, sum_comm, ← Equiv.sum_comp (π (res k)) fun z => ‖u (k, z)‖ ^ 2]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (hw k)
  simp only [loc, norm_mul, mul_pow, ← sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (h _ _)

variable (n m p) in
def gap (N : S.Basis → X → ℕ) (g : (X → Option Y) × S.Basis → ℂ) (U : (Place X n m → Option Y) × S.Basis → ℂ) : ℝ :=
  nrm (wt₂ p) (avg m p U - spare n (cmp p N g))
variable (r p) in
/-- The value `R` of the true run is at most the value `A` of the simulated one, up to their distance now and a further error `η`. -/
def Good (l : ℝ) (R : ((X → Option Y) × S.Basis → ℂ) → ℝ≥0∞) (A : ((Place X n m → Option Y) × S.Basis → ℂ) → ℝ≥0∞)
    (N : S.Basis → X → ℕ) (t k : ℕ) (Z : S.Basis → Finset X) (η : ℝ) : Prop :=
  ∀ g U, Orbit r U → Indep t U → Sparse p Z k N g →
    R g ≤ .ofReal (1 + l) * A U + .ofReal ((1 + 1 / l) * (gap n m p N g U + η * nrm (wt₂ p) g) ^ 2)
variable {l η η' : ℝ} {R R' : ((X → Option Y) × S.Basis → ℂ) → ℝ≥0∞} {A A' : ((Place X n m → Option Y) × S.Basis → ℂ) → ℝ≥0∞}
  {N : S.Basis → X → ℕ} {t k : ℕ} {Z : S.Basis → Finset X} (hl : 0 < l) (hp : ∀ y, 0 ≤ p y) (one : ∑ y, p y = 1)
include hl
theorem err_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : ENNReal.ofReal ((1 + 1 / l) * a ^ 2) ≤ .ofReal ((1 + 1 / l) * b ^ 2) :=
  ENNReal.ofReal_le_ofReal (by gcongr)
theorem Good.mono (h : Good r p l R A N t k Z η) (h0 : 0 ≤ η) (le : η ≤ η') : Good r p l R A N t k Z η' := fun g U a b c =>
  (h g U a b c).trans (add_le_add le_rfl (err_mono hl (add_nonneg (nrm_nonneg _) (mul_nonneg h0 (nrm_nonneg _)))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right le (nrm_nonneg _)))))
theorem branches (h0 : 0 ≤ η) {x y : J → ℝ≥0∞} {a b : J → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ j, x j ≤ .ofReal (1 + l) * y j + .ofReal ((1 + 1 / l) * (a j + η * b j) ^ 2))
    (ha : ∑ j, a j ^ 2 ≤ A ^ 2) (hb : ∑ j, b j ^ 2 ≤ B ^ 2) :
    ∑ j, x j ≤ .ofReal (1 + l) * ∑ j, y j + .ofReal ((1 + 1 / l) * (A + η * B) ^ 2) := by
  refine (sum_le_sum fun j _ => h j).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← mul_sum]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (branch _ hA hB h0 ha hb) (by positivity)))
omit hl in
theorem Good.mix {β : Type} (w : PMF β) {R : β → _ → ℝ≥0∞} {A : β → ((Place X n m → Option Y) × S.Basis → ℂ) → ℝ≥0∞}
    (h : ∀ b ∈ w.support, Good r p l (R b) (A b) N t k Z η) :
    Good r p l (fun g => ∑' b, w b * R b g) (fun U => ∑' b, w b * A b U) N t k Z η := fun g U a b c => by
  refine (ENNReal.tsum_le_tsum (g := fun x => .ofReal (1 + l) * (w x * A x U) + w x * _) fun x => ?_).trans_eq
    (by rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  by_cases hx : w x = 0
  · simp [hx]
  · rw [mul_left_comm, ← mul_add]; exact mul_le_mul_right (h x hx g U a b c) _
include hp
omit hl in
theorem nrm_wt {B : Type} [Fintype B] [DecidableEq K] (u : (K → Option Y) × B → ℂ) : nrm (wt₂ p) u ^ 2 = sq (wt₂ p) u :=
  nrm_sq (fun _ => wt_nonneg hp _) u
theorem Good.act (h0 : 0 ≤ η) {op : J → Matrix S.Basis S.Basis ℂ} (hop : ∑ i, (op i)ᴴ * op i = 1)
    {R : J → _ → ℝ≥0∞} {A : J → ((Place X n m → Option Y) × S.Basis → ℂ) → ℝ≥0∞}
    (h : ∀ j, Good r p l (R j) (A j) (fun _ _ => 0) t k (fun _ => ∅) η) :
    Good r p l (fun g => ∑ j, R j (onz (op j) g)) (fun U => ∑ j, A j (onz (op j) U)) (fun _ _ => 0) t k (fun _ => ∅) η := by
  intro g U a b c
  have e (M) : cmp p (fun _ _ => 0) (onz M g) = onz M (cmp p (fun _ _ => 0) g) := by
    funext ⟨D, z⟩
    simp only [cmp, onz, mulVec, dotProduct, mul_sum]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  have d (M) : avg m p (onz M U) - spare n (cmp p (fun _ _ => 0) (onz M g)) = onz M (avg m p U - spare n (cmp p (fun _ _ => 0) g)) := by
    funext ⟨ρ, z⟩
    simp only [e, avg, spare, onz, mulVec, dotProduct, mul_sum, Pi.sub_apply, mul_sub, sum_sub_distrib]
    congr 1
    · exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _)
    · split_ifs <;> simp
  refine branches hl h0 (nrm_nonneg _) (nrm_nonneg _) (fun j => h j _ _ (fun κ z o => ?_) (fun κ κ' z o => ?_) fun D z nz => ?_) ?_ ?_
  · simp [onz, mulVec, dotProduct, a κ _ o]
  · simp only [onz, b κ κ' _ o]
  · rw [e] at nz
    obtain ⟨z', -, nz⟩ := exists_ne_zero_of_sum_ne_zero nz
    exact c D z' (right_ne_zero_of_mul nz)
  · simp only [gap, d, nrm_wt hp]; exact (sq_onz hop _ _).le
  · simp only [nrm_wt hp]; exact (sq_onz hop _ _).le
include one
theorem Good.loc (h0 : 0 ≤ η) {c : J → (X → Option Y) → S.Basis → ℂ} (hc : ∀ D z, ∑ j, ‖c j D z‖ ^ 2 ≤ 1)
    (π : (X → Option Y) → Equiv.Perm S.Basis) (hN : ∀ z, ∀ x ∈ Z z, N z x = 1) (hπ : ∀ D z, N (π D z) = N z ∧ Z (π D z) = Z z)
    (near : ∀ j D D' z, (∀ x ∈ Z z, D x = D' x) → c j D z = c j D' z ∧ π D z = π D' z)
    {R : J → _ → ℝ≥0∞} {A : J → ((Place X n m → Option Y) × S.Basis → ℂ) → ℝ≥0∞} (h : ∀ j, Good r p l (R j) (A j) N t k Z η) :
    Good r p l (fun g => ∑ j, R j (loc id (c j) π g)) (fun U => ∑ j, A j (loc (fun κ x => κ (inl (inl x))) (c j) π U)) N t k Z η := by
  intro g U a b s
  have e (j) : cmp p N (Samples.loc id (c j) π g) = Samples.loc id (c j) π (cmp p N g) := funext fun ⟨D, z⟩ =>
    cmp_open one hN (c j) (fun D => π D) (fun D z => (hπ D z).1) (near j) g D z
  have d (j) : avg m p (Samples.loc (fun κ x => κ (inl (inl x))) (c j) π U) - spare n (cmp p N (Samples.loc id (c j) π g)) =
      Samples.loc (· ∘ inl) (c j) π (avg m p U - spare n (cmp p N g)) := by
    funext ⟨ρ, z⟩
    simp only [e, avg, spare, Samples.loc, mul_sum, Pi.sub_apply, mul_sub]
    congr 1
    · exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    · split_ifs <;> simp
  refine branches hl h0 (nrm_nonneg _) (nrm_nonneg _) (fun j => h j _ _ (fun κ z o => ?_) (fun κ κ' z o => ?_) fun D z nz => ?_) ?_ ?_
  · simp [Samples.loc, a κ _ o]
  · simp only [Samples.loc, b κ κ' _ o, o.2.2 (inl _) trivial]
  · rw [e] at nz
    exact (hπ D z).2 ▸ s D (π D z) (right_ne_zero_of_mul nz)
  · simp only [gap, d, nrm_wt hp]; exact sq_loc hc _ _ (wt_nonneg hp) _
  · simp only [nrm_wt hp]; exact sq_loc hc _ _ (wt_nonneg hp) _
theorem Good.tst (h0 : 0 ≤ η) (t : Fin (2 * n)) (q : S.Basis → Option X) (hq : ∀ z x, q z = some x → x ∈ Z z) (room : ∀ z, k + #(Z z) ≤ n)
    (h : Good r p l R A (fun z x => N z x + if q z = some x then 1 else 0) (t + 1) k Z η) :
    Good r p l R (fun U => ∑ i, .ofReal (1 / (m + 1)) * A (tst q t i U)) N t k Z (η + √2 / (m + 1)) := by
  intro g U a b s
  have hw : ∀ a : (X ⊕ Fin n → Option Y) × S.Basis, 0 ≤ wt₂ p a := fun a => wt_nonneg hp _
  have m0 : (0 : ℝ) < m + 1 := by positivity
  have ex := exact_spare (n := n) one (cmp p N g) _ (cmp_succ N q g) fun D z x hx nz => by
    have := card_le_card (s := univ.filter fun x' => x' ≠ x ∧ (D x').isSome)
      (t := univ.filter (fun x => x ∉ Z z ∧ (D x).isSome) ∪ (Z z).erase x) fun x' => by by_cases c : x' ∈ Z z <;> simp +contextual [c]
    have := card_union_le (univ.filter fun x => x ∉ Z z ∧ (D x).isSome) ((Z z).erase x)
    have := card_erase_add_one (hq z x hx)
    have := s D z nz
    have := room z
    omega
  have each (i) : R g ≤ .ofReal (1 + l) * A (Samples.tst q t i U) +
      .ofReal ((1 + 1 / l) * (gap n m p N g U + (η + √2 / (m + 1)) * nrm (wt₂ p) g) ^ 2) := by
    refine (h g _ (a.tst q t i) (b.tst q i) (s.move one fun z x hx => by rw [if_neg fun e => hx (hq z x e), add_zero])).trans
      (add_le_add le_rfl (err_mono hl (add_nonneg (nrm_nonneg _) (mul_nonneg h0 (nrm_nonneg _))) ?_))
    have := (cache n p q).step one hw (ε := 1 / (m + 1)) (by positivity) (by rw [div_le_one m0]; simp) (avg m p U) _ (clear one (cmp p N g))
    rw [ex, ← avg_tst one b q i, show nrm (wt₂ p) (spare n (cmp p N g)) = nrm (wt₂ p) g by rw [nrm, sq_spare one, sq_cmp one, nrm]] at this
    simp only [gap, add_mul, ← add_assoc, mul_one_div] at this ⊢
    rw [add_right_comm]
    exact add_le_add this le_rfl
  have total (x : ℝ≥0∞) : ∑ _i : Fin (m + 1), .ofReal (1 / (m + 1)) * x = x := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    push_cast
    rw [mul_one_div_cancel m0.ne', ENNReal.ofReal_one, one_mul]
  rw [← total (R g), ← total (.ofReal ((1 + 1 / l) * _)), mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [mul_left_comm, ← mul_add]; exact mul_le_mul_right (each i) _
omit hp hl in
theorem Good.shut {j} {N' : S.Basis → X → ℕ} (h : Good r p l R A N t (k + j) (fun _ => ∅) η) (hZ : ∀ z, #(Z z) ≤ j)
    (e : ∀ z x, N' z x = N z x ∨ N' z x = N z x + 2) : Good r p l R A N' t k Z η := fun g U a b s => by
  have c := cmp_congr one e g
  rw [gap, c]
  exact h g U a b (Sparse.shut (by unfold Sparse at s ⊢; rwa [← c]) hZ)
omit hp hl one in
theorem Good.grow (h : Good r p l R A N t k Z η) : Good r p l R A N t k (fun _ => ∅) η := fun g U a b s => h g U a b s.grow
omit hp hl one in
theorem Good.of_le (h : Good r p l R A N t k Z η) (hR : ∀ g, R' g ≤ R g) (hA : ∀ U, A U ≤ A' U) : Good r p l R' A' N t k Z η :=
  fun g U a b s => (hR g).trans ((h g U a b s).trans (add_le_add (mul_le_mul_right (hA U) _) le_rfl))
end Vrf.Qrom.Samples
