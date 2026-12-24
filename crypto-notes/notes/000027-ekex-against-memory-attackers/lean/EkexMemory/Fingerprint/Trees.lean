import EkexMemory.Fingerprint.FewPoints
import EkexMemory.Numbers.Rounding

/-! # Recursion trees

A recursion tree says how to find the order of `v` coordinates. A leaf tries all orders. A node splits the coordinates into two parts,
searches for the split, and orders the parts one after the other. The numbers are rational, so that the kernel can compute them. -/

noncomputable section
namespace EkexMemory
open Matrix Complexity Shared.Quantum Assertion
open Equiv (Perm)

/-- Each search checks its guesses with `s + 1` swap tests against `w` references each. -/
inductive Tree : ℕ → Type
  | leaf (v s w : ℕ) : Tree v
  | padded (v : ℕ) (n : Fin 16) (s w : ℕ) : Tree v
  | node {v₁ v₂ : ℕ} (first : Tree v₁) (second : Tree v₂) (s w : ℕ) : Tree (v₁ + v₂)

/-- The parameters of a state inverter. -/
structure StateBill : Type where
  (k r : ℕ)
  (P R ε : ℚ)

def trialsUp (I : ℚ) : ℚ := 1.5708 * root I + 1

theorem trials_le {I : ℚ} (nonneg : (0 : ℝ) ≤ I) : trials I ≤ trialsUp I := by
  rw [trials, trialsUp]; push_cast
  exact add_le_add (mul_le_mul (by linarith [Real.pi_lt_d4]) (sqrt_le_root nonneg le_rfl) (Real.sqrt_nonneg _) (by norm_num)) le_rfl

def testGates (s w length : ℕ) : ℕ := s * (w + 1) * (length + 70000000)

theorem testCost_le {s w length n : ℕ} (le : n ≤ length) : testCost s w n ≤ testGates s w length := by
  rw [testCost, testGates]; push_cast; gcongr

theorem testError_sq (s w : ℕ) : testError s w ^ 2 = 1 / (w + 1) ^ s := by
  rw [testError, ← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt (by positivity), inv_pow, one_div]

/-- A search through `I` cosets in the group of `v` points, on registers of `length` bits on which an action takes `a` gates. -/
def StateBill.cosets (b : StateBill) (I v s w a length : ℕ) : StateBill :=
  let t := trialsUp I
  ⟨b.k + s, b.r + s * w, b.P, t * (b.R + ((b.k + s) * a + testGates s w length + 2 ^ 6 * smallCost v : ℕ)),
    root (b.ε ^ 2 + 4 / I) + root (t ^ 2 / ((w + 1) ^ s : ℕ))⟩

/-- The direct product. `each` is the cost of one fingerprint for the first factor. -/
def StateBill.prod (b₁ b₂ : StateBill) (v a : ℕ) : StateBill :=
  let each := 2 * b₁.R + ((b₁.k + 1) * a + 2 * smallCost v : ℕ)
  ⟨b₁.r + b₂.k * (b₁.k + 1) + b₁.k, b₁.r + b₂.r * (b₁.k + 1), b₁.P + b₂.r * each + b₂.P, b₁.P + b₂.k * each + b₂.R + b₁.k * a + b₁.R,
    (2 * root b₂.r + 2 * root b₂.k + 1) * b₁.ε + b₂.ε⟩

def Tree.bill : {v : ℕ} → Tree v → (a length : ℕ) → StateBill
  | _, .leaf v s w, a, length => StateBill.cosets ⟨0, 0, 0, 0, 0⟩ v.factorial v (s + 1) w a length
  | _, .padded v n s w, a, length =>
    let I : ℕ := v.factorial * n.val.factorial
    ⟨s + 1, (s + 1) * w, 0, trialsUp I * ((s + 1) * a + testGates (s + 1) w length + 65 * largeCost : ℕ),
      root (4 / I) + root (trialsUp I ^ 2 / ((w + 1) ^ (s + 1) : ℕ))⟩
  | _, @Tree.node v₁ v₂ first second s w, a, length =>
    let a' := embedCost (v₁ + v₂) + a
    let b := first.bill a' length
    (b.prod (second.bill ((b.k + 1) * a') ((b.k + 1) * length)) v₁ a').cosets ((v₁ + v₂).fast_choose v₂) (v₁ + v₂) (s + 1) w a length

variable [Model] {β Γ : Type} [Register β] [Group Γ] [Register Γ] {v a length : ℕ}

theorem HasStateInverter.nonneg {ρ : Γ →* Perm β} {k r : ℕ} {P R ε : ℝ} : HasStateInverter ρ k r P R ε → 0 ≤ P
  | ⟨_, _, pre, _, hP, _⟩ => pre.cost_nonneg.trans hP

def StateBill.Pays (b : StateBill) (ρ : Γ →* Perm β) : Prop := 0 ≤ (b.ε : ℝ) ∧ 0 ≤ (b.R : ℝ) ∧ HasStateInverter ρ b.k b.r b.P b.R b.ε

theorem StateBill.Pays.cosets {b : StateBill} {ρ : Perm (Fin v) →* Perm β} {f : Γ →* Perm (Fin v)} {I : ℕ} (pays : b.Pays (ρ.comp f))
    (injective : Function.Injective f) (index : (Fintype.card (Perm (Fin v)) : ℝ) = I * Fintype.card Γ) (pos : 0 < I) (few : v ≤ 256)
    (propose : Computes (smallCost v) fun y : Perm (Fin v) × Γ => y.1 * f y.2) (acts : Acts a ρ) (short : len β ≤ length) (s w : ℕ) :
    (b.cosets I v (s + 1) w a length).Pays ρ := by
  obtain ⟨ε0, R0, inverter⟩ := pays
  have count : trials I ≤ trialsUp I := by simpa using trials_le (I := I) (by simp)
  have t0 := trials_nonneg I
  have error : √(b.ε ^ 2 + 4 / I) + trials I * testError (s + 1) w ≤ (b.cosets I v (s + 1) w a length).ε := by
    refine le_of_le_of_eq (add_le_add (sqrt_le_root (by positivity) (by push_cast; rfl)) ?_) (Rat.cast_add _ _).symm
    refine (Real.le_sqrt_of_sq_le le_rfl).trans (sqrt_le_root (sq_nonneg _) ?_)
    rw [mul_pow, testError_sq, mul_one_div]; push_cast; gcongr
  have gates : trials I * (b.R + (b.k + (s + 1 : ℕ)) * a + testCost (s + 1) w (len β) + 2 ^ 6 * smallCost v) ≤
      (b.cosets I v (s + 1) w a length).R := by
    simp only [StateBill.cosets]; push_cast
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith [testCost_le (s := s + 1) (w := w) short]) t0)
      (mul_le_mul_of_nonneg_right count (by positivity))
  exact ⟨le_trans (by unfold testError; positivity) error, le_trans (by unfold testCost; positivity) gates,
    (inverter.cosets ε0 injective index (by exact_mod_cast pos) (groupOps_small few) propose acts s.succ_pos w).mono le_rfl gates error⟩

theorem len_perm_zero : len (Perm (Fin 0)) = 0 := Nat.le_zero.1 (len_perm_le (by omega))

/-- **Every recursion tree gives a state inverter.** -/
theorem Tree.pays (T : Tree v) (few : v ≤ 256) {ρ : Perm (Fin v) →* Perm β} (acts : Acts a ρ) (short : len β ≤ length) :
    (T.bill a length).Pays ρ := by
  induction T generalizing β a length with
  | leaf v s w =>
    refine StateBill.Pays.cosets (f := (1 : Perm (Fin 0) →* _)) ⟨by simp, by simp, ?_⟩ (fun _ _ _ => Subsingleton.elim _ _)
      (by simp [Fintype.card_perm]) v.factorial_pos few ⟨0, IsProj.id.fst.hasCirc, ?_⟩ acts short s w
    · simpa [len_perm_zero] using HasStateInverter.trivial (ρ.comp (1 : Perm (Fin 0) →* _))
    · simpa [len_prod, len_perm_zero] using (groupOps_small few).inv.len_le
  | padded v n s w =>
    simp only [Tree.bill]
    generalize index : v.factorial * n.val.factorial = I
    have count : trials I ≤ trialsUp I := by simpa using trials_le (I := I) (by simp)
    have t0 := trials_nonneg I
    have error : √(4 / I) + trials I * testError (s + 1) w ≤ (root (4 / I) + root (trialsUp I ^ 2 / ((w + 1) ^ (s + 1) : ℕ)) : ℚ) := by
      refine le_of_le_of_eq (add_le_add (sqrt_le_root (by positivity) (by push_cast; rfl)) ?_) (Rat.cast_add _ _).symm
      refine (Real.le_sqrt_of_sq_le le_rfl).trans (sqrt_le_root (sq_nonneg _) ?_)
      rw [mul_pow, testError_sq, mul_one_div]; push_cast; gcongr
    have gates : trials I * ((s + 1 : ℕ) * a + testCost (s + 1) w (len β) + 65 * largeCost) ≤
        (trialsUp I * ((s + 1) * a + testGates (s + 1) w length + 65 * largeCost : ℕ) : ℚ) := by
      push_cast
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith [testCost_le (s := s + 1) (w := w) short]) t0)
        (mul_le_mul_of_nonneg_right count (by positivity))
    exact ⟨le_trans (by unfold testError; positivity) error, le_trans (by unfold testCost; positivity) gates,
      (HasStateInverter.padded few acts s.succ_pos w (by omega) index.symm).mono Rat.cast_zero.ge gates error⟩
  | @node v₁ v₂ first second s w ih₁ ih₂ =>
    have acts₁ : Acts (embedCost (v₁ + v₂) + a : ℕ) (firstFactor (ρ.comp (join v₁ v₂))) :=
      ((computes_factors few).1.reads acts).mono (Nat.cast_add _ _).ge
    have acts₂ : Acts (embedCost (v₁ + v₂) + a : ℕ) (secondFactor (ρ.comp (join v₁ v₂))) :=
      ((computes_factors few).2.reads acts).mono (Nat.cast_add _ _).ge
    refine StateBill.Pays.cosets ?_ (join_injective v₁ v₂) (Nat.choose_eq_fast_choose ▸ join_index v₁ v₂) (Nat.choose_eq_fast_choose ▸ Nat.choose_pos (by omega)) few
      (computes_propose few) acts short s w
    generalize embedCost (v₁ + v₂) + a = a' at acts₁ acts₂ ⊢
    obtain ⟨ε₁, R₁, inverter₁⟩ := ih₁ (by omega) acts₁ short
    generalize first.bill a' length = b₁ at ε₁ R₁ inverter₁ ⊢
    obtain ⟨ε₂, R₂, inverter₂⟩ := ih₂ (a := (b₁.k + 1) * a') (length := (b₁.k + 1) * length) (by omega)
      ((acts₂.onEach (b₁.k + 1)).mono (Nat.cast_mul _ _).ge) (by rw [len_fun, Fintype.card_fin]; gcongr)
    generalize second.bill _ _ = b₂ at ε₂ R₂ inverter₂ ⊢
    have P₁ := inverter₁.nonneg
    refine ⟨?_, ?_, (inverter₁.prod inverter₂ (groupOps_small (by omega)) acts₁ acts₂).mono ?_ ?_ ?_⟩ <;> simp only [StateBill.prod] <;> push_cast
    rotate_left
    · positivity
    · linarith
    · linarith
    all_goals linarith [mul_le_mul_of_nonneg_right (sqrt_natCast_le_root b₂.r) ε₁, mul_le_mul_of_nonneg_right (sqrt_natCast_le_root b₂.k) ε₁,
      mul_nonneg (Real.sqrt_nonneg b₂.r) ε₁, mul_nonneg (Real.sqrt_nonneg b₂.k) ε₁]

end EkexMemory
