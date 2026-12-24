import Vrf.Qrom.Proof.Samples.Weights
/-! # Samples, part two: the true oracle, with closed and open points

A table holds a sample or nothing at each point. `turn` exchanges the empty point with the state of a fresh sample. -/
noncomputable section
namespace Vrf.Qrom.Samples
open Classical Finset Function Matrix
set_option linter.unusedSectionVars false
variable {J X Y B : Type} [Fintype J] [Fintype X] [Fintype Y] [Fintype B] (p : Y → ℝ)

def w₀ : Option Y → ℝ | none => 1 | some y => p y
def wt (ρ : J → Option Y) : ℝ := ∏ j, w₀ p (ρ j)
/-- The weight of a table beside a basis state. -/
def wt₂ (a : (J → Option Y) × B) : ℝ := wt p a.1
theorem wt_nonneg {p : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (ρ : J → Option Y) : 0 ≤ wt p ρ :=
  prod_nonneg fun j _ => by cases ρ j <;> simp [w₀, hp]
theorem wt_perm (ρ : J → Option Y) (τ : Equiv.Perm J) : wt p (ρ ∘ τ) = wt p ρ := Equiv.prod_comp τ fun j => w₀ p (ρ j)
def turn : Matrix (Option Y) (Option Y) ℂ
  | none, none => 0
  | none, some y => p y
  | some _, none => 1
  | some y, some y' => (if y = y' then 1 else 0) - p y'
def tens (k : X → Matrix (Option Y) (Option Y) ℂ) : Matrix (X → Option Y) (X → Option Y) ℂ := fun D D' => ∏ x, k x (D x) (D' x)
theorem tens_mul (k k' : X → Matrix (Option Y) (Option Y) ℂ) : tens k * tens k' = tens fun x => k x * k' x := by
  ext D D'
  simp only [tens, Matrix.mul_apply, ← prod_mul_distrib]
  rw [prod_univ_sum, Fintype.piFinset_univ]
theorem tens_ne {k : X → Matrix (Option Y) (Option Y) ℂ} {D D'} (h : tens k D D' ≠ 0) {x} (hx : k x = 1) : D x = D' x := by
  by_contra c
  exact h (prod_eq_zero (mem_univ x) (by rw [hx, one_apply_ne c]))
theorem tens_single (x : X) (M : Matrix (Option Y) (Option Y) ℂ) (g : (X → Option Y) → ℂ) (D) :
    (tens (update 1 x M) *ᵥ g) D = ∑ b, M (D x) b * g (update D x b) := by
  symm
  refine sum_of_injOn (fun b => update D x b) (fun b _ b' _ e => update_injective D x e) (fun _ _ => mem_univ _) (fun D' _ h => ?_) fun b _ => ?_
  · refine mul_eq_zero_of_left (by_contra fun c => h ⟨D' x, by simp, funext fun x' => ?_⟩) _
    by_cases e : x' = x
    · subst e; simp
    · simpa [update_of_ne e] using tens_ne c (x := x') (by simp [update_of_ne e])
  · congr 1
    show _ = ∏ x', update (1 : X → Matrix (Option Y) (Option Y) ℂ) x M x' (D x') (update D x b x')
    rw [prod_eq_single x (fun x' _ e => by simp [update_of_ne e]) (by simp)]; simp
variable {p} (one : ∑ y, p y = 1)
include one
theorem one' : ∑ y, (p y : ℂ) = 1 := by rw [← Complex.ofReal_sum, one]; simp
theorem turn_turn : turn p * turn p = 1 := by
  ext a b
  rcases a with _ | a <;> rcases b with _ | b <;>
    simp [Matrix.mul_apply, Fintype.sum_option, turn, mul_sub, sub_mul, sum_sub_distrib, one' one, ← sum_mul, one_apply]
theorem turn_keeps : (turn p)ᴴ * diagonal (fun a => (w₀ p a : ℂ)) * turn p = diagonal fun a => (w₀ p a : ℂ) := by
  have sym : (turn p)ᴴ * diagonal (fun a => (w₀ p a : ℂ)) = diagonal (fun a => (w₀ p a : ℂ)) * turn p := by
    ext a b
    rcases a with _ | a <;> rcases b with _ | b <;> simp [turn, w₀]
    by_cases e : a = b
    · subst e; simp [mul_comm]
    · simp [e, Ne.symm e, mul_comm]
  rw [sym, Matrix.mul_assoc, turn_turn one, Matrix.mul_one]
theorem pow_keeps (N : ℕ) : (turn p ^ N)ᴴ * diagonal (fun a => (w₀ p a : ℂ)) * turn p ^ N = diagonal fun a => (w₀ p a : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, conjTranspose_mul]
    calc _ = (turn p)ᴴ * ((turn p ^ N)ᴴ * diagonal (fun a => (w₀ p a : ℂ)) * turn p ^ N) * turn p := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [ih, turn_keeps one]
theorem sq_tens (N : X → ℕ) (g : (X → Option Y) → ℂ) : sq (wt p) (tens (fun x => turn p ^ N x) *ᵥ g) = sq (wt p) g := by
  have d : tens (fun _ : X => diagonal fun a => (w₀ p a : ℂ)) = diagonal fun D => (wt p D : ℂ) := by
    ext D D'
    by_cases e : D = D'
    · subst e; simp [tens, wt]
    · obtain ⟨x, hx⟩ := ne_iff.1 e
      rw [diagonal_apply_ne _ e]
      exact prod_eq_zero (mem_univ x) (diagonal_apply_ne _ hx)
  have f (g : (X → Option Y) → ℂ) : (sq (wt p) g : ℂ) = star g ⬝ᵥ (diagonal fun D => (wt p D : ℂ)) *ᵥ g := by
    simp only [sq, dotProduct, mulVec_diagonal, Complex.ofReal_sum, Pi.star_apply]
    refine sum_congr rfl fun z _ => ?_
    rw [Complex.sq_norm, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, mul_left_comm]; rfl
  have c : (tens fun x => turn p ^ N x)ᴴ = tens fun x => (turn p ^ N x)ᴴ := by
    ext D D'; simp only [tens, conjTranspose_apply, star_prod]
  apply Complex.ofReal_injective
  rw [f, f, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, c, ← d, tens_mul, tens_mul]
  simp only [pow_keeps one]
omit one

variable (p) in
/-- The state with the point `x` turned `N z x + 1` times: closed if `N z x` is even, and open if it is odd. -/
def cmp (N : B → X → ℕ) (g : (X → Option Y) × B → ℂ) (a : (X → Option Y) × B) : ℂ :=
  (tens (fun x => turn p ^ (N a.2 x + 1)) *ᵥ fun D => g (D, a.2)) a.1
theorem sq_cmp (one : ∑ y, p y = 1) (N : B → X → ℕ) (g) : sq (wt₂ p) (cmp p N g) = sq (wt₂ p) g := by
  simp only [sq, Fintype.sum_prod_type_right]
  exact sum_congr rfl fun z _ => sq_tens one (fun x => N z x + 1) fun D => g (D, z)
theorem cmp_congr (one : ∑ y, p y = 1) {N N' : B → X → ℕ} (h : ∀ z x, N z x = N' z x ∨ N z x = N' z x + 2) (g) :
    cmp p N g = cmp p N' g := by
  funext a
  unfold cmp
  congr 2
  funext x
  rcases h a.2 x with e | e <;> rw [e]
  rw [add_right_comm, pow_add, pow_two, turn_turn one, mul_one]
/-- One more turn at the point that `q` names. -/
theorem cmp_succ (N : B → X → ℕ) (q : B → Option X) (g) (D : X → Option Y) (z : B) :
    cmp p (fun z x => N z x + if q z = some x then 1 else 0) g (D, z) =
      (q z).elim (cmp p N g (D, z)) fun x => ∑ b, turn p (D x) b * cmp p N g (update D x b, z) := by
  cases e : q z with
  | none => simp [cmp, e]
  | some x =>
    simp only [cmp, Option.elim]
    rw [← tens_single, mulVec_mulVec, tens_mul]
    congr 2
    funext x'
    by_cases c : x' = x
    · subst c; simp [e, pow_succ']
    · simp [e, update_of_ne c, Ne.symm c]
variable (p) in
/-- At most `k` points outside `A` hold a sample. -/
def Sparse (A : B → Finset X) (k : ℕ) (N : B → X → ℕ) (g : (X → Option Y) × B → ℂ) : Prop :=
  ∀ D z, cmp p N g (D, z) ≠ 0 → #{x | x ∉ A z ∧ (D x).isSome} ≤ k
theorem Sparse.move (one : ∑ y, p y = 1) {A : B → Finset X} {k N N' g} (h : Sparse p A k N g) (e : ∀ z x, x ∉ A z → N z x = N' z x) :
    Sparse p A k N' g := by
  intro D z nz
  have : cmp p N' g (D, z) = (tens (fun x => if x ∈ A z then turn p ^ (N' z x + N z x) else 1) *ᵥ fun D => cmp p N g (D, z)) D := by
    simp only [cmp]
    rw [show (fun D => (tens (fun x => turn p ^ (N z x + 1)) *ᵥ fun D => g (D, z)) D) = _ from rfl, mulVec_mulVec, tens_mul]
    congr 2
    funext x
    by_cases c : x ∈ A z
    · rw [if_pos c, ← pow_add, show N' z x + N z x + (N z x + 1) = 2 * N z x + (N' z x + 1) by ring, pow_add _ (2 * _), pow_mul,
        pow_two, turn_turn one, one_pow, one_mul]
    · rw [if_neg c, one_mul, e z x c]
  rw [this] at nz
  obtain ⟨D', -, nz⟩ := exists_ne_zero_of_sum_ne_zero nz
  refine le_of_eq_of_le (congrArg _ (filter_congr fun x _ => and_congr_right fun c => ?_)) (h D' z (right_ne_zero_of_mul nz))
  rw [tens_ne (left_ne_zero_of_mul nz) (if_neg c)]
theorem Sparse.grow {A : B → Finset X} {k N} {g : (X → Option Y) × B → ℂ} (h : Sparse p (fun _ => ∅) k N g) : Sparse p A k N g :=
  fun D z nz => (card_le_card fun x => by simp +contextual).trans (h D z nz)
theorem Sparse.shut {A : B → Finset X} {k j N} {g : (X → Option Y) × B → ℂ} (h : Sparse p A k N g) (hA : ∀ z, #(A z) ≤ j) :
    Sparse p (fun _ => ∅) (k + j) N g := fun D z nz =>
  (card_le_card (t := univ.filter (fun x => x ∉ A z ∧ (D x).isSome) ∪ A z) fun x => by by_cases c : x ∈ A z <;> simp [c]).trans
    ((card_union_le _ _).trans (add_le_add (h D z nz) (hA z)))
/-- An operation that reads the table at open points alone, and keeps the choice of points, acts on each table by itself. -/
theorem cmp_open (one : ∑ y, p y = 1) {A : B → Finset X} {N : B → X → ℕ} (hN : ∀ z, ∀ x ∈ A z, N z x = 1) (c : (X → Option Y) → B → ℂ)
    (π : (X → Option Y) → B → B) (hπ : ∀ D z, N (π D z) = N z)
    (loc : ∀ D D' z, (∀ x ∈ A z, D x = D' x) → c D z = c D' z ∧ π D z = π D' z) (g) (D z) :
    cmp p N (fun a => c a.1 a.2 * g (a.1, π a.1 a.2)) (D, z) = c D z * cmp p N g (D, π D z) := by
  simp only [cmp, mulVec, dotProduct, hπ, mul_sum]
  refine sum_congr rfl fun D' _ => ?_
  by_cases nz : tens (fun x => turn p ^ (N z x + 1)) D D' = 0
  · simp [nz]
  · obtain ⟨e, e'⟩ := loc D D' z fun x hx => tens_ne nz (by rw [hN z x hx, pow_two, turn_turn one])
    rw [e, e', mul_left_comm]
end Vrf.Qrom.Samples
