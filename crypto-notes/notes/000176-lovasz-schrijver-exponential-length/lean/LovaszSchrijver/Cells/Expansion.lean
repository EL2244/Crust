import LovaszSchrijver.Cells.System

/-!
# Averages over cells are conical juntas, up to an additive error (Lemma 4.3)

The rows, like the columns, form a product with one factor for each coordinate of the cube, and a frame picks out two
subsets of each factor. A function that is fixed before the frame has nearly the same average on both subsets. So if we
average it over one factor and write

    f_b = min (f₀, f₁) + (f_b - min (f₀, f₁)),

then the first term does not depend on the bit `b`, and the second is small. Both are nonnegative, and we go on to the next
factor with each of them. The error collects the terms that have been small more than `k` times.
-/

noncomputable section

namespace LSLowerBound
open Finset
variable {ι ι' α Ω Y : Type}

namespace Expansion

/-! ## Juntas -/

/-- A conical junta of degree less than `k`. -/
def JuntaBelow : ℕ → ((ι → Bool) → ℝ) → Prop
  | 0, J => ∀ σ, J σ = 0
  | k + 1, J => ConicalJunta k J

theorem junta_comp {k : ℕ} {J : (ι' → Bool) → ℝ} (h : ConicalJunta k J) (e : ι' → ι) :
    ConicalJunta k fun σ : ι → Bool => J fun i => σ (e i) := by
  classical
  induction h with
  | piece U hU hf h0 =>
    exact .piece (U.image e) (card_image_le.trans hU) (fun σ τ h => hf fun i hi => h _ (mem_image_of_mem e hi))
      fun _ => h0 _
  | add _ _ hf hg => exact hf.add hg

theorem junta_fix {k : ℕ} {J : (ι → Bool) → ℝ} (h : ConicalJunta k J) (i : ι) (b : Bool) :
    ConicalJunta (k + 1) fun σ => if σ i = b then J σ else 0 := by
  classical
  induction h with
  | piece U hU hf h0 =>
    refine .piece (insert i U) ((card_insert_le ..).trans (by omega)) (fun σ τ h => ?_) fun σ => ite_nonneg (h0 σ) le_rfl
    simp only [h i (mem_insert_self ..), hf fun j hj => h j (mem_insert_of_mem hj)]
  | add _ _ hf hg => simpa only [ite_add_ite, add_zero] using hf.add hg

/-- Looking at one more bit raises the degree by one. -/
theorem junta_query {k : ℕ} {J : Bool → (ι' → Bool) → ℝ} (h : ∀ b, JuntaBelow k (J b)) (i : ι) (e : ι' → ι) :
    ConicalJunta k fun σ : ι → Bool => J (σ i) fun j => σ (e j) := by
  cases k with
  | zero => simpa only [show ∀ b σ, J b σ = 0 from h] using ConicalJunta.const le_rfl
  | succ k =>
    convert (junta_fix (junta_comp (h false) e) i false).add (junta_fix (junta_comp (h true) e) i true) using 1
    funext σ
    cases σ i <;> simp

/-! ## Splitting off one factor -/

section Split
variable [DecidableEq ι] (i₀ : ι)

/-- The tuple with `a` at the coordinate `i₀` and `x` at the others. -/
def join (a : α) (x : {i // i ≠ i₀} → α) : ι → α := (Equiv.funSplitAt i₀ α).symm (a, x)

@[simp] theorem join_self (a : α) (x : {i // i ≠ i₀} → α) : join i₀ a x i₀ = a := by simp [join]

@[simp] theorem join_other (a : α) (x : {i // i ≠ i₀} → α) (i : {i // i ≠ i₀}) : join i₀ a x i = x i := by
  simp [join, i.2]

theorem ex_pi_join [Finite ι] (μ : ι → Law α) (f : (ι → α) → ℝ) :
    (Law.pi μ).ex f = (Law.pi fun i : {i // i ≠ i₀} => μ i).ex fun x => (μ i₀).ex fun a => f (join i₀ a x) := by
  rw [Law.ex_pi_update μ i₀, ← Law.pi_map_comp μ (Subtype.val_injective (p := (· ≠ i₀))), Law.ex_map]
  refine Law.ex_congr _ fun x => Law.ex_congr _ fun a => congrArg f (funext fun i => ?_)
  simp [join, Function.update_apply]

theorem ex_unif_join [Finite ι] [Finite α] [Nonempty α] (f : (ι → α) → ℝ) :
    (unif (ι → α)).ex f = (unif ({i // i ≠ i₀} → α)).ex fun x => (unif α).ex fun a => f (join i₀ a x) := by
  rw [unif_fun, unif_fun]
  exact ex_pi_join i₀ _ f

end Split

/-- The triangle inequality for mean squares. -/
theorem ex_add_sq_le {μ : Law α} {f g : α → ℝ} {p q m : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : 0 ≤ m)
    (hf : (μ.ex fun a => f a ^ 2) ≤ p ^ 2 * m) (hg : (μ.ex fun a => g a ^ 2) ≤ q ^ 2 * m) :
    (μ.ex fun a => (f a + g a) ^ 2) ≤ (p + q) ^ 2 * m := by
  have cross : (μ.ex fun a => f a * g a) ≤ p * q * m :=
    (abs_le_of_sq_le_sq' (((μ.ex_mul_sq_le f g).trans
      (mul_le_mul hf hg (μ.ex_nonneg _ fun _ => sq_nonneg _) (by positivity))).trans_eq (by ring)) (by positivity)).2
  simp only [add_sq, mul_assoc, Law.ex_add, Law.ex_const_mul]
  linarith

end Expansion

/-! ## The induction on factors -/

variable [Finite Ω] [Nonempty Ω] [Finite Y] [Nonempty Y]

/-- The frame `ω` of one factor encodes the bit `b` by the law `c ω b`. Each encoding is uniform on average, and a fixed
function can hardly tell the two apart (equation (4.3)). -/
structure HidesBit (c : Ω → Bool → Law Y) (γ : ℝ) : Prop where
  nonneg : 0 ≤ γ
  unbiased : ∀ b f, ((unif Ω).ex fun ω => (c ω b).ex f) = (unif Y).ex f
  close : ∀ f, ((unif Ω).ex fun ω => ((c ω false).ex f - (c ω true).ex f) ^ 2) ≤ γ ^ 2 * (unif Y).ex fun y => f y ^ 2

variable {c : Ω → Bool → Law Y} {γ : ℝ}

namespace Expansion

/-- With factors indexed by `ι`, there are expansions of degree less than `k` whose error has relative size `β`. -/
def Expands (c : Ω → Bool → Law Y) (ι : Type) [Finite ι] (k : ℕ) (β : ℝ) : Prop :=
  ∀ f : (ι → Y) → ℝ, (∀ y, 0 ≤ f y) → ∃ J : (ι → Ω) → (ι → Bool) → ℝ,
    (∀ ω, JuntaBelow k (J ω)) ∧ (∀ ω σ, J ω σ ≤ (Law.pi fun i => c (ω i) (σ i)).ex f) ∧
    ∀ σ, ((unif (ι → Ω)).ex fun ω => ((Law.pi fun i => c (ω i) (σ i)).ex f - J ω σ) ^ 2) ≤
      β ^ 2 * (unif (ι → Y)).ex fun y => f y ^ 2

theorem _root_.LSLowerBound.HidesBit.unbiased_pi (h : HidesBit c γ) [Finite ι] (σ : ι → Bool) (f : (ι → Y) → ℝ) :
    ((unif (ι → Ω)).ex fun ω => (Law.pi fun i => c (ω i) (σ i)).ex f) = (unif (ι → Y)).ex f := by
  have one (b) : ((unif Ω).bind fun ω => c ω b) = unif Y := Law.ext' (h.unbiased b)
  have all := Law.pi_bind (fun _ : ι => unif Ω) fun i ω => c ω (σ i)
  simp only [one] at all
  rw [unif_fun, unif_fun]
  exact (congrArg (·.ex f) all).symm

/-- If everything counts as error, the bound is Jensen's inequality. -/
theorem expands_zero (h : HidesBit c γ) [Finite ι] : Expands c ι 0 1 := fun f hf =>
  ⟨fun _ _ => 0, fun _ _ => rfl, fun _ _ => Law.ex_nonneg _ _ hf, fun σ => by
    rw [one_pow, one_mul, ← h.unbiased_pi σ]
    exact Law.ex_mono _ fun ω => by simpa only [sub_zero] using Law.ex_sq_le _ f⟩

/-- If there are no factors, there is no error. -/
theorem expands_empty [Finite ι] [IsEmpty ι] (k : ℕ) : Expands c ι (k + 1) 0 := fun f hf =>
  ⟨fun ω σ => (Law.pi fun i => c (ω i) (σ i)).ex f,
    fun ω => .piece ∅ (by simp) (fun σ τ _ => by rw [Subsingleton.elim σ τ]) fun _ => Law.ex_nonneg _ _ hf,
    fun _ _ => le_rfl, by simp⟩

/-- One more factor. -/
theorem expands_step (h : HidesBit c γ) [Finite ι] (i₀ : ι) {k : ℕ} {β β' : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (full : Expands c {i // i ≠ i₀} (k + 1) β) (lower : Expands c {i // i ≠ i₀} k β') :
    Expands c ι (k + 1) (β * 1 + β' * γ) := by
  classical
  intro f hf
  let avg (a b y) := (c a b).ex fun y₀ => f (join i₀ y₀ y)
  let common (a y) := min (avg a false y) (avg a true y)
  let excess (a b y) := avg a b y - common a y
  have avg_nonneg (a b y) : 0 ≤ avg a b y := Law.ex_nonneg _ _ fun _ => hf _
  have common_nonneg (a y) : 0 ≤ common a y := le_min (avg_nonneg ..) (avg_nonneg ..)
  have split (ω : ι → Ω) (σ : ι → Bool) : (Law.pi fun i => c (ω i) (σ i)).ex f =
      (Law.pi fun i : {i // i ≠ i₀} => c (ω i) (σ i)).ex (common (ω i₀)) +
      (Law.pi fun i : {i // i ≠ i₀} => c (ω i) (σ i)).ex (excess (ω i₀) (σ i₀)) := by
    rw [ex_pi_join i₀, ← Law.ex_add]
    exact Law.ex_congr _ fun y => (add_sub_cancel ..).symm
  choose J junta below error using fun a => full (common a) (common_nonneg a)
  choose J' junta' below' error' using fun a b => lower (excess a b) fun y => by cases b <;> simp [excess, common]
  refine ⟨fun ω σ => J (ω i₀) (ω ·) (σ ·) + J' (ω i₀) (σ i₀) (ω ·) (σ ·),
    fun ω => (junta_comp (junta _ _) Subtype.val).add (junta_query (fun b => junta' (ω i₀) b (ω ·)) i₀ Subtype.val),
    fun ω σ => (add_le_add (below ..) (below' ..)).trans_eq (split ω σ).symm, fun σ => ?_⟩
  -- The error of a term is bounded by its size, and its size by that of `f`.
  have bound {e : Ω → ({i // i ≠ i₀} → Ω) → ℝ} {F : Ω → ({i // i ≠ i₀} → Y) → ℝ} {p q : ℝ}
      (he : ∀ a, ((unif _).ex fun ω => e a ω ^ 2) ≤ p ^ 2 * (unif _).ex fun y => F a y ^ 2)
      (hF : ∀ y, ((unif Ω).ex fun a => F a y ^ 2) ≤ q ^ 2 * (unif Y).ex fun y₀ => f (join i₀ y₀ y) ^ 2) :
      ((unif (ι → Ω)).ex fun ω => e (ω i₀) (ω ·) ^ 2) ≤ (p * q) ^ 2 * (unif (ι → Y)).ex fun y => f y ^ 2 := by
    rw [ex_unif_join i₀, ex_unif_join i₀ fun y => f y ^ 2, Law.ex_comm]
    simp only [join_self, join_other]
    refine (Law.ex_mono _ he).trans ?_
    rw [Law.ex_const_mul, Law.ex_comm, mul_pow, mul_assoc, ← Law.ex_const_mul _ (q ^ 2)]
    exact mul_le_mul_of_nonneg_left (Law.ex_mono _ hF) (sq_nonneg p)
  have first := bound (q := 1) (fun a => error a (σ ·)) fun y => by
    rw [one_pow, one_mul, ← h.unbiased false]
    exact Law.ex_mono _ fun a => (pow_le_pow_left₀ (common_nonneg a y) (min_le_left ..) 2).trans (Law.ex_sq_le ..)
  have second := bound (q := γ) (fun a => error' a (σ i₀) (σ ·)) fun y => by
    refine le_trans (Law.ex_mono _ fun a => ?_) (h.close _)
    change (avg a (σ i₀) y - min (avg a false y) (avg a true y)) ^ 2 ≤ (avg a false y - avg a true y) ^ 2
    have := sq_nonneg (avg a false y - avg a true y)
    rw [min_def]
    cases σ i₀ <;> split_ifs <;> linarith
  refine le_of_eq_of_le (Law.ex_congr _ fun ω => ?_)
    (ex_add_sq_le (by positivity) (mul_nonneg hβ' h.nonneg) (Law.ex_nonneg _ _ fun _ => sq_nonneg _) first second)
  rw [split, add_sub_add_comm]

/-- The errors obey Pascal's rule. -/
theorem expands_choose (h : HidesBit c γ) (n : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ k, Expands c ι k (n.choose k * γ ^ k) := by
  classical
  induction n with
  | zero =>
    rintro ι _ empty (_ | k)
    · simpa using expands_zero h
    · have := Fintype.card_eq_zero_iff.1 empty
      simpa using expands_empty k
  | succ n ih =>
    rintro ι _ card (_ | k)
    · simpa using expands_zero h
    obtain ⟨i₀⟩ := Fintype.card_pos_iff (α := ι).1 (by omega)
    have rest := ih {i // i ≠ i₀} (by simp [card])
    have := h.nonneg
    convert expands_step h i₀ (by positivity) (by positivity) (rest (k + 1)) (rest k) using 1
    rw [Nat.choose_succ_succ]
    push_cast
    ring

end Expansion

/-- **Lemma 4.3.** A product of factors that hide their bits expands in juntas. -/
theorem HidesBit.expandsInJuntas (h : HidesBit c γ) [Fintype ι] {k : ℕ} {ε : ℝ}
    (hε : ((Fintype.card ι).choose (k + 1) * γ ^ (k + 1)) ^ 2 ≤ ε) :
    ExpandsInJuntas (fun (ω : ι → Ω) σ => Law.pi fun i => c (ω i) (σ i)) k ε := fun f hf =>
  let ⟨J, junta, below, error⟩ := Expansion.expands_choose h _ ι rfl (k + 1) f hf
  ⟨J, junta, below, fun σ => (error σ).trans (mul_le_mul_of_nonneg_right hε (Law.ex_nonneg _ _ fun _ => sq_nonneg _))⟩

end LSLowerBound
