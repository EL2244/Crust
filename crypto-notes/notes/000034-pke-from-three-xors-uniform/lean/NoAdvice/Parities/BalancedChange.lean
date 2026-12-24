import NoAdvice.Method.Fair
import ThreeXors.AnyPredicate.NoisyParities.WordFromNoisyBits

/-! # Computing a balanced change of a distribution

Noise is removed by a walk on distributions over words. Each step divides the words other than a most likely one into
two sets of nearly equal weight. The proof for circuits takes any such division. We order the words and search for a
threshold. A distribution is stored as the table of its numerators. -/

open scoped Classical

noncomputable section
namespace NoAdvice.Walk
open Pke Unif Finset NoisyParity

section OneDistribution
variable {W : Type} [Fintype W] [DecidableEq W] {N : ℕ}

/-- The distribution with the numerators n. -/
def share (n : W → Fin (N + 1)) (c : W) : ℝ := (n c).val / N

/-- The weight of the words in A other than t. -/
def weight (n : W → Fin (N + 1)) (t : W) (A : Finset W) : ℕ := ∑ c ∈ A.erase t, (n c).val

/-- The word t is a most likely one, and outweighs the difference between A and the rest. -/
def Balanced (n : W → Fin (N + 1)) (t : W) (A : Finset W) : Prop :=
  (∀ c, (n c).val ≤ (n t).val) ∧ weight n t A ≤ weight n t Aᶜ + (n t).val ∧ weight n t Aᶜ ≤ weight n t A + (n t).val

/-- The words in A gain their weight, the others lose it, and t makes up the difference. -/
def change (n : W → Fin (N + 1)) (t : W) (A : Finset W) (c : W) : ℤ :=
  if c = t then (weight n t Aᶜ : ℤ) - weight n t A else if c ∈ A then ((n c).val : ℤ) else -((n c).val : ℤ)

theorem sum_erase_split {R : Type} [AddCommMonoid R] (f : W → R) (t : W) (A : Finset W) :
    ∑ c ∈ A.erase t, f c + ∑ c ∈ Aᶜ.erase t, f c = ∑ c ∈ univ.erase t, f c := by
  rw [← sum_filter_add_sum_filter_not (univ.erase t) (· ∈ A)]
  congr 2 <;> ext <;> simp

/-- As the threshold moves, the difference between the two weights changes its sign in small steps. -/
theorem exists_threshold [Nonempty W] {M : ℕ} (ix : W ≃ Fin M) (n : W → Fin (N + 1)) :
    ∃ q : W × Fin (M + 1), Balanced n q.1 {c | (ix c).val < q.2.val} := by
  obtain ⟨t, -, top⟩ := univ.exists_max_image (fun c => (n c).val) univ_nonempty
  let A (j : ℕ) : Finset W := {c | (ix c).val < j}
  have total (j) : weight n t (A j) + weight n t (A j)ᶜ = weight n t univ := sum_erase_split ..
  have step (j) (lt : j < M) : weight n t (A (j + 1)) ≤ (n t).val + weight n t (A j) := by
    refine (sum_le_sum_of_subset (t := insert (ix.symm ⟨j, lt⟩) ((A j).erase t)) fun c hc => ?_).trans ?_
    · simp only [A, mem_erase, mem_filter, mem_univ, true_and, mem_insert, Equiv.eq_symm_apply, Fin.ext_iff] at hc ⊢
      exact (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hc.2)).imp id fun lt => ⟨hc.1, lt⟩
    · rw [sum_insert (by simp [A])]
      exact Nat.add_le_add_right (top _ (mem_univ _)) _
  by_contra none
  have light (j) (le : j ≤ M) : weight n t (A j) + (n t).val < weight n t (A j)ᶜ := by
    induction j with
    | zero => exact not_le.1 fun h => none ⟨(t, 0), fun c => top c (mem_univ c), by simp [weight], h⟩
    | succ j ih =>
      refine not_le.1 fun h => none ⟨(t, ⟨j + 1, by omega⟩), fun c => top c (mem_univ c), ?_, h⟩
      show weight n t (A (j + 1)) ≤ weight n t (A (j + 1))ᶜ + (n t).val
      have := ih (by omega)
      have := step j le
      have := total j
      have := total (j + 1)
      omega
  have := light M le_rfl
  rw [show A M = univ by ext; simp [A]] at this
  simp [weight] at this

variable [NeZero N]

omit [Fintype W] [DecidableEq W] in
theorem share_injective : Function.Injective (share (W := W) (N := N)) := fun n n' h => funext fun c =>
  Fin.ext (Nat.cast_injective (R := ℝ) ((div_left_inj' (Nat.cast_ne_zero.2 (NeZero.ne N))).1 (congrFun h c)))

/-- Any balanced choices for the distributions with denominator N extend to a rule for the walk. -/
theorem exists_move [Nonempty W] (t : (W → Fin (N + 1)) → W) (A : (W → Fin (N + 1)) → Finset W)
    (balanced : ∀ n, Balanced n (t n) (A n)) :
    ∃ top de, wkMove top de ∧ ∀ n, top (share n) = t n ∧ de (share n) = fun c => (change n (t n) (A n) c : ℝ) / N := by
  obtain ⟨top, de, mv⟩ := wkMove_ex (W := W)
  have pos : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  refine ⟨Function.extend share t top, Function.extend share (fun n c => (change n (t n) (A n) c : ℝ) / N) de,
    ⟨fun p c => ?_, fun p nonneg => ?_⟩, fun n => ⟨share_injective.extend_apply .., share_injective.extend_apply ..⟩⟩
  all_goals by_cases h : ∃ n : W → Fin (N + 1), share n = p
  · obtain ⟨n, rfl⟩ := h
    rw [share_injective.extend_apply]
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 ((balanced n).1 c)) pos
  · rw [Function.extend_apply' _ _ _ h]
    exact mv.1 p c
  swap
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
    exact mv.2 p nonneg
  obtain ⟨n, rfl⟩ := h
  rw [share_injective.extend_apply, share_injective.extend_apply]
  obtain ⟨-, le, ge⟩ := balanced n
  generalize t n = t, A n = A at le ge
  have zero : ∑ c, change n t A c = 0 := by
    rw [← add_sum_erase _ _ (mem_univ t), ← sum_erase_split _ t A,
      sum_congr (g := fun c => ((n c).val : ℤ)) (rfl : A.erase t = _) fun c hc => by simp_all [change],
      sum_congr (g := fun c => -((n c).val : ℤ)) (rfl : Aᶜ.erase t = _) fun c hc => by simp_all [change]]
    simp only [change, ite_true, weight, Nat.cast_sum, sum_neg_distrib]
    ring
  have small (c) : -((n c).val : ℤ) ≤ change n t A c ∧ change n t A c ≤ (n c).val := by
    unfold change
    split_ifs with same
    · subst same
      omega
    all_goals omega
  refine ⟨by rw [← sum_div, ← Int.cast_sum, zero]; simp, fun c => ⟨?_, ?_⟩, fun c ne => ?_, fun M hM c => ?_⟩
  · rw [share, ← neg_div]
    exact div_le_div_of_nonneg_right (by
      have : (0 : ℝ) ≤ (n c).val + change n t A c := by
        exact_mod_cast (show 0 ≤ ((n c).val : ℤ) + change n t A c by have := small c; omega)
      linarith) pos
  · exact div_le_div_of_nonneg_right (by exact_mod_cast (small c).2) pos
  · by_cases mem : c ∈ A <;> simp [change, ne, mem, share, neg_div]
  · obtain ⟨x, hx⟩ := hM.sum (Aᶜ.erase t)
    obtain ⟨y, hy⟩ := hM.sum (A.erase t)
    obtain ⟨w, hw⟩ := hM c
    simp only [share, ← sum_div] at hx hy hw
    simp only [change, weight]
    split_ifs
    · exact ⟨x - y, by push_cast; rw [sub_div, sub_mul, hx, hy]⟩
    · exact ⟨w, by push_cast; exact hw⟩
    · exact ⟨-w, by push_cast; rw [neg_div, neg_mul, hw]⟩

/-- The numerators after a step of relative size γ/k, in the direction s. -/
def moved (k : ℕ) (γ : ℤ) (n : W → Fin (N + 1)) (t : W) (A : Finset W) (s : F2) (c : W) : Fin (N + 1) :=
  ⟨min (((k : ℤ) * (n c).val + (if s = 0 then γ else -γ) * change n t A c).toNat / k) N,
    Nat.lt_succ_of_le (min_le_right ..)⟩

/-- If the next distribution has the denominator N too, then `moved` gives its numerators exactly. -/
theorem share_moved {k : ℕ} (pos : 0 < k) {γ : ℤ} {g : ℝ} (hg : g * k = γ) {n : W → Fin (N + 1)} {t : W}
    {A : Finset W} {s : F2} {p : W → ℝ} (hp : wkIn N p)
    (eq : ∀ c, p c = share n c + wkSg s * g * ((change n t A c : ℝ) / N)) : share (moved k γ n t A s) = p := by
  funext c
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  obtain ⟨x, hx⟩ := hp.2.2 c
  obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x by have := hx ▸ mul_nonneg (hp.1 c) N0.le; exact_mod_cast this)
  rw [Int.cast_natCast] at hx
  have le : x ≤ N := Nat.cast_le (α := ℝ) |>.1 (hx ▸ mul_le_of_le_one_left N0.le (hp.le_one c))
  have exact : (k : ℤ) * (n c).val + (if s = 0 then γ else -γ) * change n t A c = (k * x : ℕ) := by
    have cast {x y : ℤ} (eq : (x : ℝ) = y) : x = y := by exact_mod_cast eq
    apply cast
    have := N0.ne'
    have sign : (((if s = 0 then γ else -γ) : ℤ) : ℝ) = wkSg s * (g * k) := by unfold wkSg; split_ifs <;> simp [hg]
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, sign]
    push_cast
    rw [← hx, eq, share]
    field_simp
  rw [share, moved]
  simp only [exact, Int.toNat_natCast, Nat.mul_div_cancel_left _ pos, min_eq_left le]
  rw [← hx, mul_div_cancel_right₀ _ N0.ne']

end OneDistribution

variable {α : Type} {e : α → Unif.Tree} {W : α → Type} [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, DecidableEq (W a)]
  {N : α → ℕ} {n : ∀ a, W a → Fin (N a + 1)} {t : ∀ a, W a} {A : ∀ a, Finset (W a)}

/-- A balanced division is found by search. -/
theorem exists_balanced [∀ a, Nonempty (W a)] (hn : PTime e n) :
    ∃ (t : ∀ a, W a) (A : ∀ a, Finset (W a)), PTime e t ∧ PTime e A ∧ ∀ a, Balanced (n a) (t a) (A a) := by
  have hW := hn.listed
  obtain ⟨ix, hix, -⟩ := hW.exists_equivFin
  have := hix.unlam
  obtain ⟨q, hq, balanced⟩ := PDec.exists_ptime (e := e)
    (p := fun a (q : W a × Fin (Fintype.card (W a) + 1)) => Balanced (n a) q.1 {c | (ix a c).val < q.2.val})
    (by ptime) (by unfold Balanced weight; ptime) fun a => exists_threshold (ix a) (n a)
  exact ⟨_, _, hq.fst, by ptime, balanced⟩

@[ptime] theorem ptime_moved (k : ℕ) (γ : ℤ) {s : α → F2} (hN : PTime e N) (hn : PTime e n) (ht : PTime e t)
    (hA : PTime e A) (hs : PTime e s) : PTime e fun a => moved k γ (n a) (t a) (A a) (s a) := by
  have hW := hn.listed
  unfold moved change weight
  ptime

/-- A table of numerators is sampled by throwing one die with N sides. -/
theorem exists_sampler [∀ a, NeZero (N a)] (hN : PTime e N) (hn : PTime e n) (ht : PTime e t) :
    ∃ draw : ∀ a, Fin (N a) → W a, PTime e draw ∧
      ∀ a, wkIn (N a) (share (n a)) → ∀ c, ((unif (Fin (N a))).pr fun θ => draw a θ = c) = share (n a) c := by
  have hW := hn.listed
  obtain ⟨φ, hφ⟩ := Listed.exists_equiv (e := sub e fun a => N a = ∑ c, (n a c).val) (ι := fun p => Fin (N p.1))
    (κ := fun p => Σ c : W p.1, Fin (n p.1 c).val) (by ptime) (by ptime) fun p => by simpa using p.2
  refine ⟨fun a => if h : N a = ∑ c, (n a c).val then fun θ => (φ ⟨a, h⟩ θ).1 else fun _ => t a,
    .dite (by ptime) (.lam (by ptime) hφ.unlam.sigmaFst) (by ptime), fun a hp c => ?_⟩
  have N0 : (N a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  have total : N a = ∑ c, (n a c).val := by
    have := hp.2.1
    simp only [share] at this
    rw [← sum_div, div_eq_iff N0, one_mul] at this
    exact_mod_cast this.symm
  simp only [dite_eq_left total]
  rw [pr_unif, Fintype.card_fin, share]
  congr 2
  rw [← Fintype.card_fin (n a c).val, ← card_univ, ← card_image_of_injective univ
    (f := fun i => (φ ⟨a, total⟩).symm ⟨c, i⟩) ((Equiv.injective _).comp (sigma_mk_injective (i := c)))]
  congr 1
  ext θ
  simp only [mem_filter, mem_univ, true_and, mem_image, Equiv.symm_apply_eq]
  exact ⟨by rintro rfl; exact ⟨_, rfl⟩, fun ⟨i, h⟩ => by rw [← h]⟩

end NoAdvice.Walk
