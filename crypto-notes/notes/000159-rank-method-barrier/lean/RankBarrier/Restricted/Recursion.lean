import RankBarrier.Amplification
import RankBarrier.Restricted.Products

/-!
# One tuple of each degree attains half of the rank (Proposition 7.3)

The recursion (7.1) computes one tuple `Z_e` of each degree from those of lower degree. The level `e` has its own slots in
each of the lower tuples, from which it reads the factors of its `L` products.

To find an input with large rank we start from the top, with all of `Z₁, …, Z_d` independent, and impose the recursion one
level at a time. By amplification, `Z_e` can be replaced with a sum of `L` products at a small loss. Their factors are then
stored in the slots of the level `e`, which no higher level reads.

We allow every level the same loss `1/2d`, and bound the degree in `Z_e` by `d`. The paper's finer choice gives a smaller
polynomial.
-/

noncomputable section

namespace RankBarrier

open Finset

/-- The slots of a tuple: one for each level `e ≤ d`, each of `L` products, and each of the two factors. -/
abbrev Slots (m d L : ℕ) := Packing m (Fin (d + 1) × Fin L × Bool)

namespace Slots

variable {F : Type} [Field F] {m n d L e k : ℕ} (π : Slots m d L) {Z Z' : ℕ → WordTuple F m n}

local notation "E" l:max => tuples m 4 (wordSpace F n l)

/-- The projections `π_(e,j)` and `π'_(e,j)`. -/
def read (e : ℕ) (j : Fin L) (left : Bool) : WordTuple F m n →ₗ[F] WordTuple F m n := π.proj F (.ofNat _ e, j, left)

/-- The right side of the recursion (7.1). -/
def next (Z : ℕ → WordTuple F m n) (e : ℕ) : WordTuple F m n :=
  ∑ l ∈ Ioo 0 e, ∑ j, π.read e j true (Z l) * π.read e j false (Z (e - l))

/-- Take `Z₁, …, Z_k` as given, and compute the higher tuples by the recursion. -/
def run (k : ℕ) (Z : ℕ → WordTuple F m n) (e : ℕ) : WordTuple F m n :=
  if e ≤ k then Z e else π.next (fun l => if l < e then run k Z l else 0) e

/-- The level `e` reads only its own slots, in the lower tuples. -/
theorem next_congr (h : ∀ l, 0 < l → l < e → ∀ j left, π.read e j left (Z l) = π.read e j left (Z' l)) :
    π.next Z e = π.next Z' e :=
  sum_congr rfl fun l hl => sum_congr rfl fun j _ => by
    rw [mem_Ioo] at hl
    rw [h l hl.1 hl.2, h (e - l) (by omega) (by omega)]

theorem run_of_le (h : e ≤ k) : π.run k Z e = Z e := by rw [run, ite_eq_left h]

theorem run_of_lt (h : k < e) : π.run k Z e = π.next (π.run k Z) e := by
  rw [run, ite_eq_right h.not_ge]
  exact π.next_congr fun l _ hl _ _ => by rw [ite_eq_left hl]

theorem run_congr (h : ∀ l, 0 < l → l ≤ k → Z l = Z' l) (he : 0 < e) : π.run k Z e = π.run k Z' e := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    obtain low | high := le_or_gt e k
    · rw [π.run_of_le low, π.run_of_le low, h e he low]
    · rw [π.run_of_lt high, π.run_of_lt high]
      exact π.next_congr fun l pos lt _ _ => by rw [ih l lt pos]

theorem run_one_mem {Z₁ : WordTuple F m n} (hZ : Z₁ ∈ E 1) (he : 0 < e) : π.run 1 (fun _ => Z₁) e ∈ E e := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    obtain low | high := le_or_gt e 1
    · rwa [π.run_of_le low, le_antisymm low he]
    · rw [π.run_of_lt high]
      refine Submodule.sum_mem _ fun l hl => Submodule.sum_mem _ fun j _ => ?_
      have ⟨pos, lt⟩ := mem_Ioo.1 hl
      exact wordProducts_subset
        ⟨l, hl, _, π.proj_mem _ (ih l lt pos), _, π.proj_mem _ (ih (e - l) (by omega) (by omega)), rfl⟩

/-- Property (i) of the paper: if each given `Z_l` has degree at most `l` in some parameters, so does each computed one. -/
theorem isPolyMap_run {ι : Type} {Z : (ι → F) → ℕ → WordTuple F m n} (h : ∀ l, 0 < l → IsPolyMap l (Z · l)) (he : 0 < e) :
    IsPolyMap e fun ξ => π.run k (Z ξ) e := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    obtain low | high := le_or_gt e k
    · exact (h e he).congr fun _ => (π.run_of_le low).symm
    · refine .congr (.sum fun l hl => .sum fun j _ => ?_) fun _ => (π.run_of_lt high).symm
      have ⟨pos, lt⟩ := mem_Ioo.1 hl
      exact (((ih l lt pos).map (π.read e j true)).map₂ ((ih (e - l) (by omega) (by omega)).map (π.read e j false))
        (.mul F _)).mono (by omega)

/-- `Z` and `Z'` differ only in the slots of the level `e`. -/
def AgreeOutside (e : ℕ) (Z Z' : ℕ → WordTuple F m n) : Prop :=
  ∀ e' ≤ d, e' ≠ e → ∀ l j left, π.read e' j left (Z' l) = π.read e' j left (Z l)

/-- The factors of any sum of `L` products can be stored in the slots of the level `e`. -/
theorem exists_next_eq (hZ : ∀ l, Z l ∈ E l) (two_le : 2 ≤ e) (le_d : e ≤ d) {f : WordTuple F m n}
    (hf : f ∈ sums L (wordProducts F m n e)) : ∃ Z', (∀ l, Z' l ∈ E l) ∧ π.AgreeOutside e Z Z' ∧ π.next Z' e = f := by
  obtain ⟨product, mem, rfl⟩ := exists_fin_of_mem_sums (zero_mem_wordProducts two_le) hf
  choose cut hcut P hP Q hQ hPQ using mem
  let factor (l : ℕ) (j : Fin L) : Bool → WordTuple F m n
    | true => if cut j = l then P j else 0
    | false => if e - cut j = l then Q j else 0
  have factor_mem (l j left) : factor l j left ∈ tuples m 2 (wordSpace F n l) := by
    cases left <;> dsimp only [factor] <;> split
    exacts [by subst l; exact hQ j, zero_mem _, by subst l; exact hP j, zero_mem _]
  choose Z' hZ' reads using fun l => π.exists_proj_eq (S := wordSpace F n l)
    (Ps := fun slot => if slot.1.val = e then factor l slot.2.1 slot.2.2 else π.proj F slot (Z l)) fun slot => by
      split
      exacts [factor_mem .., π.proj_mem slot (hZ l)]
  have level {e : ℕ} (h : e ≤ d) : (Fin.ofNat (d + 1) e).val = e := Nat.mod_eq_of_lt (by omega)
  refine ⟨Z', hZ', fun e' le ne l j left => (reads l _).trans (ite_eq_right (by rwa [level le])), ?_⟩
  have own (l j left) : π.read e j left (Z' l) = factor l j left := (reads l _).trans (ite_eq_left (level le_d))
  rw [next, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [own, factor, ite_mul, zero_mul, sum_ite_eq, hcut j, ite_true, hPQ]

/-- Property (ii) of the paper: storing the factors of `Z_(k+1)` does not disturb the higher levels. -/
theorem run_eq_of_agreeOutside {f : WordTuple F m n} (agree : π.AgreeOutside (k + 1) Z Z') (stored : π.next Z' (k + 1) = f)
    (high : k < e) (le_d : e ≤ d) : π.run k Z' e = π.run (k + 1) (Function.update Z (k + 1) f) e := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rw [π.run_of_lt high]
    obtain rfl | higher := (Nat.succ_le_of_lt high).eq_or_lt
    · rw [π.run_of_le le_rfl, Function.update_self, ← stored]
      exact π.next_congr fun l _ lt _ _ => by rw [π.run_of_le (Nat.le_of_lt_succ lt)]
    · rw [π.run_of_lt higher]
      refine π.next_congr fun l _ lt j left => ?_
      obtain low | high := le_or_gt l k
      · rw [π.run_of_le low, π.run_of_le (by omega), Function.update_of_ne (by omega), agree e le_d higher.ne']
      · rw [ih l lt high (by omega)]

/-- `L` products are enough for amplification at every level, with degree `d` and loss `1/2d`. -/
def Enough (m n d L : ℕ) : Prop := 1024 * d ^ 8 * (2 * d * (n + 2) + 2 * m) ≤ L

/-- **One level.** Imposing the recursion at the level `k + 1` loses at most the fraction `1/2d` of the rank. -/
theorem exists_impose_level [Infinite F] (enough : Enough m n d L) {p q : ℕ}
    (Ψ : WordTuple F m n →ₗ[F] Matrix (Fin p) (Fin q) F) (pos : 1 ≤ k) (lt : k < d) (hZ : ∀ l, Z l ∈ E l) :
    ∃ Z', (∀ l, Z' l ∈ E l) ∧ (1 - 1 / (2 * d) : ℝ) * (Ψ (π.run (k + 1) Z d)).rank ≤ (Ψ (π.run k Z' d)).rank := by
  have hd : 1 ≤ d := by omega
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have δ_pos : (0 : ℝ) < 1 / (2 * d) := by positivity
  have δ_lt : (1 / (2 * d) : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have degree (h : ℕ) (f : (Fin h → F) →ₗ[F] WordTuple F m n) :
      IsPolyMap d fun ξ => Ψ (π.run (k + 1) (Function.update Z (k + 1) (f ξ)) d) := by
    refine (π.isPolyMap_run (fun l hl => ?_) hd).map Ψ
    obtain rfl | ne := eq_or_ne l (k + 1)
    · simpa only [Function.update_self] using (IsPolyMap.linear f).mono hl
    · simpa only [Function.update_of_ne ne] using IsPolyMap.const (Z l)
  obtain ⟨f, hf, large⟩ := amplify hd δ_pos δ_lt (Nat.one_le_cast.2 (by grind)) isCone_wordProducts wordProducts_subset
    (rankRatioLE_wordProducts (e := k + 1) (by omega)) (fun f => Ψ (π.run (k + 1) (Function.update Z (k + 1) f) d)) degree
  have few : kappa F d (1 / (2 * d)) * (2 * (k + 1) * (n + 2) + 2 * m : ℕ) ≤ L := by
    have kappa : kappa F d (1 / (2 * d)) ≤ (1024 * d ^ 8 : ℕ) :=
      (kappa_le hd δ_pos δ_lt).trans_eq (by rw [one_div, div_inv_eq_mul]; push_cast; ring)
    refine (mul_le_mul_of_nonneg_right kappa (Nat.cast_nonneg _)).trans ?_
    rw [← Nat.cast_mul, Nat.cast_le]
    exact le_trans (by gcongr; exact lt) enough
  obtain ⟨Z', hZ', agree, stored⟩ := π.exists_next_eq hZ (by omega) lt (sums_mono few subset_rfl hf)
  refine ⟨Z', hZ', ?_⟩
  rw [π.run_eq_of_agreeOutside agree stored lt le_rfl]
  simpa only [Function.update_eq_self] using large _ (hZ (k + 1))

/-- **All levels.** The recursion above the level `k` keeps the fraction `1/2 + k/2d` of the rank. -/
theorem exists_impose_levels [Infinite F] (enough : Enough m n d L) {p q : ℕ}
    (Ψ : WordTuple F m n →ₗ[F] Matrix (Fin p) (Fin q) F) {f : WordTuple F m n} (hf : f ∈ E d) (pos : 1 ≤ k) (le : k ≤ d) :
    ∃ Z, (∀ l, Z l ∈ E l) ∧ (1 / 2 + k / (2 * d) : ℝ) * (Ψ f).rank ≤ (Ψ (π.run k Z d)).rank := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast pos.trans le
  obtain ⟨levels, sum⟩ := Nat.exists_eq_add_of_le le
  induction levels generalizing k with
  | zero =>
    obtain rfl : d = k := sum
    refine ⟨fun l => if l = d then f else 0, fun l => ?_, ?_⟩
    · dsimp only
      split
      exacts [by subst l; exact hf, zero_mem _]
    · rw [π.run_of_le le_rfl, ite_eq_left rfl, show (1 / 2 + d / (2 * d) : ℝ) = 1 by field_simp; norm_num, one_mul]
  | succ levels ih =>
    obtain ⟨Z, hZ, large⟩ := ih (k := k + 1) (by omega) (by omega) (by omega)
    obtain ⟨Z', hZ', step⟩ := π.exists_impose_level enough Ψ pos (by omega) hZ
    have δ_le : (1 / (2 * d) : ℝ) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have kept : ((k + 1 : ℕ) / (2 * d) : ℝ) ≤ 1 / 2 :=
      (div_le_iff₀ (by linarith)).2 (by linarith [(Nat.cast_le (α := ℝ)).2 (by omega : k + 1 ≤ d)])
    refine ⟨Z', hZ', le_trans ?_ ((mul_le_mul_of_nonneg_left large (sub_nonneg.2 δ_le)).trans step)⟩
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left kept (by positivity : (0 : ℝ) ≤ 1 / (2 * d))
    push_cast at this ⊢
    linear_combination this

variable [NeZero m]

/-- The output of the circuit on the input `Z₁`: the coefficient of `y₁⁴` in `Z_d`. -/
def output (Z₁ : WordTuple F m n) : NCPolynomial (Fin n) F := (π.run 1 (fun _ => Z₁) d).coeff (.single 0 4)

variable (F n) in
/-- The scalar multiples of the outputs, over all tuples `Z₁` of linear forms. -/
def outputs : Set (NCPolynomial (Fin n) F) := {f | ∃ (c : F), ∃ Z₁ ∈ E 1, c • π.output Z₁ = f}

theorem isCone_outputs : IsCone F (π.outputs F n) := by
  rintro c _ ⟨c', Z₁, hZ, rfl⟩
  exact ⟨c * c', Z₁, hZ, mul_smul ..⟩

theorem outputs_subset (hd : 0 < d) : π.outputs F n ⊆ wordSpace F n d := by
  rintro _ ⟨c, Z₁, hZ, rfl⟩
  exact Submodule.smul_mem _ c (coeff_mem_of_mem_tuples (π.run_one_mem hZ hd) _)

/-- **Proposition 7.3, the rank.** The outputs of the recursion have rank ratio at most 2. -/
theorem rankRatioLE_outputs [Infinite F] (enough : Enough m n d L) (hd : 0 < d) :
    RankRatioLE F (π.outputs F n) (wordSpace F n d) 2 := by
  intro p q Ψ f hf
  obtain ⟨Z, hZ, large⟩ := π.exists_impose_levels enough (Ψ ∘ₗ Tuple.entry F (.single 0 4))
    (single_mem_tuples (μ := .single 0 4) (by simp [Finsupp.single_apply]) hf) le_rfl hd
  rw [π.run_congr (Z' := fun _ => Z 1) (fun l pos le => by rw [le_antisymm le pos]) hd] at large
  have large : (1 / 2 + 1 / (2 * d) : ℝ) * (Ψ f).rank ≤ (Ψ (π.output (Z 1))).rank := by simpa [output] using large
  refine ⟨_, ⟨1, Z 1, hZ 1, one_smul ..⟩, ?_⟩
  linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * d)) (Nat.cast_nonneg (Ψ f).rank)]

end Slots

end RankBarrier
