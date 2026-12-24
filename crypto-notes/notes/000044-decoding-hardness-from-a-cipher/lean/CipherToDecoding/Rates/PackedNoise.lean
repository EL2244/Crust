import CipherToDecoding.Rates.Equations
import CipherToDecoding.Rates.Packing
import CipherToDecoding.Scale.SharedInput
import Shared.Cryptography.Noise.LPN
import Shared.Probability.Concentration.Chernoff

/-!
# LPN with noise of low rank

Step 1 of Lemma 14.6, first half. Give each entry of a large matrix its own LPN secret, and use the same sample vectors
for all of them. The noise of one sample is then a sparse matrix, which packing turns into a matrix of low rank. The
result is still pseudorandom: go through the entries in order of increasing level.
-/

noncomputable section
namespace CipherToDecoding.Rates
open Complexity Cryptography Filter Function Matrix Packing
open Fintype (card)

variable {C : ℕ → Type} [∀ s, Fintype (C s)] [Few C] {d n : ℕ}

/-- LPN at the rate `k ^ (-1 / d)`, in the dimension `k = λ ^ (d n)`. -/
theorem hidden_lpn (lpn : DecisionLPN Polynomially fun k => (k : ℝ) ^ (-(1 / d : ℝ))) (hd : 0 < d) (hn : 0 < n) :
    Hidden fun s => ((unif (Str (2 ^ (d * n * s)))).prod (bernoulliBits (C s) (1 / 2 ^ (n * s)))).bind fun k =>
      law fun A : Matrix (C s) (Fin (2 ^ (d * n * s))) F2 => (A, A *ᵥ k.1 + k.2) := by
  refine .of_alike_prod (π := fun _ => unif _) (.of_indist (.const 1) fun S hS pos => ?_)
  obtain ⟨c, size⟩ := hS.add (Few.card C)
  have le (s : ℕ) : s ≤ d * n * s := Nat.le_mul_of_pos_left s (Nat.mul_pos hd hn)
  have grows : Tendsto (fun s => 2 ^ (d * n * s)) atTop atTop :=
    tendsto_atTop_mono (fun s => (le s).trans Nat.lt_two_pow_self.le) tendsto_id
  filter_upwards [grows.eventually (lpn c), size] with s lpn size
  replace size : S s + card (C s) ≤ (2 ^ (d * n * s)) ^ c :=
    size.trans (by rw [← pow_mul']; exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left c (le s)))
  have rate : ((2 ^ (d * n * s) : ℕ) : ℝ) ^ (-(1 / d : ℝ)) = 1 / 2 ^ (n * s) := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), mul_assoc, pow_mul', Nat.cast_pow, one_div,
      Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hd.ne']
    simp
  have hard := lpn (card (C s)) (le_trans (Nat.le_add_left _ _) size)
  simp only [rate, lpn_eq] at hard
  have hard := Indist.mono (hard.fewer (ι' := C s) (Fintype.card_fin _).ge) (le_trans (Nat.le_add_right _ _) size)
    (one_div_natCast_le (pos s) (le_trans (Nat.le_add_right _ _) size))
  have same := NoisyEquations.sample_eq_noisySample (unif (Str (2 ^ (d * n * s))))
    (bernoulliBits (C s) (1 / 2 ^ (n * s)))
  unfold noisySample at same
  rw [Nat.cast_one, ← same]
  exact hard

/-- A table of independent draws may be filled by rows or by columns. -/
theorem ex_iid_swap {I J A : Type} [Fintype I] [Fintype J] (μ : Law A) (φ : (I → J → A) → ℝ) :
    ((μ.iid J).iid I).ex φ = ((μ.iid I).iid J).ex fun x => φ fun i j => x j i :=
  congrArg (·.ex φ) (Law.eq_map_of_mass_equiv (μ := (μ.iid I).iid J) (ν := (μ.iid J).iid I)
    (Equiv.piComm _) fun x => by
      simp only [Law.mass_pi]
      exact Finset.prod_comm)

/-- LPN with many secrets stays hard when the noise of each is shifted by a function of the noises of higher level. -/
theorem hidden_spilled {Q R : ℕ → Type} [∀ s, Fintype (Q s)] [∀ s, Fintype (R s)] [Few Q] [Few R] {η : ℕ → ℝ}
    (lpn : Hidden fun s => ((unif (R s → F2)).prod (bernoulliBits (C s) (η s))).bind fun k =>
      law fun A : Matrix (C s) (R s) F2 => (A, A *ᵥ k.1 + k.2))
    (level : ∀ s, Q s → ℕ) (spill : ∀ s, (Q s → F2) → Q s → F2)
    (later : ∀ s i N N', (∀ j, level s i < level s j → N j = N' j) → spill s N i = spill s N' i) :
    Hidden fun s => (unif (Matrix (R s) (Q s) F2)).bind fun X =>
      (((bernoulliBits (Q s) (η s)).map fun N => N + spill s N).iid (C s)).bind fun N =>
        law fun A : Matrix (C s) (R s) F2 => (A, A * X + of N) := by
  have all := Hidden.shared_triangular (J := Q) (μ := fun s => unif (Matrix (C s) (R s) F2))
    (key := fun s => (unif (R s → F2)).prod (bernoulliBits (C s) (η s))) (F := fun _ k A => A *ᵥ k.1 + k.2) lpn
    (fun k => (Easy.id.mulVec (.const fun s => (k s).1)).add (.const fun s => (k s).2)) level
    (fun s k i _ c => spill s (fun j => (k j).2 c) i) (fun _ _ => .const _)
    fun s i k k' agree => funext fun _ => funext fun c => later s i _ _ fun j hj => by rw [agree j hj]
  have arrange : Easy fun s (T : Q s → C s → F2) => of fun c i => T i c := .matrix fun c i => (Easy.id.apply i).apply c
  refine (all.map .id (arrange.comp Easy.id.snd) (.of_forall fun s _ => ?_)).congr fun s => ?_
  · exact Noise.law_additive (fun _ _ => rfl) fun T => ⟨fun i c => T c i, rfl⟩
  · simp only [Law.iid]
    rw [Law.pi_map, Law.pi_prod, ← unif_pi]
    same_law φ
    exact (ex_transpose _).trans <| Law.ex_congr _ fun X => (ex_iid_swap _ _).trans <|
      Law.ex_congr _ fun N => Law.ex_congr _ fun A =>
        congrArg (fun T => φ (A, T)) (Matrix.ext fun c i => (add_assoc _ (N i c) _).symm)

theorem upTo_digits (v : ℕ) : UpTo v fun s => card (Digits (2 ^ s) v) := .of_forall fun s => by simp [pow_mul']

instance (v : ℕ) : Few fun s => Digits (2 ^ s) v := .of_card (upTo_digits v).feasible

/-- There are hardly more classes than there are rows of cells. -/
theorem upTo_classes (v : ℕ) : UpTo (v + 3) fun s => card (Class (2 ^ s) v) := by
  refine (((upTo_digits v).mul (upTo_digits 2)).mul (.of_small (.const (2 ^ v * (v + 1))))).of_le fun s => ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_pow]
  calc _ ≤ 2 ^ v * (2 ^ s) ^ v * (v * (2 ^ s) ^ 2 + (2 ^ s) ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.pow_pos (Nat.two_pow_pos s)) _)
    _ = _ := by ring

variable {α β : ℕ → Type} [∀ s, Fintype (α s)] [∀ s, Fintype (β s)] [Few α] [Few β]

/-- If a cell expects at most one error, then no cell has more than `λ`. -/
theorem negl_heavy_cell (v : ℕ) (size : UpTo n fun s => card (α s × β s)) :
    Negl fun s => (bernoulliBits (Entry (2 ^ s) v (α s) (β s)) (1 / 2 ^ (n * s))).pr fun N =>
      ∃ q : Digits (2 ^ s) v × Digits (2 ^ s) v, 2 ^ (1 * s) < hammingNorm (cell N q.1 q.2) := by
  refine ((UpTo.negl (f := fun _ => 0) (a := 0) (b := 1) (.of_forall fun _ => Nat.zero_le _)).feasible_mul
    (Few.card fun s => Digits (2 ^ s) v × Digits (2 ^ s) v)).of_le ?_
  filter_upwards [size, UpTo.of_small (.const 6)] with s size six
  refine Law.pr_exists_le_card_mul_const _ fun q => ?_
  have one : (1 / 2 ^ (n * s) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  have mean : card (α s × β s) * (bernoulliBit (1 / 2 ^ (n * s))).pr (· ≠ 0) ≤ 1 := by
    rw [Law.pr_eq, ex_bernoulliBit (by positivity) one, ite_eq_left one_ne_zero, ite_eq_right (not_not.2 rfl), mul_zero, add_zero,
      mul_one, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast size
  have tail := (Law.subPoisson_count_iid (bernoulliBit (1 / 2 ^ (n * s))) (Finset.univ : Finset (α s × β s))
    (· ≠ 0)).six_times (t := (2 ^ (1 * s) : ℕ))
    (by rw [Finset.card_univ]; exact le_trans (by push_cast; linarith) (Nat.cast_le.2 six)) (Nat.cast_nonneg _)
  have marginal := Law.pi_map_comp (fun _ : Entry (2 ^ s) v (α s) (β s) => bernoulliBit (1 / 2 ^ (n * s)))
    (e := fun p : α s × β s => ((q.1, p.1), q.2, p.2)) fun _ _ h => congrArg (fun i => (i.1.2, i.2.2)) h
  rw [Law.iid, ← marginal, Law.pr_map, Real.rpow_neg zero_le_two, Real.rpow_natCast] at tail
  rw [pow_zero, Fintype.card_fin, one_div (2 ^ 2 ^ _)]
  exact le_trans (Law.pr_mono _ fun N heavy => Nat.cast_le.2 heavy.le) tail

/-- A noise `χ` on matrices of `λ ^ v × λ ^ v` cells that has rank `λ ^ (v + 4)`, however large the cells are, and for
which LPN with one secret for each entry is hard. -/
theorem exists_packed_noise (lpn : DecisionLPN Polynomially fun k => (k : ℝ) ^ (-(1 / d : ℝ))) (hd : 0 < d) (hn : 0 < n)
    (v : ℕ) (size : UpTo n fun s => card (α s × β s)) : ∃ χ : ∀ s, Law (Entry (2 ^ s) v (α s) (β s) → F2),
      (Negl fun s => (χ s).pr fun N => ¬(asMatrix N).rank ≤ 2 ^ ((v + 4) * s)) ∧
      Hidden fun s => (unif (Matrix (Fin (2 ^ (d * n * s))) (Entry (2 ^ s) v (α s) (β s)) F2)).bind fun X =>
        ((χ s).iid (C s)).bind fun N => law fun A : Matrix (C s) (Fin (2 ^ (d * n * s))) F2 => (A, A * X + of N) := by
  choose spill later rank using fun s => exists_packing (2 ^ s) v (2 ^ (1 * s)) (α s) (β s)
  have hidden := hidden_spilled (Q := fun s => Entry (2 ^ s) v (α s) (β s)) (hidden_lpn (C := C) lpn hd hn)
    (fun _ i => level i.1.1 i.2.1) spill later
  refine ⟨_, (negl_heavy_cell v size).of_le ?_, hidden⟩
  filter_upwards [(upTo_classes v).mul (.self 1)] with s classes
  rw [Law.pr_map]
  refine Law.pr_mono _ fun N high => ?_
  by_contra light
  exact high ((rank s N fun a b => not_lt.1 fun heavy => light ⟨(a, b), heavy⟩).trans classes)

end CipherToDecoding.Rates
