import Shared.Complexity.Math.Counting
import Shared.Probability.Extractors.NisanWigderson
import Shared.Probability.Extractors.PolynomialHash
import Shared.Probability.Fourier.Binary

/-!
# Trevisan's extractor

The Nisan–Wigderson generator is used with the greedy weak design, and with the concatenation of a Reed–Solomon code
and a Hadamard code. The extractor is linear in the source. Its running time is in `Extractors.Time`.

For a source of at most `2 ^ ν` bits and error `2⁻¹ ^ ν`, the parameter `b` trades the seed length `O(ν b)` against the
ratio `exp O(ν / b)` between min-entropy and output length. So a seed of `O(ν²)` bits extracts most of the entropy,
and a seed of `O(ν)` bits extracts a power of it if the entropy is `2 ^ Ω(ν)`.
-/

noncomputable section

open Complexity Matrix NisanWigderson PolynomialHash

variable {n d m k ν b : ℕ}

/-- Distinct bits of a uniform string are uniform. -/
theorem law_orZero_comp {ι : Type} [Finite ι] {position : ι → ℕ} (injective : Function.Injective position)
    (lt : ∀ i, position i < d) :
    (law fun (s : Fin d → ZMod 2) i => orZero s (position i)) = unif (ι → ZMod 2) := by
  simp only [orZero, lt, dite_eq_left]
  rw [law, unif_fun, unif_fun]
  exact Law.pi_map_comp (fun _ => unif (ZMod 2)) (e := fun i => (⟨position i, lt i⟩ : Fin d))
    fun i j h => injective (Fin.mk.inj h)

/-- A seed may be replaced by any uniform function of a longer one. -/
theorem IsStrongExtractor.comp_seed {α σ σ' β : Type*} [Finite σ] [Nonempty σ] [Finite σ'] [Nonempty σ'] [Finite β]
    [Nonempty β] {Ext : α → σ → β} {k ε : ℝ} (h : IsStrongExtractor Ext k ε) {f : σ' → σ} (hf : law f = unif σ) :
    IsStrongExtractor (fun x s => Ext x (f s)) k ε := fun X hX => by
  classical
  let _ := Fintype.ofFinite (β → Prop)
  choose best _ le_best using fun s => Finset.exists_max_image Finset.univ
    (fun T : β → Prop => X.ex fun x => testFunction T (Ext x s)) Finset.univ_nonempty
  refine Law.uniformGiven_iff.2 fun T => le_trans ?_ (Law.uniformGiven_iff.1 (h X hX) best)
  rw [Law.ex_prod', Law.ex_prod', ← ex_unif_comp hf]
  exact Law.ex_mono _ fun s => le_best (f s) (T s) (Finset.mem_univ _)

/-- The min-entropy of a string is at most its length. -/
theorem Law.IsSource.le_length {Ω : Type*} {μ : Law Ω} {X : Ω → Fin n → ZMod 2} (h : μ.IsSource X k) : k ≤ n :=
  not_lt.1 fun lt => by
    have := (h.mono lt).pr_mem_le (k := n) (a := 1) (B := Finset.univ) (by simp)
    rw [μ.pr_eq_one fun _ => Finset.mem_univ _] at this
    norm_num at this

namespace Trevisan

/-- A bit of the codeword of `x`. The position consists of a point at which to evaluate `x`, and a parity to take of
the value. -/
def code (t : ℕ) (x : Fin n → ZMod 2) (z : Fin (width t + width t) → ZMod 2) : ZMod 2 :=
  polynomialHash (fun i => z (Fin.castAdd _ i)) x ⬝ᵥ fun i => z (Fin.natAdd _ i)

theorem almostOrthogonal_code (t : ℕ) : AlmostOrthogonal (code (n := n) t) (n * 2⁻¹ ^ (2 * t)) := by
  refine ⟨by positivity, fun x x' ne => le_trans (le_of_eq ?_) (pr_polynomialHash_eq_le ne)⟩
  have split : Function.Bijective fun w : Word t × Word t => Fin.append w.1 w.2 :=
    Function.bijective_iff_has_inverse.2 ⟨fun z => (fun i => z (Fin.castAdd _ i), fun i => z (Fin.natAdd _ i)),
      fun w => Prod.ext (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _)),
      fun z => funext (Fin.addCases (Fin.append_left _ _) (Fin.append_right _ _))⟩
  rw [← ex_unif_comp (law_bijective split), ex_unif_pair, Law.pr_eq]
  refine Law.ex_congr _ fun key => ?_
  simp only [code, Fin.append_left, Fin.append_right, ← bitSign_sub, ← sub_dotProduct]
  exact (Cube.ex_bitSign_dotProduct _).trans (if_congr sub_eq_zero rfl rfl)

end Trevisan

open Trevisan

/-- Trevisan's extractor with `m` bits of output. -/
def trevisan (ν b m : ℕ) (x : Fin n → ZMod 2) (seed : Fin d → ZMod 2) : Fin m → ZMod 2 :=
  generator (code (3 * ν)) (weakDesign m _ b) x fun q => orZero seed (finProdFinEquiv q).val

/-- For each seed the extractor is linear. -/
theorem trevisan_add (ν b m : ℕ) (x x' : Fin n → ZMod 2) (seed : Fin d → ZMod 2) :
    trevisan ν b m (x + x') seed = trevisan ν b m x seed + trevisan ν b m x' seed :=
  funext fun i => by simp only [trevisan, generator, code, polynomialHash_add, add_dotProduct, Pi.add_apply]

theorem isStrongExtractor_trevisan (hν : 0 < ν) (hn : n ≤ 2 ^ ν) (hd : 36 * ν * (b + 1) ≤ d)
    (hk : m * Real.exp (36 * ν / (b + 1)) + 5 * ν ≤ k) :
    IsStrongExtractor (trevisan (n := n) (d := d) ν b m) k (2⁻¹ ^ ν) := fun X hX => by
  have rows : width (3 * ν) + width (3 * ν) ≤ 36 * ν := by
    have := width_le (t := 3 * ν) (by omega)
    omega
  have load (i) : WeakDesign.load (weakDesign m (width (3 * ν) + width (3 * ν)) b) i + 5 * ν ≤ k := by
    have := (load_weakDesign_le m _ b i).trans <| mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 <|
      div_le_div_of_nonneg_right (Nat.cast_le.2 rows) (by positivity)) m.cast_nonneg
    push_cast at this
    exact_mod_cast (add_le_add this le_rfl).trans hk
  have hm : m ≤ k := by
    have := le_mul_of_one_le_right m.cast_nonneg (Real.one_le_exp (x := 36 * ν / (b + 1)) (by positivity))
    exact_mod_cast (by linarith [ν.cast_nonneg (α := ℝ)] : (m : ℝ) ≤ k)
  generalize hε : (2⁻¹ : ℝ) ^ ν = ε
  have pos : 0 < ε := hε ▸ by positivity
  have few {N : ℕ} (h : N ≤ 2 ^ ν) (j : ℕ) : N * ε ^ (j + 1) ≤ ε ^ j := by
    rw [pow_succ', ← mul_assoc]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [← hε, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact_mod_cast h
  have extractor := isStrongExtractor_generator (D := weakDesign m _ b) (k := k) (γ := ε ^ 2)
    (almostOrthogonal_code (n := n) (3 * ν)) (by positivity) fun i =>
      calc _ ≤ ε ^ 5 + ε ^ 5 := by
            refine add_le_add (le_of_eq_of_le ?_ (few hn 5)) ?_
            · rw [← hε, ← pow_mul, show ν * (5 + 1) = 2 * (3 * ν) by omega]
            · refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (load i))
                (by positivity)).trans ?_
              rw [pow_add, ← mul_assoc, ← mul_pow, pow_mul', hε]
              norm_num
        _ = (2 : ℕ) * ε ^ (4 + 1) := by push_cast; ring
        _ ≤ ε ^ 4 := few (Nat.pow_le_pow_right two_pos hν) 4
        _ = _ := by ring
  refine (extractor.comp_seed (law_orZero_comp (Fin.val_injective.comp finProdFinEquiv.injective) fun q =>
    (finProdFinEquiv q).2.trans_le ((Nat.mul_le_mul_right _ rows).trans hd)) X hX).mono ?_
  exact (few (hm.trans ((Law.isSource_id_iff.2 hX).le_length.trans hn)) 1).trans (pow_one ε).le

/-- With a seed of `O(ν²)` bits, the output has `16 / 17` of the entropy, less `O(ν)` bits. -/
theorem isStrongExtractor_trevisan_long (hν : 0 < ν) (hn : n ≤ 2 ^ ν) (hd : 23000 * ν ^ 2 ≤ d)
    (hk : m + m / 16 + 6 * ν ≤ k) : IsStrongExtractor (trevisan (n := n) (d := d) ν (612 * ν) m) k (2⁻¹ ^ ν) := by
  refine isStrongExtractor_trevisan hν hn (by nlinarith [Nat.mul_le_mul_left ν hν]) ?_
  have ratio : Real.exp (36 * ν / ((612 * ν : ℕ) + 1)) ≤ 17 / 16 :=
    calc _ ≤ Real.exp (1 / 17) := Real.exp_le_exp.2 (by rw [div_le_iff₀ (by positivity)]; push_cast; linarith)
      _ ≤ 17 / 16 := by
        have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(1 / 17))) (Real.exp_pos (1 / 17)).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
        linarith
  have : (17 * m + 80 * ν : ℝ) ≤ 16 * k := by exact_mod_cast (by omega : 17 * m + 80 * ν ≤ 16 * k)
  linarith [mul_le_mul_of_nonneg_left ratio m.cast_nonneg]
