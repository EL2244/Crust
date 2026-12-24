import OneHardCode.Blocks.Conditioning
import OneHardCode.Rules.Circuits
import Shared.LinearAlgebra.Blocks
import Shared.Cryptography.Noise.Elimination

/-!
# Removing noise of low rank

If a syndrome stays pseudorandom with noise of small rank `j`, then a few of its columns are pseudorandom without it. After a random
change of the rows and columns, the noise makes `j` columns truly uniform and is determined by them. Row operations remove these
columns. This is the paper's Lemma 14.4.
-/

noncomputable section
namespace OneHardCode
open Complexity Matrix Fintype Function

variable {Ω R R' I B Q Q' J : Type} [Fintype R] [Fintype R'] [Fintype I] [Fintype B] [Fintype Q] [Fintype Q'] [Fintype J]
  {ρ : Law Ω} {ε : ℝ} {n q : ℕ}

open Cryptography.Noise in
/-- Gaussian elimination finds many row operations that annihilate a thin matrix. -/
theorem exists_annihilator (hR : card R ≤ n) (hJ : card J ≤ n) : ∃ K : Matrix R J F2 → Matrix R R F2,
    Ands K (n ^ 4 + 21 * n ^ 5) ∧ ∀ Y, K Y * Y = 0 ∧ card R ≤ (K Y).rank + card J := by
  classical
  have inverse : Ands (generalizedInverse : Matrix R J F2 → _) _ := .of_hasCirc <|
    hasCirc_generalizedInverse Cryptography.ringCirc_F2 (IsProj.op (fun x _ => x⁻¹) IsProj.id IsProj.id) hR hJ
  refine ⟨fun Y => 1 - Y * generalizedInverse Y,
    ((Ands.affine fun Y : Matrix R J F2 => Y).map₂ inverse fun Y Z => 1 - Y * Z).mono ?_, fun Y => ⟨?_, ?_⟩⟩
  · simp only [dim_matrix]
    calc _ ≤ n * n * (n * n) + (0 + 21 * 1 * n ^ 5) := by gcongr
      _ = _ := by ring
  · simp only [Matrix.sub_mul, Matrix.one_mul, mul_generalizedInverse_mul, sub_self]
  · have := rank_add_le (1 - Y * generalizedInverse Y) (Y * generalizedInverse Y)
    rw [sub_add_cancel, Matrix.rank_one] at this
    exact this.trans (Nat.add_le_add_left ((rank_mul_le_left _ _).trans (rank_le_card_width Y)) _)

/-- A few columns of the matrix can be eliminated, together with their part of the error. -/
theorem hard_of_extra_columns {W : Ω → I → Matrix B Q F2} {Θ : Ω → Matrix J Q F2}
    (h : Fresh ε ρ fun ω (p : (I → Matrix R B F2) × Matrix R J F2) => dot p.1 (W ω) + p.2 * Θ ω)
    (room : card R' + q + card J ≤ card R) (hR : card R ≤ n) (hI : card I ≤ n) (hB : card B ≤ n) (hQ : card Q ≤ n) :
    Hard R' (ρ.map W) ((22 * n ^ 5 + 2 * n ^ 4 + 1) * ε + 2 * (1 / 2 ^ q)) := by
  obtain ⟨K, circuit, spec⟩ := exists_annihilator (J := J) hR (by omega)
  let rows (P : Matrix R' R F2) (x : (I → Matrix R B F2) × Matrix R Q F2) := (fun i => P * x.1 i, P * x.2)
  let ν := law fun p : Matrix R J F2 × Matrix R' R F2 => p.2 * K p.1
  have rare : (ν.pr fun P => ¬OneToOne Pᵀ) ≤ 1 / 2 ^ q := by
    simp only [ν, pr_law, pr_unif_prod, transpose_mul]
    refine Law.ex_le_const _ fun Y => (pr_unif_comp law_transpose fun G => ¬OneToOne ((K Y)ᵀ * G)).trans_le (pr_not_oneToOne_mul _ ?_)
    have := (spec Y).2
    rw [rank_transpose]
    omega
  have gates (A : Matrix R' R F2) : Ands (fun x : ((I → Matrix R B F2) × Matrix R J F2) × Matrix R Q F2 =>
      rows (A * K x.1.2) (x.1.1, x.2)) (22 * n ^ 5 + 2 * n ^ 4) := by
    refine ((circuit.pre fun x : ((I → Matrix R B F2) × Matrix R J F2) × Matrix R Q F2 => x.1.2).map₂
      (.affine fun x => (x.1.1, x.2)) fun P x => (fun i => A * P * x.1 i, A * P * x.2)).mono ?_
    simp only [dim_matrix, dim_prod, dim_fun]
    calc _ ≤ n * n * (n * (n * n) + n * n) + (n ^ 4 + 21 * n ^ 5 + 0) := by gcongr
      _ = _ := by ring
  have reduced : (ν.bind fun P => ρ.bind fun ω => law fun H => rows P (H, dot H (W ω))) ∼[_] ν.bind fun P => law (rows P) :=
    (Near.bind (unif (Matrix R' R F2)) fun A _ => Near.map_ands h (gates A)).congr
      (by
        have gone (A : Matrix R' R F2) (Y) (Θ : Matrix J Q F2) : A * K Y * (Y * Θ) = 0 := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K Y), (spec Y).1, Matrix.zero_mul, Matrix.mul_zero]
        unfold ν
        reorder using simp only [rows, Matrix.mul_add, gone, add_zero])
      (by unfold ν; reorder)
  have real := Near.bind_unless ν (μ := fun P => ρ.bind fun ω => law fun H => rows P (H, dot H (W ω)))
    (ν := fun _ => ρ.bind fun ω => law fun H => (H, dot H (W ω))) rare le_rfl fun P _ onto =>
      .of_eq le_rfl <| each% ρ fun ω _ => by
        simp only [rows, mul_dot]
        exact law_comp (law_onto (f := fun (H : I → Matrix R B F2) i => P * H i) onto.onto_left.comp_left) fun H => (H, dot H (W ω))
  have ideal := Near.bind_unless ν (μ := fun P => law (rows P)) (ν := fun _ => unif _) rare le_rfl fun P _ onto =>
    .of_eq le_rfl (law_onto (f := rows P) (onto.onto_left.comp_left.prodMap onto.onto_left) (by unfold rows; affine))
  exact (((real.symm.trans reduced).trans ideal).congr (ν.bind_const _) (ν.bind_const _)).mono (by push_cast; linarith)

/-- As many random combinations of the columns as the rank span them all, with probability above 1/4. -/
theorem pr_columns_span (N : Matrix R Q F2) {j : ℕ} (rank : N.rank = j) :
    1 / 4 ≤ (unif (Matrix Q (Fin j) F2)).pr fun G => OneToOne (N * G) ∧ ∃ Z : Matrix (Fin j) Q F2, N = N * G * Z := by
  obtain ⟨B, C, rfl, hB, hC⟩ := exists_rank_factorization rank
  have onto : OneToOne Cᵀ := oneToOne_iff_rank.2 (by simpa using hC)
  have uniform : (law fun G : Matrix Q (Fin j) F2 => C * G) = unif _ := law_onto onto.onto_left
  refine (quarter_lt_pr_isUnit (K := F2) (n := Fin j)).le.trans ?_
  rw [← pr_unif_comp uniform]
  refine Law.pr_mono _ fun G ⟨U, e⟩ => ?_
  rw [Matrix.mul_assoc B C G, ← e]
  exact ⟨(oneToOne_iff_rank.2 (by simpa using hB)).mul (oneToOne_iff_inverse.2 ⟨_, U.inv_mul⟩), U.inv * C, by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U.val, U.val_inv, Matrix.one_mul]⟩

variable {C A : Type} [Fintype C] [Fintype A]

/-- After a multiplication by uniform matrices on both sides, the rows of the noise are uniform in its row space. -/
theorem Fresh.mix {W : Ω → I → Matrix B Q F2} {N : Ω → Matrix R Q F2}
    (h : Fresh ε ρ fun ω (H : I → Matrix R B F2) => dot H (W ω) + N ω) (rows : card R' + q ≤ card R)
    (columns : card C + q ≤ card Q) (small : 1 / 2 ^ q ≤ ε) :
    ((ρ.prod (unif (Matrix Q C F2))).bind fun p => withNoise R' (fun i => W p.1 i * p.2) (N p.1 * p.2)) ∼[3 * ε] unif _ := by
  have hε := Near.nonneg h
  have fixed (G : Matrix Q C F2) (A : Matrix R' R F2) (hG : OneToOne G) (hA : OneToOne Aᵀ) :
      (ρ.bind fun ω => law fun H => (H, dot H (fun i => W ω i * G) + A * (N ω * G))) ∼[ε] unif _ := by
    have uniform := law_onto (f := fun (H : I → Matrix R B F2) i => A * H i) hA.onto_left.comp_left
    refine (Near.image h (fun x => (fun i => A * x.1 i, A * (x.2 * G)))
      (hA.onto_left.comp_left.prodMap (hA.onto_left.comp hG.onto))).congr (each% ρ fun ω _ => ?_) rfl
    refine Eq.trans (law_congr fun H => ?_) (law_comp uniform _)
    simp only [Matrix.add_mul, Matrix.mul_add, dot_mul, mul_dot]
  refine ((Near.bind_unless (unif (Matrix Q C F2)) (pr_not_oneToOne columns) (by positivity) fun G _ hG =>
    Near.bind_unless (unif (Matrix R' R F2)) (pr_not_onto rows) hε fun A _ => fixed G A hG).congr ?_
    (by simp only [Law.bind_const])).mono (by linarith)
  unfold withNoise
  reorder

/-- Suppose that the columns `last` of the noise are independent, and determine its columns `first`. Then the former columns of the
noisy syndrome are uniform, and the latter are an exact syndrome of the matrix together with them. -/
theorem exact_syndrome {W : Ω → I → Matrix B C F2} {N : Ω → Matrix A C F2} {Θ : Ω → Matrix J Q' F2} {first : Matrix C Q' F2}
    {last : Matrix C J F2} (h : (ρ.bind fun ω => withNoise R (W ω) (N ω)) ∼[ε] unif _)
    (parts : ∀ X Y, ∃ Z : Matrix R C F2, Z * first = X ∧ Z * last = Y)
    (noise : ∀ ω ∈ ρ.support, OneToOne (N ω * last) ∧ N ω * (last * Θ ω) = N ω * first) :
    Fresh ε ρ fun ω (x : (I → Matrix R B F2) × Matrix R J F2) => dot x.1 (fun i => W ω i * (first - last * Θ ω)) + x.2 * Θ ω := by
  refine (h.image (fun x => ((x.1, x.2 * last), x.2 * first))
    fun y => (parts y.2 y.1.2).elim fun Z e => ⟨(y.1.1, Z), by simp only [e]⟩).congr (each% ρ fun ω hω => ?_) rfl
  have uniform := law_onto (f := fun x : (I → Matrix R B F2) × Matrix R A F2 => (x.1, dot x.1 (W ω) * last + x.2 * (N ω * last)))
    (fun y => let ⟨Γ, e⟩ := (noise ω hω).1.onto (y.2 - dot y.1 (W ω) * last)
      ⟨(y.1, Γ), by simp only at e; simp [e]⟩) (by affine [add_dot])
  refine Eq.trans (law_congr fun x => ?_) (law_comp uniform _)
  simp only [← dot_mul]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc, (noise ω hω).2]
  exact Prod.ext rfl (by dsimp only; abel)

/-- The combinations `G` of the columns are good if those in `last` are a basis for the noise `N`, and if all of them are
independent on each block of the error `W` that has large rank. -/
structure GoodColumns (W : I → Matrix B Q F2) (N : Matrix R Q F2) (last : Matrix C J F2) (large : ℕ) (G : Matrix Q C F2) : Prop where
  independent : OneToOne (N * (G * last))
  span : ∃ Z : Matrix J Q F2, N = N * (G * last) * Z
  keeps : ∀ i, large ≤ (W i).rank → OneToOne (W i * G)

theorem pr_goodColumns {j large : ℕ} (W : I → Matrix B Q F2) {N : Matrix R Q F2} (rank : N.rank = j) {last : Matrix C (Fin j) F2}
    (onto : Surjective fun G : Matrix Q C F2 => G * last) (room : card C + q ≤ large) (tiny : (card I * (1 / 2 ^ q) : ℝ) ≤ 1 / 8) :
    1 / 8 ≤ (unif (Matrix Q C F2)).pr (GoodColumns W N last large) := by
  have spans := (pr_columns_span N rank).trans_eq (pr_unif_comp (law_onto onto) _).symm
  have loses := (unif (Matrix Q C F2)).pr_exists_le_card_mul_const (p := 1 / 2 ^ q)
    (E := fun i G => large ≤ (W i).rank ∧ ¬OneToOne (W i * G)) fun i => by
      by_cases h : large ≤ (W i).rank
      · exact (Law.pr_mono _ fun _ => And.right).trans (pr_not_oneToOne_mul _ (by omega))
      · simp [h]
  have := (unif (Matrix Q C F2)).pr_le_add (F := GoodColumns W N last large)
    (E := fun G => OneToOne (N * (G * last)) ∧ ∃ Z : Matrix (Fin j) Q F2, N = N * (G * last) * Z)
    fun G basis => (em (∃ i, large ≤ (W i).rank ∧ ¬OneToOne (W i * G))).symm.imp_left
      fun none => ⟨basis.1, basis.2, fun i h => by_contra fun bad => none ⟨i, h, bad⟩⟩
  linarith

/-- The advantage after the removal, if all dimensions are at most `n`. -/
def removalError (n ε : ℝ) : ℝ := (22 * n ^ 5 + 2 * n ^ 4 + 1) * (16 * (n + 1) * √(3 * ε)) + 2 * ε

/-- **Removing noise of low rank** (Lemma 14.4). The error is multiplied on the right by a secret matrix with `q` columns, which is
one-to-one on each block of large rank. -/
theorem remove_low_rank {W : Ω → I → Matrix B Q F2} {N : Ω → Matrix R Q F2}
    (h : Fresh ε ρ fun ω (H : I → Matrix R B F2) => dot H (W ω) + N ω) (low : ∀ ω ∈ ρ.support, (N ω).rank ≤ q)
    (columns : 3 * q ≤ card Q) (tall : q ≤ card R') (rows : 7 * card R' ≤ card R) (small : 1 / 2 ^ q ≤ ε)
    (tiny : (n * (1 / 2 ^ q) : ℝ) ≤ 1 / 8)
    (hR : card R ≤ n) (hI : card I ≤ n) (hB : card B ≤ n) (hQ : card Q ≤ n) :
    ∃ ρ' : Law (Ω × Matrix Q (Fin q) F2),
      (∀ p ∈ ρ'.support, p.1 ∈ ρ.support ∧ ∀ i, 3 * q ≤ (W p.1 i).rank → OneToOne (W p.1 i * p.2)) ∧
      Hard R' (ρ'.map fun p i => W p.1 i * p.2) (removalError n ε) := by
  -- Take `q + j` random combinations of the columns, where `j` is the likeliest rank of the noise.
  obtain ⟨j, hj, frequent⟩ := exists_likely_value (fun ω => (N ω).rank) (fun ω hω _ => low ω hω) ρ.pr_true.ge
  have mixed := h.mix (R' := Fin (6 * card R')) (C := Fin q ⊕ Fin j) (by simp; omega) (by simp; omega) small
  let first : Matrix (Fin q ⊕ Fin j) (Fin q) F2 := fromRows 1 0
  let last : Matrix (Fin q ⊕ Fin j) (Fin j) F2 := fromRows 0 1
  have parts {m : Type} (X : Matrix m (Fin q) F2) (Y : Matrix m (Fin j) F2) :
      fromCols X Y * first = X ∧ fromCols X Y * last = Y := by simp [first, last, fromCols_mul_fromRows]
  clear_value first last
  -- Condition on their being good.
  let coins := ρ.prod (unif (Matrix Q (Fin q ⊕ Fin j) F2))
  let Good (p : Ω × Matrix Q (Fin q ⊕ Fin j) F2) := GoodColumns (W p.1) (N p.1) last (3 * q) p.2
  have likely : 1 / (8 * (n + 1)) ≤ coins.pr Good := by
    have : (q : ℝ) ≤ n := by exact_mod_cast (by omega : q ≤ n)
    refine le_trans (b := (1 / 8 * (1 / (q + 1)) : ℝ)) (by rw [one_div_mul_one_div]; gcongr)
      ((mul_le_mul_of_nonneg_left frequent (by norm_num)).trans ?_)
    rw [Law.pr_eq, ← Law.ex_const_mul, Law.pr_prod]
    refine ρ.ex_mono fun ω => ?_
    split_ifs with rank
    · exact (mul_one _).trans_le
        (pr_goodColumns (q := q) (W ω) rank.2 (fun Y => ⟨_, (parts 0 Y).2⟩) (by simp; omega) (le_trans (by gcongr) tiny))
    · simpa using Law.pr_nonneg _ _
  have good {p} (hp : p ∈ (coins.cond Good).support) := (Law.mem_support_cond (lt_of_lt_of_le (by positivity) likely)).1 hp
  choose! Z hZ using fun p (hp : p ∈ (coins.cond Good).support) => GoodColumns.span (good hp).2
  -- The first columns are now an exact syndrome of the matrix and the last ones, which row operations remove.
  let Θ (p : Ω × Matrix Q (Fin q ⊕ Fin j) F2) := Z p * (p.2 * first)
  have exactly := exact_syndrome (Θ := Θ) (withNoise_given (R' := Fin (3 * card R')) mixed (by simp; omega) (by positivity) likely)
    (fun X Y => ⟨_, parts X Y⟩) fun p hp => ⟨by simpa only [Matrix.mul_assoc] using GoodColumns.independent (good hp).2,
      by simpa only [Matrix.mul_assoc] using (congrArg (· * (p.2 * first)) (hZ p hp)).symm⟩
  simp only [Matrix.mul_assoc] at exactly
  refine ⟨(coins.cond Good).map fun p => (p.1, p.2 * (first - last * Θ p)), fun _ hp => ?_,
    (hard_of_extra_columns (q := q) exactly (by simp; omega) (by simp; omega) hI hB (by simp; omega)).mono ?_⟩
  · rw [Law.mem_support_map] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    have one : OneToOne (first - last * Θ p) := oneToOne_iff_inverse.2 ⟨fromCols 1 0, by
      simp only [Matrix.mul_sub, ← Matrix.mul_assoc, parts, Matrix.zero_mul, sub_zero]⟩
    exact ⟨(Law.mem_support_prod.1 (good hp).1).1,
      fun i large => by simpa only [Matrix.mul_assoc] using (GoodColumns.keeps (good hp).2 i large).mul one⟩
  · exact add_le_add (le_of_eq (by rw [div_div_eq_mul_div]; ring)) (by linarith)

end OneHardCode
