import OneHardCode.MoreChecks.HiddenPoint
import OneHardCode.MoreChecks.Decorrelation
import OneHardCode.MoreChecks.NoisySums

/-!
# A uniform function can be replaced by a uniform polynomial of low degree

Regard the blocks of a group as the table of a function `U`, which the syndrome evaluates at a secret point. Tensored with an
identity matrix, `U` agrees with a polynomial of low degree up to matrices of low rank. That polynomial has far fewer coefficients
than the table has entries. The reduction multiplies it by a uniform matrix `A`, masks it, and then removes the noise of low rank.

The masks need a uniform polynomial `c` to act on. The reduction subtracts `c` from the table before it lowers the degree, and
adds it back afterwards. This replaces the paper's split of `U` into parts of low and high degree.
-/

noncomputable section
namespace OneHardCode
open Complexity Matrix Fintype Function HiddenPoint Decorrelation
open scoped Kronecker

/-- What the reduction is built from. The vector `φ v` lists the monomials of the point `v`. -/
structure Lowering {Point J : Type} [Fintype J] [DecidableEq J] (φ : Point → J → F2) (K R B V M : Type)
    [Fintype R] [Fintype B] [Fintype V] [DecidableEq V] [Fintype M] (d : ℕ) (ε : ℝ) where
  /-- The constant monomial. -/
  one : J
  constant : ∀ v, φ v one = 1
  /-- A few families of polynomials. Those that vanish at a point span all polynomials that do. -/
  multiples : K → Matrix J J F2
  spans_zero : Spans multiples one 0
  spans_point : ∀ v, Spans multiples one (φ v)
  /-- The coefficients of a polynomial that agrees with a table up to rank `d`. -/
  truncate : (Point → Matrix R B F2) → J → Matrix (R × V) (B × V) F2
  linear : Affine truncate
  remainder : ∀ (U : Point → Matrix R B F2) v, (U v ⊗ₖ (1 : Matrix V V F2) + codeword (truncate U) (φ v)).rank ≤ d
  /-- The noise of a MinRank instance, with one row space of dimension `d` in all coefficients. -/
  noise : Law (J → Matrix M (B × V) F2)
  thin : ∀ n ∈ noise.support, ∀ ψ, (codeword n ψ).rank ≤ d
  hard : Pseudorandom ε ((unif (Matrix M (R × V) F2)).prod (noise.prod (unif (J → Matrix R B F2)))) (fun p => p.1)
    fun p j => p.1 * p.2.2 j ⊗ₖ (1 : Matrix V V F2) + p.2.1 j

namespace Lowering
variable {Point J K R R' B V M Γ Q : Type} [Fintype Point] [DecidableEq Point] [Fintype J] [DecidableEq J] [Fintype K]
  [Fintype R] [Fintype R'] [Fintype B] [Fintype V] [DecidableEq V] [Fintype M] [Fintype Γ] [Fintype Q]
  {φ : Point → J → F2} {d g q : ℕ} {ε δ : ℝ} (S : Lowering φ K R B V M d δ) (U : Γ × Point → Matrix R B F2)

theorem oneToOne_kronecker {T : Matrix B Q F2} (h : OneToOne T) : OneToOne (T ⊗ₖ (1 : Matrix V V F2)) := by
  classical
  obtain ⟨L, h⟩ := oneToOne_iff_inverse.1 h
  exact oneToOne_iff_inverse.2 ⟨L ⊗ₖ 1, by rw [← mul_kronecker_mul, h, Matrix.one_mul, one_kronecker_one]⟩

theorem rank_sum_le_card_mul {ι m o : Type} [Fintype ι] [Fintype m] [Fintype o] {f : ι → Matrix m o F2} {r : ℕ}
    (h : ∀ i, (f i).rank ≤ r) : (∑ i, f i).rank ≤ card ι * r :=
  (rank_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ r fun i _ => h i)

/-! ## The reduction -/

/-- The polynomial of group `i`: the truncation of its table, plus `c i`. -/
def lowered (c : Γ → J → Matrix R B F2) (i : Γ) (j : J) : Matrix (R × V) (B × V) F2 :=
  c i j ⊗ₖ (1 : Matrix V V F2) + S.truncate (fun v => U (i, v)) j

/-- The new blocks: the coefficients, multiplied by `A` and masked by the noise `n`. -/
def masked (n : Γ × K → J → Matrix M (B × V) F2) (c : Γ → J → Matrix R B F2) (A : Matrix M (R × V) F2) (x : Γ × J) :
    Matrix M (B × V) F2 :=
  A * S.lowered U c x.1 x.2 + along S.multiples (fun k => n (x.1, k)) x.2

/-- The output of the reduction, if the challenge has the table `U + c` and the syndrome `Y c`. -/
def output (Y : (Γ → J → Matrix R B F2) → Matrix R Q F2) : Law ((Γ × J → Matrix M (B × V) F2) × Matrix M (Q × V) F2) :=
  (S.noise.iid (Γ × K)).bind fun n => (unif (Γ → J → Matrix R B F2)).bind fun c => law fun A : Matrix M (R × V) F2 =>
    (S.masked U n c A, A * Y c ⊗ₖ (1 : Matrix V V F2))

open Classical in
/-- The monomials of the secret point in each group, or zero in a group without an error. -/
def points (φ : Point → J → F2) (ξ : Γ → Point) (T : Γ → Matrix B Q F2) (i : Γ) : J → F2 := if T i = 0 then 0 else φ (ξ i)

/-- The syndrome of the table `U + c`, for the error with the block `T i` at the point `ξ i`. -/
def syndrome (φ : Point → J → F2) (ξ : Γ → Point) (T : Γ → Matrix B Q F2) (c : Γ → J → Matrix R B F2) : Matrix R Q F2 :=
  ∑ i, (U (i, ξ i) + codeword (c i) (points φ ξ T i)) * T i

/-- The reduction is affine, so its outputs for a true and for a uniform syndrome look alike. -/
theorem reduction {β : Law ((Γ → Point) × (Γ → Matrix B Q F2))}
    (hard : Hard R (β.map fun p (x : Γ × Point) => (if x.2 = p.1 x.1 then 1 else 0 : F2) • p.2 x.1) ε) :
    (β.bind fun p => (unif (Γ × Point → Matrix R B F2)).bind fun U => S.output U (syndrome U φ p.1 p.2)) ∼[ε]
      (unif (Γ × Point → Matrix R B F2)).bind fun U => (unif (Matrix R Q F2)).bind fun Y => S.output U fun _ => Y := by
  have linear := S.linear
  let table (c : Γ → J → Matrix R B F2) (x : Γ × Point) := codeword (c x.1) (φ x.2)
  let out (n c) (A : Matrix M (R × V) F2) (U : Γ × Point → Matrix R B F2) (Y : Matrix R Q F2) :=
    (S.masked U n c A, A * Y ⊗ₖ (1 : Matrix V V F2))
  refine (Near.process hard ((S.noise.iid (Γ × K)).prod ((unif (Γ → J → Matrix R B F2)).prod (unif (Matrix M (R × V) F2))))
    (fun k x => out k.1 k.2.1 k.2.2 (x.1 - table k.2.1) x.2) (by unfold out masked lowered; affine)).congr
    (each% β fun p _ => ?real) ?ideal
  all_goals
    unfold output
    refine each% (S.noise.iid (Γ × K)) fun n _ => each% (unif (Γ → J → Matrix R B F2)) fun c _ =>
      each% (unif (Matrix M (R × V) F2)) fun A _ => ?_
  case ideal =>
    exact (law_shift (table c, 0) _).symm.trans
      ((law_congr fun x => by simp).trans (law_prod fun x => out n c A x.1 x.2))
  refine (law_shift (table c) _).symm.trans (law_congr fun U => ?_)
  refine congrArg₂ (out n c A) (add_sub_cancel_right _ _) ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun i _ => ?_))
  rw [Finset.sum_eq_single (p.1 i) (by simp +contextual) (by simp)]
  by_cases zero : p.2 i = 0 <;> simp [points, zero, table]

/-! ## The masks hide all but the values at the secret points -/

/-- The output for fixed `n` and `c`, plus uniform polynomials that vanish at the points `ψ`. -/
def smoothed (ψ : Γ → J → F2) (Y : Matrix R Q F2) (n : Γ × K → J → Matrix M (B × V) F2) (c : Γ → J → Matrix R B F2) :
    Law ((Γ × J → Matrix M (B × V) F2) × Matrix M (Q × V) F2) :=
  law fun p : Matrix M (R × V) F2 × (Γ × K → J → Matrix M (B × V) F2) =>
    (fun x => S.masked U n c p.1 x + vanishing S.multiples (ψ x.1) (fun k => p.2 (x.1, k)) x.2, p.1 * Y ⊗ₖ (1 : Matrix V V F2))

theorem output_near (ψ : Γ → J → F2) (Y : (Γ → Matrix R B F2) → Matrix R Q F2) :
    (S.output U fun c => Y fun i => codeword (c i) (ψ i)) ∼[card (Γ × K) * δ]
      (S.noise.iid (Γ × K)).bind fun n => (unif (Γ → J → Matrix R B F2)).bind fun c =>
        S.smoothed U ψ (Y fun i => codeword (c i) (ψ i)) n c := by
  let act (A : Matrix M (R × V) F2) : Matrix R B F2 →+ Matrix M (B × V) F2 :=
    .mk' (fun X => A * X ⊗ₖ (1 : Matrix V V F2)) fun _ _ => by rw [add_kronecker, Matrix.mul_add]
  have regroup (n : Γ × K → J → Matrix M (B × V) F2) (c : Γ → J → Matrix R B F2) (A) (x : Γ × J) :
      act A (c x.1 x.2) + along S.multiples (fun k => n (x.1, k)) x.2 + A * S.truncate (fun v => U (x.1, v)) x.2 =
        S.masked U n c A x :=
    (add_right_comm _ _ _).trans (congrArg (· + _) (Matrix.mul_add _ _ _).symm)
  refine (absorbs S.multiples (act := act) (fun X => (AffineIn.refl _).additive _ fun _ _ => Matrix.add_mul _ _ _) S.hard ψ
    (fun v p => (fun x : Γ × J => p.2 x.1 x.2 + p.1 * S.truncate (fun v => U (x.1, v)) x.2, p.1 * Y v ⊗ₖ (1 : Matrix V V F2)))
    (by affine)).congr ?_ ?_ <;> refine (S.noise.iid (Γ × K)).bind_congr fun n => Law.bind_congr (unif _) fun c => ?_
  · exact law_congr fun A => Prod.ext (funext (regroup n c A)) rfl
  · refine Eq.trans ?_ (law_prod _).symm
    refine Law.bind_congr (unif _) fun A => law_congr fun W => Prod.ext (funext fun x => ?_) rfl
    exact (add_right_comm _ _ _).trans (congrArg (· + _) (regroup n c A x))

/-- If the syndrome is uniform, then so is the output. -/
theorem uniform_case {Y : Matrix R Q F2} (one : OneToOne Y) : (S.output U fun _ => Y) ∼[card (Γ × K) * δ] unif _ := by
  have uniform (n c) : S.smoothed U 0 Y n c = unif _ := by
    refine law_onto (fun y => ?_) (by unfold masked; affine [vanishing_add])
    obtain ⟨A, hA⟩ := (oneToOne_kronecker one).onto y.2
    choose W hW using fun i => S.spans_zero.onto (y := fun j => y.1 (i, j) - S.masked U n c A (i, j)) (codeword_zero _)
    exact ⟨(A, fun x => W x.1 x.2), Prod.ext (by simp only [Pi.zero_apply, hW, add_sub_cancel]) hA⟩
  simpa only [uniform, Law.bind_const] using S.output_near U 0 fun _ => Y

/-! ## A true syndrome -/

variable (ξ : Γ → Point) (c : Γ → J → Matrix R B F2)

theorem value_lowered (i : Γ) (ψ : J → F2) : codeword (S.lowered U c i) ψ =
    codeword (c i) ψ ⊗ₖ (1 : Matrix V V F2) + codeword (S.truncate fun v => U (i, v)) ψ :=
  (codeword_add_left _ _ _).trans (congrArg (· + _)
    (map_codeword (.mk' (· ⊗ₖ (1 : Matrix V V F2)) fun _ _ => add_kronecker _ _ _) (c i) _).symm)

/-- Up to low rank, the syndrome of the table is the syndrome of the polynomials. -/
theorem syndrome_lowered (T : Γ → Matrix B Q F2) : ∃ Δ : Matrix (R × V) (Q × V) F2, Δ.rank ≤ card Γ * d ∧
    syndrome U φ ξ T c ⊗ₖ (1 : Matrix V V F2) =
      ∑ i, codeword (S.lowered U c i) (points φ ξ T i) * T i ⊗ₖ (1 : Matrix V V F2) + Δ := by
  refine ⟨∑ i, (U (i, ξ i) ⊗ₖ (1 : Matrix V V F2) + codeword (S.truncate fun v => U (i, v)) (φ (ξ i))) *
    T i ⊗ₖ (1 : Matrix V V F2),
    rank_sum_le_card_mul fun i => (rank_mul_le_left _ _).trans (S.remainder (fun v => U (i, v)) _), ?_⟩
  refine (map_sum (AddMonoidHom.mk' (· ⊗ₖ (1 : Matrix V V F2)) fun _ _ => add_kronecker _ _ _) _ _).trans
    (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) Finset.sum_add_distrib)
  by_cases zero : T i = 0
  · simp [zero]
  rw [AddMonoidHom.mk'_apply, value_lowered, ← Matrix.add_mul, points, ite_eq_right zero]
  conv_lhs => rw [← Matrix.one_mul (1 : Matrix V V F2), mul_kronecker_mul, add_kronecker]
  exact congrArg (· * _) (by cancel_pairs)

variable [DecidableEq Γ] [DecidableEq B]

/-- The values of the polynomials at the secret points have independent columns. -/
def Separated : Prop := ∃ L : Γ → Matrix (B × V) (R × V) F2,
  ∀ i i', L i * codeword (S.lowered U c i') (φ (ξ i')) = if i = i' then 1 else 0

theorem pr_not_separated (room : card Γ * card B + card V + g ≤ card R) :
    ((unif (Γ → J → Matrix R B F2)).pr fun c => ¬S.Separated U ξ c) ≤ card V * (1 / 2 ^ g) := by
  have uniform := law_onto (f := fun (c : Γ → J → Matrix R B F2) i => codeword (c i) (φ (ξ i)))
    fun Λ => ⟨fun i => Pi.single S.one (Λ i), by simp [codeword_def, Pi.single_apply, S.constant]⟩
  simp only [Separated, value_lowered]
  exact (pr_no_left_inverses (fun i => codeword (S.truncate fun v => U (i, v)) (φ (ξ i))) room).trans_eq'
    (pr_unif_comp uniform _).symm

variable {T : Γ → Matrix B Q F2}

/-- If they do, the masked output is a uniform instance with nearly the same error, and independent noise of low rank. -/
theorem smoothed_eq_noisy (clean : ∀ i, ZeroOrActive (T i)) (low : card Γ * d + card Γ * (card K * d) ≤ q)
    (columns : 4 * q ≤ card Q * card V) {n} (hn : n ∈ (S.noise.iid (Γ × K)).support) (separated : S.Separated U ξ c) :
    ∃ ρ : Law (NoisySum Γ Point M (B × V) (Q × V)), (∀ e ∈ ρ.support, e.Faint q) ∧
      S.smoothed U (points φ ξ T) (syndrome U φ ξ T c) n c = ρ.bind (NoisySum.sample φ) := by
  classical
  obtain ⟨L, inverse⟩ := separated
  obtain ⟨Δ, defect, split⟩ := S.syndrome_lowered U ξ c T
  let ψ := points φ ξ T
  let T' (i) := T i ⊗ₖ (1 : Matrix V V F2) + L i * Δ
  let D (i) := along S.multiples fun k => n (i, k)
  refine ⟨law fun F : Matrix M (R × V) F2 => ⟨ξ, fun i => if T i = 0 then 0 else T' i,
    (F - ∑ i, F * codeword (S.lowered U c i) (ψ i) * L i) * Δ - ∑ i, codeword (D i) (ψ i) * T' i⟩, fun _ h => ?_, ?_⟩
  · -- The noise is faint.
    rw [mem_support_law] at h
    obtain ⟨F, rfl⟩ := h
    refine ⟨(rank_sub_le _ _).trans (le_trans (Nat.add_le_add ((rank_mul_le_right _ _).trans defect)
      (rank_sum_le_card_mul fun i => (rank_mul_le_left _ _).trans ?_)) low), fun i => (clean i).elim (.inl <| ite_eq_left ·) ?_⟩
    · rw [value_along]
      exact rank_sum_le_card_mul fun k => S.thin _ (Law.mem_support_pi.1 hn _) _
    · intro one
      have full := rank_le_rank_add_add_rank (T i ⊗ₖ (1 : Matrix V V F2)) (L i * Δ)
      have := rank_mul_le_right (L i) Δ
      rw [oneToOne_iff_rank.1 (oneToOne_kronecker one), card_prod] at full
      dsimp only [T']
      split_ifs
      exacts [.inl rfl, .inr (by omega)]
  -- The masks make the polynomials uniform, except at the secret points.
  have spans (i) : Spans S.multiples S.one (ψ i) := by
    unfold ψ points
    split_ifs
    exacts [S.spans_zero, S.spans_point _]
  have range (H : Γ → J → Matrix M (B × V) F2) (zero : ∀ i, codeword (H i) (ψ i) = 0) :
      ∃ W : Γ × K → J → Matrix M (B × V) F2, (fun i => vanishing S.multiples (ψ i) fun k => W (i, k)) = H := by
    choose W hW using fun i => (spans i).onto (zero i)
    exact ⟨fun x => W x.1 x.2, funext hW⟩
  have unused (i) : ψ i = 0 ↔ T i = 0 := by
    have : φ (ξ i) ≠ 0 := fun zero => one_ne_zero ((S.constant (ξ i)).symm.trans (congrFun zero _))
    simp [ψ, points, this]
  have used {i} (h : T i ≠ 0) : ψ i = φ (ξ i) := by simp [ψ, points, h]
  rw [smoothed, split]
  refine (syndrome_with_noise (ψ := ψ) (S.lowered U c) D (L := L) (T := fun i => T i ⊗ₖ (1 : Matrix V V F2))
    (K := fun (W : Γ × K → J → Matrix M (B × V) F2) i => vanishing S.multiples (ψ i) fun k => W (i, k))
    (by affine [vanishing_add]) (fun H => ⟨fun ⟨W, e⟩ i => e ▸ value_vanishing _ _ _, range H⟩)
    (fun i i' h => by rw [used (mt (unused i').2 h), inverse]) (fun i h => by simp [(unused i).1 h]) Δ).trans ?_
  refine (unif (Matrix M (R × V) F2)).bind_congr fun F => law_congr fun H =>
    congrArg (fun W => (H, dot H W + _)) (funext fun x => ?_)
  by_cases zero : T x.1 = 0
  · simp only [(unused _).2 zero, ite_eq_left zero, Pi.zero_apply, zero_smul, smul_zero]
  · simp only [used zero, ite_eq_right zero, T']

/-- For a true syndrome, the output looks like a uniform instance with faint noise. -/
theorem real_case (clean : ∀ i, ZeroOrActive (T i)) (room : card Γ * card B + card V + g ≤ card R)
    (low : card Γ * d + card Γ * (card K * d) ≤ q) (columns : 4 * q ≤ card Q * card V) :
    NoisySum.LooksNoisy φ q (card (Γ × K) * δ + card V * (1 / 2 ^ g)) (S.output U (syndrome U φ ξ T)) :=
  .of_near (S.output_near U (points φ ξ T) fun v => ∑ i, (U (i, ξ i) + v i) * T i) <| .bind _ fun _ hn =>
    .of_mostly ξ (S.pr_not_separated U ξ room) fun c => S.smoothed_eq_noisy U ξ c clean low columns hn

/-- **Polynomials of low degree** (Lemma 17.4). -/
theorem hardSums (h : HardSums R Γ B Q (fun ξ v : Point => if v = ξ then 1 else 0) ε) {n : ℕ} {ε' : ℝ}
    (room : card Γ * card B + card V + g ≤ card R) (wide : card Q + g ≤ card R) (small : 1 / 2 ^ g ≤ ε)
    (low : card Γ * d + card Γ * (card K * d) ≤ q) (columns : 4 * q ≤ card Q * card V)
    (tall : q ≤ card R') (rows : 7 * card R' ≤ card M)
    (loss : 2 * (card (Γ × K) * δ) + (card V + 2) * ε ≤ ε') (small' : 1 / 2 ^ q ≤ ε') (tiny : (n * (1 / 2 ^ q) : ℝ) ≤ 1 / 8)
    (hM : card M ≤ n) (hJ : card (Γ × J) ≤ n) (hB : card (B × V) ≤ n) (hQ : card (Q × V) ≤ n) (S : Lowering φ K R B V M d δ) :
    HardSums R' Γ (B × V) (Fin q) φ (removalError n ε') := by
  obtain ⟨β, clean, hard⟩ := h
  have hδ := S.hard.nonneg
  obtain ⟨ρ, faint, real⟩ := NoisySum.LooksNoisy.bind β fun p hp =>
    .bind (unif (Γ × Point → Matrix R B F2)) fun U _ => S.real_case U p.1 (clean p hp) room low columns
  have ideal := Near.bind (unif (Γ × Point → Matrix R B F2)) fun U _ =>
    Near.bind_unless _ (pr_not_oneToOne wide) (by positivity) fun Y _ one => S.uniform_case U one
  simp only [Law.bind_const] at ideal
  have : card V * (1 / 2 ^ g) ≤ card V * ε := by gcongr
  exact NoisySum.hardSums (((real.symm.trans (S.reduction hard)).trans ideal).mono (by linarith)) faint S.constant
    (by rw [card_prod]; omega) tall rows small' tiny hM hJ hB hQ

end Lowering
end OneHardCode
