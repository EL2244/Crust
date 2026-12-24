import ThreeXors.Compression.Decoding.RandomTablesOfPrograms
import ThreeXors.Compression.Decoding.SeededCompressionSchemes
import Foundations.Bits.Renaming
import Foundations.Math.Sizes
import Foundations.Prob.Majority
import Foundations.Prob.SharedCirc

/-! # From encodings to a compression scheme

The second half of the proof of Theorem 13.8. A compressed encoding lists the entries of q independent encodings at
those points of a fixed list J that lie in the public set. The decoder completes each encoding by linear algebra and
takes the majority. Security and the bounds on sizes hold for every list, and correctness holds for a list that
`Spans`. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys

namespace SeededTables
variable {W I Ω K K' A R : Type} {d M : ℕ} (X : SeededTables W I Ω K K' A R d)

/-- The vector f_k(x): the entries of the spanning tables at a point of the public set, and 0 at other points. -/
def vector (k : K) (x : W × I) : V d := X.ind k x • X.span k x

/-- The property of the list `J` in Lemma 13.7. On average over the seed, the vectors of its points span those of all
but a fraction `δ` of the points. -/
def Spans [Finite W] [Nonempty W] [Finite I] [Nonempty I] [Finite K] [Nonempty K] (J : Fin M → W × I) (δ : ℝ) : Prop :=
  ((unif (K × W × I)).pr fun p => X.vector p.1 p.2 ∉ Submodule.span F2 (Set.range fun j => X.vector p.1 (J j))) ≤ δ

/-- The map `solve` does the job of Gaussian elimination (Lemma 12.3): it writes each vector in the span of a family as
a linear combination of that family. -/
def _root_.Pke.IndependentFactors.Solves (solve : (Fin M → V d) → V d → V M) : Prop :=
  ∀ v b, b ∈ Submodule.span F2 (Set.range v) → b = ∑ j, solve v b j • v j

/-- The compression scheme with `q` encodings and the list `J`. A point is good if it lies in the public set and `solve`
expresses its vector by those of the list. The decoder applies the same coefficients to each encoding. -/
def texts (J : Fin M → W × I) (solve : (Fin M → V d) → V d → V M) (q : ℕ) :
    SeededTexts W I Ω K K' (A × V M) (Fin q → R) (Fin q → V M) where
  coin := X.coin
  columns := X.columns
  aux k := (X.aux k, fun j => X.ind k.1 (J j))
  make p ρ h j := p.1.2 j * X.table (p.1.1, p.2) (ρ h) (J j)
  good p := if X.ind p.1 p.2 = 1 ∧ X.vector p.1 p.2 =
    ∑ j, solve (fun j => X.vector p.1 (J j)) (X.vector p.1 p.2) j • X.vector p.1 (J j) then 1 else 0
  read p := majority fun h => ∑ j, solve (fun j => X.vector p.1.1 (J j)) (X.vector p.1.1 p.2) j * p.1.2 h j

variable {X} {J : Fin M → W × I} {solve : (Fin M → V d) → V d → V M} {q : ℕ}

/-- Which points are good, spelled out. -/
theorem good_texts {p : K × W × I} : (X.texts J solve q).good p = 1 ↔ X.ind p.1 p.2 = 1 ∧ X.vector p.1 p.2 =
    ∑ j, solve (fun j => X.vector p.1 (J j)) (X.vector p.1 p.2) j • X.vector p.1 (J j) := by
  simp [texts]

/-- The coefficients that express the vector of a point also give the entry there of any combination of the spanning
tables, from its published entries. -/
private theorem entry_eq_sum_of_listed {k : K} {T : W × I → F2} {c : V d}
    (range : ∀ x, X.ind k x = 1 → T x = ∑ i, c i * X.span k x i) {x : W × I} {s : V M} (named : X.ind k x = 1)
    (eq : X.vector k x = ∑ j, s j • X.vector k (J j)) : ∑ j, s j * (X.ind k (J j) * T (J j)) = T x := by
  have value (y) : X.ind k y * T y = ∑ i, c i * X.vector k y i := by
    rcases F2.eq_zero_or_one (X.ind k y) with h | h
    · simp [vector, h]
    · simp [vector, h, range y h]
  rw [← one_mul (T x), ← named, value x, eq]
  simp only [value, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm (s _)]
  exact Finset.sum_comm

variable [Finite W] [Finite I]

section Laws
variable [Finite K] [Nonempty K] [Finite K'] [Nonempty K'] [Finite R] [Nonempty R] [Zero Ω]

/-- Correctness, as in Theorem 13.8(a). At a good point the decoder takes the majority of `q` independent biased bits,
and at least a fraction 2/D − 1/D of the points is good. -/
theorem Correct.texts [Nonempty W] [Nonempty I] {D : ℕ} {η : ℝ} (h : X.Correct D η) (hη : 0 ≤ η)
    (solves : Solves solve) (spans : X.Spans J (1 / D)) : (X.texts J solve q).Correct D ((1 - η ^ 2) ^ q) := by
  refine ⟨h.zero, fun k k' P x good => ?_, ?_, h.columns⟩
  -- At a good point the decoder recovers the entry of each encoding, and their majority is rarely wrong.
  · obtain ⟨named, eq⟩ := good_texts.1 good
    have read (ρ) := (h.range k k' P ρ).elim fun _ range => entry_eq_sum_of_listed range named eq
    simpa only [SeededTables.texts, Fintype.card_fin, read] using
      pr_majority_ne_le (ι := Fin q) (X := fun _ ρ => X.table (X.aux (k, k'), P) ρ x) hη fun _ => h.bias k k' P x named
  -- A point of the public set is good unless its vector lies outside the span of the list.
  · have := (h.dense.trans (Law.pr_mono _ fun p named => or_iff_not_imp_right.2 fun mem =>
      (good_texts (J := J) (q := q)).2 ⟨named, solves _ _ (not_not.1 mem)⟩)).trans (Law.pr_or_le ..)
    rw [Spans] at spans
    linarith [show (2 : ℝ) / D = 1 / D + 1 / D by ring]

/-- Security, as in Theorem 13.8(b). The encodings are replaced one at a time, and the reduction makes the others itself
from the seed. -/
theorem Secure.texts [Finite Ω] [Bits Ω] [Bits K] [Bits K'] [Bits A] [Bits R] {S S' Z σ c : ℕ} {ε : ℝ}
    (h : X.Secure S ε) (sized : X.Sized Z σ c) (hS : S' + (2 * Z + q * (M * (σ + 1))) ≤ S) :
    (X.texts J solve q).Secure S' ((q + 1) * ε) := by
  have nonneg := h.coin.nonneg
  refine ⟨h.coin.mono (by omega) (by nlinarith [Nat.cast_nonneg (α := ℝ) q]), fun k' P P' same => ?_⟩
  -- Show the distinguisher the public set and the precomputed string together with the seed.
  have work : HasCirc (fun p : K × (W × I → F2) => ((p.1, X.ind p.1, X.aux (p.1, k')), fun j => p.2 (J j))) (Z + Z) :=
    (((IsProj.id.fst.hasCirc (s := 0)).prodMk ((sized.ind.comp_proj IsProj.id.fst).prodMk
      (sized.aux.comp_proj (by fun_prop)))).prodMk (IsProj.hasCirc (s := 0) (by fun_prop))).mono (by omega)
  -- From these, the listed entries of an encoding with fixed randomness cost M(σ + 1) gates.
  have copy (P ρ) : HasCirc (fun (p : K × (W × I → F2) × A) j => p.2.1 (J j) * X.table (p.2.2, P) ρ (J j))
      (M * (σ + 1)) :=
    (HasCirc.pi_const fun j => (IsProj.hasCirc (s := 0) (by fun_prop)).mul ((sized.table (J j)).comp_proj
      (f := fun p : K × (W × I → F2) × A => ((p.2.2, P), ρ)) (by fun_prop))).mono (by simp)
  -- One encoding hides the program, and by a hybrid argument so do `q` of them.
  have one := (h.table k' P P' same).map work (s' := S' + q * (M * (σ + 1))) (by omega)
  have := Indist.sharedKey_circ (ι := Fin q) (key := fun k => (k, X.ind k, X.aux (k, k'))) (s' := S')
    (X := fun _ p ρ j => p.2.1 (J j) * X.table (p.2.2, P) ρ (J j))
    (Y := fun _ p ρ j => p.2.1 (J j) * X.table (p.2.2, P') ρ (J j)) (fun _ => one) (fun _ => copy P) (fun _ => copy P')
    (by simp)
  exact (this.map_proj (f := fun p => (p.1.1, p.2)) (by fun_prop)).mono le_rfl (by simp; nlinarith)

end Laws

/-- The sizes in Theorem 13.8, if solving the linear system costs `s` gates and the majority costs `m`. -/
theorem Sized.texts [Bits W] [Faithful W] [Bits I] [Faithful I] [Bits Ω] [Bits K] [Bits K'] [Bits A] [Bits R]
    {Z σ c s m Z₀ Z₁ Z₂ : ℕ} (h : X.Sized Z σ c) (solver : HasCirc (fun p : _ × _ => solve p.1 p.2) s)
    (vote : HasCirc (majority (ι := Fin q)) m) (hZ₀ : 2 * Z + M ≤ Z₀) (hZ₁ : q * (M * (σ + 2) + c) + c ≤ Z₁)
    (hZ₂ : 2 * Z + Nat.card (W × I) * (len W + len I + 3 * d + 2) + s + 2 * (M * d + d + 1) + m + 2 * (q * M) ≤ Z₂) :
    (X.texts J solve q).Sized Z₀ Z₁ Z₂ := by
  classical
  have := Fintype.ofFinite W
  have := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card] at hZ₂
  have lens := h.lens
  have seeds := h.seeds
  -- The decoder computes the vectors of all points from the seed, looks up those of its point and of the list, and
  -- solves for the coefficients.
  have tables : HasCirc (fun k x => (X.ind k x, X.vector k x)) (2 * Z + Fintype.card (W × I) * d) := by
    have cells : HasCirc (fun (p : (W × I → F2) × (W × I → V d)) x => (p.1 x, p.1 x • p.2 x)) _ :=
      .pi_const fun x => (IsProj.hasCirc (s := 0) (by fun_prop)).prodMk
        ((IsProj.hasCirc (s := 0) (by fun_prop)).smul (IsProj.hasCirc (s := 0) (by fun_prop)))
    exact (cells.comp (h.ind.prodMk h.span)).mono (by simp; omega)
  have look : HasCirc (fun p : (W × I → F2 × V d) × W × I => (p.1 p.2, fun j => (p.1 (J j)).2)) _ :=
    ((IsProj.id.fst.hasCirc (s := 0)).lookup (IsProj.id.snd.hasCirc (s := 0))).prodMk
      (IsProj.hasCirc (s := 0) (by fun_prop))
  have solved : HasCirc (fun p : (F2 × V d) × (Fin M → V d) => (p, solve p.2 p.1.2)) _ :=
    (IsProj.id.hasCirc (s := 0)).prodMk (solver.comp_proj (f := fun p : (F2 × V d) × _ => (p.2, p.1.2)) (by fun_prop))
  have coef := (solved.comp (look.comp ((tables.comp_proj (IsProj.id (α := K × W × I)).fst).prodMk
    (IsProj.id.snd.hasCirc (s := 0))))).mono
      (t := 2 * Z + Fintype.card (W × I) * (len W + len I + 3 * d + 2) + s) (by simp [mul_add]; ring_nf; omega)
  generalize 2 * Z + Fintype.card (W × I) * (len W + len I + 3 * d + 2) + s = t at coef hZ₂
  -- The work on the seeds.
  refine ⟨(h.aux.prodMk ((IsProj.comp_circ (g := fun (T : W × I → F2) j => T (J j)) (by fun_prop) h.ind).comp_proj
    IsProj.id.fst)).mono (by omega), h.columns.mono (by omega), fun o => (h.coin o).mono (by omega), by simp; omega,
    ?_, ?_, ?_, ?_⟩
  -- Making a compressed encoding takes qM entries.
  · refine (HasCirc.pi_const fun i => HasCirc.pi_const fun j => (IsProj.hasCirc (s := 0) (by fun_prop)).mul
      ((h.table (J j)).comp_proj (f := fun p : ((A × V M) × Cellwise W I Ω) × (Fin q → R) =>
        ((p.1.1.1, p.1.2), p.2 i)) (by fun_prop))).mono (le_trans ?_ hZ₁)
    simp only [Fintype.card_fin]
    exact le_add_right (Nat.mul_le_mul_left q (le_add_right (Nat.mul_le_mul_left M (by omega))))
  -- The lengths.
  · refine le_trans ?_ hZ₁
    rw [len_fun (α := R), len_fun (α := V M), Fintype.card_fin, add_assoc, ← mul_add, add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_left q (by simp [mul_add]; omega)) (by omega)
  -- Testing whether a point is good.
  · have test : HasCirc (fun p : ((F2 × V d) × (Fin M → V d)) × V M =>
        p.1.1.1 * if p.1.1.2 = ∑ j, p.2 j • p.1.2 j then 1 else 0) _ :=
      (IsProj.hasCirc (s := 0) (by fun_prop)).mul ((IsProj.hasCirc (s := 0) (by fun_prop)).eqTest
        (.sum Finset.univ fun j _ =>
          (IsProj.hasCirc (s := 0) (by fun_prop)).smul (IsProj.hasCirc (s := 0) (by fun_prop))))
    refine ((test.comp coef).congr fun p => ?_).mono (by simp [mul_add]; omega)
    rcases F2.eq_zero_or_one (X.ind p.1 p.2) with e | e <;> simp [SeededTables.texts, e]
  -- Decoding takes `q` linear combinations and their majority.
  · have count : HasCirc (fun p : ((K × (Fin q → V M)) × W × I) × ((F2 × V d) × (Fin M → V d)) × V M =>
        majority fun i => ∑ j, p.2.2 j * p.1.1.2 i j) _ :=
      vote.comp (.pi_const fun i => .sum Finset.univ fun j _ => IsProj.op (· * ·) (by fun_prop) (by fun_prop))
    exact ((coef.comp_proj (f := fun p : (K × (Fin q → V M)) × W × I => (p.1.1, p.2)) (by fun_prop)).share
      count).mono (by simp [← mul_assoc]; omega)

end SeededTables

end Pke.IndependentFactors
