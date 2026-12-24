import OneHardCode.Hinting.HiddenBit
import OneHardCode.MinRank.Registers
import PlainMinRank.Definitions.Primitives
import Shared.LinearAlgebra.Rank

/-!
# The three primitives, in the form in which the paper on plain MinRank (note 000068) asks for them

This file only translates. In that paper a pad has an exact number of public matrices, a generator is a product of matrices, and a
hinting circuit is a list of affine forms. Each of these is an affine function of what our constructions publish.
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Cryptography Fintype
open PlainMinRank (Circuits Form XorAndCircuit)

variable {l K K' r M k c S : ℕ} {ε δ : ℝ}

/-! ## Pads -/

/-- Further public matrices can be zero. -/
theorem matrixPad_more (h : MatrixPad l K r ε) (le : K ≤ K') : MatrixPad l K' r ε := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le le
  refine Hides.map h id (fun A i => Sum.elim A (0 : Fin extra → Square l) (finSumFinEquiv.symm i)) (fun U A ⟨s, low⟩ =>
    ⟨fun i => Sum.elim s (0 : Fin extra → F2) (finSumFinEquiv.symm i), by simpa [codeword_def, Fin.sum_univ_add] using low⟩)
    (.pi fun i => by cases finSumFinEquiv.symm i <;> dsimp only [Sum.elim] <;> affine)

/-- A basis is a pad without noise. -/
theorem matrixPad_basis (hε : 0 ≤ ε) : MatrixPad l (4 ^ l) r ε := by
  have basis : Module.Basis (Fin (dim (Square l))) F2 (Square l) := Module.finBasis F2 _
  refine matrixPad_more ((Hides.const (⇑basis) fun U => ⟨basis.equivFun U, ?_⟩).mono hε) (by simp [← mul_pow])
  simp only [codeword_def, basis.sum_equivFun, F2.module_add_self U, Matrix.rank_zero, Nat.zero_le]

/-- Hiding a uniform matrix gives a pad distribution. -/
theorem hasPad (h : MatrixPad l K r ε) (le : K ≤ K') (error : (S + 1) * (2 * ε) ≤ δ) :
    Circuits.classical.HasPad (min K' (4 ^ l)) {E : Square l | E.rank ≤ r} S δ := by
  have pad : MatrixPad l (min K' (4 ^ l)) r ε := by
    rcases min_choice K' (4 ^ l) with e | e <;> rw [e]
    exacts [matrixPad_more h le, matrixPad_basis (Hides.nonneg h)]
  obtain ⟨μ, holds, pseudorandom⟩ := Hides.exists_pseudorandom pad
  choose! secret low using holds
  refine ⟨μ.map fun x => (x.1, secret x, x.2 + codeword x.1 (secret x)), always_map low,
    ((pseudorandom.near.congr ?_ rfl).indist S).mono le_rfl error⟩
  rw [Law.map_map]
  exact μ.map_congr fun x => Prod.ext rfl (show x.2 = codeword x.1 (secret x) + (x.2 + codeword x.1 (secret x)) by cancel_pairs)

/-! ## The generator -/

/-- The bits of the key are the symbols, and the program is the table of the steps of `exists_product`. -/
theorem Generator.hasProgramGenerator {𝒦 : Type} [Fintype 𝒦] [Nonempty 𝒦] {dmin size leaves degree L d : ℕ}
    (G : Generator 𝒦 (Fin (2 ^ dmin)) size leaves degree ε) (keys : card 𝒦 < 2 ^ (L - 1)) (wide : 2 ^ dmin + 1 + leaves ≤ 2 ^ d)
    (long : 2 ^ dmin * ((card 𝒦 + 2) * leaves) + 2 ≤ 2 ^ d) (error : (S + 1) * (2 * ε) ≤ δ) :
    Circuits.classical.HasProgramGenerator dmin L d S δ := by
  obtain ⟨W, stream, -, -, formula, -, hides⟩ := G
  obtain ⟨steps, nonempty, short, linear, value⟩ := exists_product formula wide
  obtain ⟨μ, holds, pseudorandom⟩ := hides.exists_pseudorandom
  choose! key holds using holds
  have first : Fin d := ⟨0, Nat.pos_of_ne_zero fun e => by simp [e] at long⟩
  have each (i) := linear _ (steps.get_mem i)
  have near := pseudorandom.near.map fun x => (fun i (symbol : Str d) => (steps.get i).2 x.1 (symbol first), x.2)
  refine ⟨by omega, card 𝒦, steps.length, fun i => equivFin 𝒦 (steps.get i).1,
    μ.map fun x => (fun i symbol => (steps.get i).2 x.1 (symbol first), fun j _ => key x ((equivFin 𝒦).symm j)), keys, nonempty,
    by omega, ((near.congr ?_ rfl).indist S).mono le_rfl error⟩
  rw [Law.map_map, Law.map_map]
  refine μ.map_congr_support fun x mem =>
    Prod.ext rfl (funext fun o => ((value (x.1, key x) o).trans (congrFun (holds x mem) o)).symm.trans ?_)
  have listed : (steps.map fun s => s.2 x.1 (key x s.1)) = List.ofFn fun i => (steps.get i).2 x.1 (key x (steps.get i).1) :=
    (List.ofFn_getElem_eq_map _ _).symm
  simp only [product, Equiv.symm_apply_apply, listed]

/-! ## Hinting circuits -/

/-- The values `v` of the gates: each is a product of two affine functions of the input and the earlier gates. -/
theorem exists_gates {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {f : X → Y} {n : ℕ} (h : Ands f n) : ∃ v a b : X → ℕ → F2,
    (∀ x i, v x i = a x i * b x i) ∧ (∀ i, AffineIn (fun x => (x, fun w : Fin i => v x w)) fun x => (a x i, b x i)) ∧
      AffineIn (fun x => (x, fun w : Fin n => v x w)) f := by
  induction h with
  | of_affine h => exact ⟨0, 0, 0, by simp, fun _ => .const (0, 0), (AffineIn.refl _).fst.map h⟩
  | @gate X _ α β g n hα hβ _ ih =>
    obtain ⟨v, a, b, gate, inputs, output⟩ := ih
    let push (first : X → F2) (rest : X × F2 → ℕ → F2) (x : X) (i : ℕ) : F2 := i.casesOn (first x) (rest (x, α x * β x))
    have earlier (i : ℕ) : AffineIn (fun x => (x, fun w : Fin (i + 1) => push (fun x => α x * β x) v x w))
        fun x => ((x, α x * β x), fun w : Fin i => v (x, α x * β x) w) :=
      ((AffineIn.refl fun x => (x, fun w : Fin (i + 1) => push (fun x => α x * β x) v x w)).additive
        (fun p : X × Str (i + 1) => ((p.1, p.2 ⟨0, i.succ_pos⟩), fun w : Fin i => p.2 w.succ)) fun _ _ => rfl :)
    exact ⟨push (fun x => α x * β x) v, push α a, push β b, fun | _, 0 => rfl | _, i + 1 => gate _ i,
      fun | 0 => (AffineIn.refl _).fst.map (AffineIn.pair hα hβ) | i + 1 => (inputs i).through _ (earlier i),
      output.through _ (earlier n)⟩

/-- The public string enters a form through its constant term only. -/
theorem exists_form {P : Type} [AddCommGroup P] {n : ℕ} {v : P × Str M → Str n} {f : P × Str M → F2}
    (h : AffineIn (fun x => (x, v x)) f) : ∃ φ : P → Form M n, Affine φ ∧ ∀ x, (φ x.1).eval x.2 (v x) = f x := by
  obtain ⟨ℓ, c, h⟩ := h
  have row {m : ℕ} (ψ : Str m → F2) (adds : ∀ x y, ψ (x + y) = ψ x + ψ y) (x) : (fun i => ψ (Pi.single i 1)) ⬝ᵥ x = ψ x := by
    have := map_codeword (.mk' ψ adds) (fun i => Pi.single i 1) x
    rw [codeword_def, ← pi_eq_sum_univ'] at this
    exact (dotProduct_comm ..).trans this.symm
  refine ⟨fun p => (c + ℓ ((p, 0), 0), fun i => ℓ ((0, Pi.single i 1), 0), fun i => ℓ (0, Pi.single i 1)), by affine, fun x => ?_⟩
  simp only [Form.eval]
  rw [row (fun u => ℓ ((0, u), 0)) (by simp [← map_add]), row (fun g => ℓ (0, g)) (by simp [← map_add]), h, add_comm _ c]
  simp [add_assoc, ← map_add]

/-- Wiring a public string into a circuit gives a list of forms that is affine in the string. -/
theorem exists_xorAndCircuit {P : Type} [AddCommGroup P] {g : ℕ} {hidden : P × Str M → F2} {out : P × Str M → Fin M × Fin k → F2}
    (ands : Ands (fun p => (hidden p, out p)) g) :
    ∃ C : P → XorAndCircuit M g k, (Affine fun p => ((C p).gate, (C p).hidden, (C p).label)) ∧
      (∀ x, (C x.1).hidden.eval x.2 ((C x.1).value x.2) = hidden x) ∧
      ∀ x i e, ((C x.1).label i e).eval x.2 ((C x.1).value x.2) = out x (i, e) := by
  obtain ⟨v, a, b, gate, inputs, output⟩ := exists_gates ands
  choose left hleft valueLeft using fun i : Fin g => exists_form (inputs i).fst
  choose right hright valueRight using fun i : Fin g => exists_form (inputs i).snd
  obtain ⟨bit, hbit, valueBit⟩ := exists_form output.fst
  choose label hlabel valueLabel using fun i e => exists_form (output.snd.additive (· (i, e)) fun _ _ => rfl)
  let C (p : P) : XorAndCircuit M g k := ⟨fun i => (left i p, right i p), bit p, fun i e => label i e p⟩
  have value (x : P × Str M) : (C x.1).value x.2 = fun i => v x i.1 := by
    refine funext fun ⟨i, lt⟩ => ?_
    induction i using Nat.strongRecOn with | _ i ih => ?_
    rw [XorAndCircuit.value]
    simp only [fun w : Fin i => ih w w.2]
    exact (congrArg₂ (· * ·) (valueLeft ⟨i, lt⟩ x) (valueRight ⟨i, lt⟩ x)).trans (gate x i).symm
  exact ⟨C, AffineIn.pair (.pi fun i => AffineIn.pair (hleft i) (hright i)) (AffineIn.pair hbit (.pi fun i => .pi (hlabel i))),
    fun x => by rw [value]; exact valueBit x, fun x i e => by rw [value]; exact valueLabel i e x⟩

theorem HintingCircuit.hasHintingCircuit {gates : ℕ} (h : HintingCircuit M k gates ε) (few : gates ≤ (M * k) ^ c / 2)
    (error : (S + 1) * ε ≤ δ) : Circuits.classical.HasHintingCircuit c M k S δ := by
  obtain ⟨P, hidden, out, μ, ands, correct, hides⟩ := h
  obtain ⟨C, linear, bit, labels⟩ := exists_xorAndCircuit (ands.mono few)
  refine ⟨fun τ => (μ τ).map fun x => (x.2, C x.1), fun τ u _ drawn => ?_, ?_⟩
  · obtain ⟨x, mem, eq⟩ := Law.mem_support_map.1 drawn
    cases eq
    exact (bit x).trans (correct τ x mem)
  have table (x : P × Str M) : (C x.1).withLabels x.2 = (withTable out x).map fun q => (C q.1.1, fun i β e => q.1.2 (i, e) β) := by
    simp only [XorAndCircuit.withLabels, labels, withTable, law_map]
    exact (law_equiv (Equiv.curry ..) _).symm
  have near := hides.map (fun q => (((C q.1).gate, (C q.1).hidden, (C q.1).label), fun i β e => q.2 (i, e) β))
    (AffineIn.pair ((AffineIn.refl _).fst.map linear) (by affine))
  simp only [Law.map_bind, table]
  exact (((near.indist S).mono le_rfl error).map_proj
    (f := fun q => ((⟨q.1.1, q.1.2.1, q.1.2.2⟩ : XorAndCircuit M ((M * k) ^ c / 2) k), q.2))
    fun j => .inl ⟨j, by cases j <;> rfl⟩ :)

/-! ## The conclusion -/

/-- Support learning over any finite index sets. -/
theorem supportLearning_of_near {m b K r v : Type} [Fintype m] [Fintype b] [Fintype K] [Fintype r] [Fintype v]
    (h : PlainMinRank.supportLearning (card m) (card b) (card K) (card r) (card v) ∼[ε] unif _) : SupportLearning m b K r v ε := by
  let shape (p q : Type) [Fintype p] [Fintype q] : PlainMinRank.Mat (card p) (card q) ≃ Matrix p q F2 :=
    Matrix.reindex (equivFin p).symm (equivFin q).symm
  let list (ι : Type) [Fintype ι] {A B : Type} (e : A ≃ B) : (Fin (card ι) → A) ≃ (ι → B) := (equivFin ι).symm.arrowCongr e
  refine (pseudorandom_iff_near_unif (Law.prod_map_fst _ _)).2 ((h.map ((list K (shape m b)).prodCongr (list v (shape m b)))
    ((AffineIn.refl _).additive _ fun _ _ => rfl)).congr ?_ (law_bijective (Equiv.bijective _)))
  rw [unif_prod_unif, unif_map, ← law_equiv ((list K (shape m b)).prodCongr
    ((list v (list K (.refl F2))).prodCongr ((shape m r).prodCongr (list v (shape r b)))))]
  simp only [PlainMinRank.supportLearning, Law.bind_eq, Law.pure_eq]
  draws
  refine Law.bind_congr _ fun A => Law.bind_congr _ fun s => Law.bind_congr _ fun X => Law.bind_congr _ fun Q =>
    congrArg _ (Prod.ext rfl (funext fun j => ?_))
  refine congrArg₂ (· + ·) (?_ : shape m b (codeword A (s (equivFin v j))) = _) (?_ : shape m b (X * Q (equivFin v j)) = _)
  · exact (map_codeword (.mk' (shape m b) fun _ _ => rfl) ..).trans ((equivFin K).sum_comp _).symm
  · exact Matrix.ext fun x y => ((equivFin r).sum_comp fun i => X (equivFin m x) i * Q (equivFin v j) i (equivFin b y)).symm

end OneHardCode.Hinting
