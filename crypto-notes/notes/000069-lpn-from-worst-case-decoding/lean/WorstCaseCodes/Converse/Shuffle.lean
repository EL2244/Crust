import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Cryptography.Spaces
import Shared.LinearAlgebra.GrowthTactic
import WorstCaseCodes.Converse.FixedError
import WorstCaseCodes.Converse.SymmetricCodes

/-!
# From a decoder to sparse solutions of a random symmetric system (Lemma 4.2)

In the code of a symmetric matrix `S`, the error `e = (u + y, y, 0, 0)` has the syndrome `(S + L) u + y`, followed by the
parity of `u`. So a decoder for all self-dual codes of linear distance finds sparse vectors `u` and `y` from `(S + L) u + y`.
The paper arranges for the parity to be 0. Here it is guessed, which halves the probability of success from 1/3 to 1/6.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Filter Finset LinearCode Matrix

variable {ℓ : ℕ}

/-- Find the error in a word with the syndrome `(v, parity)`, and add its first two blocks. -/
def sparseSolution (g : WordDecoder (2 * ℓ + 2)) (π : Equiv.Perm (Fin (2 * ℓ + 2))) (s : Str (2 * ℓ + 2)) (parity : F2) :
    Matrix (Fin ℓ) (Fin ℓ) F2 × Str ℓ → Str ℓ := fun (S, v) i =>
  let e := findError g π s (symmetricCode S) (blockWord v v 0 parity ∘ blockOrder ℓ)
  e ((blockOrder ℓ).symm (.inl (.inl i))) + e ((blockOrder ℓ).symm (.inl (.inr i)))

/-- The same with all choices random. -/
def sparseSolver (𝒟 : Law (WordDecoder (2 * ℓ + 2))) : Law (Matrix (Fin ℓ) (Fin ℓ) F2 × Str ℓ → Str ℓ) :=
  (unif F2).bind fun parity => (unif _).bind fun π => (unif _).bind fun s => 𝒟.map fun g => sparseSolution g π s parity

/-! ## It succeeds with constant probability -/

section Success
variable {𝒟 : Law (WordDecoder (2 * ℓ + 2))} {w : ℝ} (large : 100 ≤ ℓ) (many : 120 ≤ w) (few : 10 * w < (2 * ℓ + 2 : ℕ))
  (decodes : ∀ C : BinaryCode (2 * ℓ + 2), SelfOrthogonal C → C.DistanceAtLeast (1 / 10 * (2 * ℓ + 2 : ℕ)) →
    failureProb C w (fun x => 𝒟.map fun g => g (echelon C, x)) ≤ 1 / 6)
include large many few decodes

/-- A fixed error is missed in at most a fifth of the self-dual codes, and so in at most half of the codes of symmetric
matrices, apart from those of small distance. -/
private theorem ex_missProb_le {e : Str (2 * ℓ + 2)} (light : hammingNorm e ≤ w / 2)
    {x : SymmetricMatrix ℓ → Str (2 * ℓ + 2)} (coset : ∀ S, x S + e ∈ symmetricCode S.val) :
    ((unif (SymmetricMatrix ℓ)).ex fun S => missProb 𝒟 (symmetricCode S.val) (x S) e) ≤ 2 / 3 := by
  classical
  let Far (C : BinaryCode (2 * ℓ + 2)) : Prop := C.DistanceAtLeast (1 / 10 * (2 * ℓ + 2 : ℕ))
  let 𝒜 := {C ∈ selfDualCodes (2 * ℓ + 2) | Far C}
  let I : Finset (SymmetricMatrix ℓ) := {S | Far (symmetricCode S.val)}
  have mem {C} : C ∈ 𝒜 ↔ C.dual = C ∧ Far C := by simp [𝒜]
  have onFar := sum_missProb_le (𝒜 := 𝒜)
    (fun C hC π => mem.2 ⟨by rw [dual_restrict_equiv, (mem.1 hC).1], distance_restrict_equiv π (mem.1 hC).2⟩)
    (fun C hC => (mem.1 hC).2) (fun C hC => decodes C (selfOrthogonal_of_selfDual (mem.1 hC).1) (mem.1 hC).2)
    (by linarith) few light I (code := fun S => symmetricCode S.val) symmetricCode_injective
    (fun S hS => mem.2 ⟨symmetricCode_selfDual S, by simpa [I] using hS⟩) (x := x) coset
  have share : #𝒜 * (1 / 6 + 4 / w) ≤ 5 / 2 * Nat.card (SymmetricMatrix ℓ) * (1 / 5 : ℝ) := by
    have small : 4 / w ≤ 1 / 30 := (div_le_iff₀ (by linarith)).2 (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.2 (card_filter_le _ _)).trans (card_selfDualCodes_le_symmetric (by omega))) (by norm_num))
  have half : ((unif (SymmetricMatrix ℓ)).ex fun S =>
      if Far (symmetricCode S.val) then missProb 𝒟 (symmetricCode S.val) (x S) e else 0) ≤ 1 / 2 := by
    rw [ex_unif, ← sum_filter, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos), ← Nat.card_eq_fintype_card]
    exact onFar.trans (share.trans_eq (by ring))
  refine le_trans ?_ ((add_le_add half (pr_symmetricCode_near_le large)).trans (by norm_num))
  rw [Law.pr_eq, ← Law.ex_add]
  refine Law.ex_mono _ fun S => ?_
  by_cases far : Far (symmetricCode S.val)
  · rw [ite_eq_left far, ite_eq_right (not_not.2 far), add_zero]
  · rw [ite_eq_right far, ite_eq_left far, zero_add]
    exact missProb_le_one

/-- Half of the time the parity is right, and then the error is found with probability at least 1/3. -/
theorem sparseSolver_succeeds (u y : Str ℓ) (sparse : (hammingNorm u + hammingNorm y : ℝ) ≤ w / 4) :
    1 / 6 ≤ (randomSymmetric ℓ).ex fun S => (sparseSolver 𝒟).pr fun f => f (S, (S + partialSums ℓ) *ᵥ u + y) = u := by
  let e := blockWord (u + y) y 0 0 ∘ blockOrder ℓ
  let v (S : SymmetricMatrix ℓ) := (S.val + partialSums ℓ) *ᵥ u + y
  let x (S : SymmetricMatrix ℓ) := blockWord (v S) (v S) 0 (∑ i, u i) ∘ blockOrder ℓ
  have weight : (hammingNorm e : ℝ) ≤ 2 * (hammingNorm u + hammingNorm y) := by
    have blocks : hammingNorm e = hammingNorm (u + y) + hammingNorm y := by
      rw [hammingNorm_comp_equiv, hammingNorm_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type, hammingNorm_eq_sum,
        hammingNorm_eq_sum]
      rfl
    have := hammingNorm_add_le u y
    norm_cast
    omega
  have coset (S) : x S + e ∈ symmetricCode S.val := by
    have sum : blockWord (v S) (v S) 0 (∑ i, u i) + blockWord (u + y) y 0 0 =
        blockWord (v S + (u + y)) (v S + y) 0 (∑ i, u i) := by ext ((_ | _) | (_ | _)) <;> simp [blockWord]
    refine (comp_mem_restrict (x := blockWord _ _ _ _ + blockWord _ _ _ _) _).2 ((dual_symmetricGenerator S.2).le ?_)
    rw [sum]
    refine (blockWord_mem_dual u ?_).2 ⟨by simp [CharTwo.add_self_eq_zero], fun i => ?_⟩
    · linear_combination LinearBits.add_self (v S + y)
    · simp [v, add_assoc, CharTwo.add_self_eq_zero]
  -- With the right parity, it is enough to find the error.
  have finds (S : SymmetricMatrix ℓ) :
      (1 - missProb 𝒟 (symmetricCode S.val) (x S) e) / 2 ≤ (sparseSolver 𝒟).pr fun f => f (S.val, v S) = u := by
    rw [sparseSolver, Law.pr_bind]
    refine le_trans ?_ (Law.mass_mul_le_ex _ (fun _ => Law.pr_nonneg _ _) (∑ i, u i))
    rw [mass_unif, ZMod.card, Nat.cast_ofNat, one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ two_pos.le
    simp only [missProb, Ne, Law.pr_not, Law.ex_sub, Law.ex_const, sub_sub_cancel, Law.pr_bind, Law.pr_map]
    refine Law.ex_mono _ fun π => Law.ex_mono _ fun s => Law.pr_mono _ fun g found => funext fun i => ?_
    change findError g π s (symmetricCode S.val) (x S) _ + findError g π s (symmetricCode S.val) (x S) _ = _
    rw [found]
    simp [e, blockWord, add_assoc, CharTwo.add_self_eq_zero]
  refine le_trans ?_ ((unif (SymmetricMatrix ℓ)).ex_mono finds)
  rw [Law.ex_div_const, Law.ex_sub, Law.ex_const]
  linarith [ex_missProb_le large many few decodes (e := e) (by linarith) coset]

end Success

/-! ## It is a small circuit -/

private theorem restrict_span {ρ ι κ : Type} (G : ρ → ι → F2) (σ : κ → ι) :
    restrict (Submodule.span F2 (Set.range G)) σ = Submodule.span F2 (Set.range fun row i => G row (σ i)) := by
  rw [LinearCode.restrict, Submodule.map_span, ← Set.range_comp]
  rfl

section Time
variable {α : Type} {e : α → Tree}

/-- Apart from the calls of the decoder, `findError` is Gaussian elimination. -/
private theorem ptime_findError {n : α → ℕ} {ρ : α → Type} [∀ a, Coded (ρ a)] [∀ a, Fintype (ρ a)]
    {g : ∀ a, WordDecoder (n a)} {π : ∀ a, Equiv.Perm (Fin (n a))} {s x : ∀ a, Str (n a)} {G : ∀ a, ρ a → Str (n a)}
    (hg : PTime (ext e fun a => Matrix (Fin (n a)) (Fin (n a)) F2 × Str (n a)) fun p => g p.1 p.2) (hn : PTime e n)
    (hπ : PTime e π) (hs : PTime e s) (hG : PTime e G) (hx : PTime e x) :
    PTime e fun a => findError (g a) (π a) (s a) (Submodule.span F2 (Set.range (G a))) (x a) := by
  have rows := hG.listed
  simp only [findError, disguisedRun, restrict_span, Function.comp_def]
  polytime

private theorem ptime_sparseSolution {ℓ : α → ℕ} {g : ∀ a, WordDecoder (2 * ℓ a + 2)}
    {π : ∀ a, Equiv.Perm (Fin (2 * ℓ a + 2))} {s : ∀ a, Str (2 * ℓ a + 2)} {parity : α → F2}
    {S : ∀ a, Matrix (Fin (ℓ a)) (Fin (ℓ a)) F2} {v : ∀ a, Str (ℓ a)}
    (hg : PTime (ext e fun a => Matrix (Fin (2 * ℓ a + 2)) (Fin (2 * ℓ a + 2)) F2 × Str (2 * ℓ a + 2)) fun p => g p.1 p.2)
    (hℓ : PTime e ℓ) (order : PTime e fun a => blockOrder (ℓ a)) (hπ : PTime e π) (hs : PTime e s) (hp : PTime e parity)
    (hS : PTime e S) (hv : PTime e v) : PTime e fun a => sparseSolution (g a) (π a) (s a) (parity a) (S a, v a) := by
  obtain ⟨T, hT, sum⟩ : ∃ T : ∀ a, Fin (ℓ a) → Str (ℓ a), PTime e T ∧ ∀ a i, (S a + partialSums (ℓ a)) i = T a i :=
    ⟨_, PTime.rows (M := fun a => S a + partialSums (ℓ a)) (by polytime), fun _ _ => rfl⟩
  have rows : PTime e fun a row i => symmetricGenerator (S a) row i :=
    PTime.rows (by simp only [symmetricGenerator, sum]; polytime)
  have word : PTime e fun a => blockWord (v a) (v a) 0 (parity a) := by polytime
  have error := ptime_findError (G := fun a row i => symmetricGenerator (S a) row (blockOrder (ℓ a) i))
    (x := fun a i => blockWord (v a) (v a) 0 (parity a) (blockOrder (ℓ a) i))
    hg (by polytime) hπ hs (by polytime) (by polytime)
  unfold sparseSolution
  simp only [symmetricCode, ofGenerator, restrict_span, Function.comp_def]
  have read (error : ∀ a, Str (2 * ℓ a + 2)) (_ : PTime e error) : PTime e fun a i =>
      error a ((blockOrder (ℓ a)).symm (.inl (.inl i))) + error a ((blockOrder (ℓ a)).symm (.inl (.inr i))) := by polytime
  exact read _ error

end Time

/-- All that is built into the circuit for `sparseSolution`. -/
private structure Wiring (c : ℕ) where
  ℓ : ℕ
  g : WordDecoder (2 * ℓ + 2)
  small : HasCirc g ((2 * ℓ + 2) ^ c)
  π : Equiv.Perm (Fin (2 * ℓ + 2))
  s : Str (2 * ℓ + 2)
  parity : F2

/-- If the decoder is a circuit of polynomial size, so is `sparseSolution`, whatever its random choices are. -/
theorem hasCirc_sparseSolution (c : ℕ) : ∃ c' : ℕ, ∀ ℓ ≥ 3, ∀ g : WordDecoder (2 * ℓ + 2),
    HasCirc g ((2 * ℓ + 2) ^ c) → ∀ π s parity, HasCirc (sparseSolution g π s parity) (ℓ ^ c') := by
  let choices (W : Wiring c) := (W.ℓ, blockOrder W.ℓ, W.π, W.s, W.parity)
  obtain ⟨code, read, short⟩ : ∃ code : Wiring c → Tree,
      PTime code choices ∧ PBound (fun W : Wiring c => enc W.ℓ) fun W => (code W).size := by
    have length : PTime (fun W : Wiring c => enc W.ℓ) fun W => W.ℓ := PTree.self
    exact ⟨fun W => enc (choices W), PTree.self, length.size.pair (Bounded.psize (by ptime) fun W => (choices W).2)⟩
  have length : PTime code fun W => W.ℓ := read.fst
  obtain ⟨advice, extract, short', calls⟩ := exists_advice (e := code) (f := fun W => W.g) Wiring.small
    (PTime.pbound (n := fun W : Wiring c => 2 * W.ℓ + 2) (by ptime) |>.pow c) (by ptime) (by ptime)
  have length' : PTime advice fun W => W.ℓ := length.pull id extract
  have data : PTime (ext advice fun W => Matrix (Fin W.ℓ) (Fin W.ℓ) F2 × Str W.ℓ) fun p => choices p.1 :=
    (read.pull id extract).weaken
  have time := ptime_sparseSolution (ℓ := fun p : Σ W : Wiring c, _ => p.1.ℓ) (g := fun p => p.1.g)
    (calls.pull _ (ptree_ext.ext_map fun W : Wiring c => Matrix _ _ F2 × Str (2 * W.ℓ + 2))) data.fst data.snd.fst
    data.snd.snd.fst data.snd.snd.snd.fst data.snd.snd.snd.snd PTime.var.fst PTime.var.snd
  obtain ⟨size, bound, circuit⟩ :=
    PTime.hasCirc (e := advice) (f := fun W => sparseSolution W.g W.π W.s W.parity) time (by ptime) (by ptime)
  obtain ⟨d, le⟩ := bound.pull_of_size id (short'.pull_of_size id short)
  refine ⟨2 * d, fun ℓ large g small π s parity => (circuit ⟨ℓ, g, small, π, s, parity⟩).mono ((le _).trans ?_)⟩
  rw [size_enc_nat, pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) d

/-! ## The lemma -/

/-- **Lemma 4.2.** If the assumption fails, then for infinitely many `ℓ` a random circuit of polynomial size finds every
sparse `u` from `(S + L) u + y`, where `y` is sparse too, with constant probability over the symmetric matrix `S`. -/
theorem exists_sparse_solver {a : ℝ} (pos : 0 < a) (lt : a < 1 / 2) (easy : ¬DecodingHard a) :
    ∃ c : ℕ, ∃ᶠ ℓ : ℕ in atTop, ∃ D : Law (Matrix (Fin ℓ) (Fin ℓ) F2 × Str ℓ → Str ℓ), (∀ f ∈ D.support, HasCirc f (ℓ ^ c)) ∧
      ∀ u y : Str ℓ, (hammingNorm u + hammingNorm y : ℝ) ≤ (ℓ : ℝ) ^ a / 4 →
        1 / 6 ≤ (randomSymmetric ℓ).ex fun S => D.pr fun f => f (S, (S + partialSums ℓ) *ᵥ u + y) = u := by
  simp only [DecodingHard, not_exists, not_and, not_forall, not_eventually, not_lt] at easy
  obtain ⟨c, often⟩ := easy (1 / 10) (by norm_num) (1 / 6) (by norm_num)
  obtain ⟨c', small⟩ := hasCirc_sparseSolution c
  have errors : ∀ᶠ n : ℕ in atTop, 120 ≤ (n : ℝ) ^ a ∧ 10 * (n : ℝ) ^ a < n := by growth
  refine ⟨c', frequently_atTop.2 fun ℓ₀ => ?_⟩
  obtain ⟨n, large, ⟨⟨half, even⟩, circuit, ⟨coins, -, g, size, eq⟩, decodes⟩, many, few⟩ :=
    frequently_atTop.1 (often.and_eventually errors) (2 * (ℓ₀ + 100) + 2)
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, n = 2 * ℓ + 2 := ⟨half - 1, by omega⟩
  obtain rfl : circuit = fun x => law fun ρ => g (x, ρ) := funext eq
  refine ⟨ℓ, by omega, sparseSolver (law fun ρ x => g (x, ρ)), fun f hf => ?_, fun u y sparse =>
    sparseSolver_succeeds (𝒟 := law fun ρ x => g (x, ρ)) (by omega) many few decodes u y (sparse.trans ?_)⟩
  · simp only [sparseSolver, Law.mem_support_bind, Law.mem_support_map, mem_support_law] at hf
    obtain ⟨parity, -, π, -, s, -, _, ⟨ρ, rfl⟩, rfl⟩ := hf
    exact small ℓ (by omega) _ (size.comp_proj (by fun_prop)) π s parity
  · exact div_le_div_of_nonneg_right (Real.rpow_le_rpow ℓ.cast_nonneg (Nat.cast_le.2 (by omega)) pos.le) (by norm_num)

end WorstCaseCodes
