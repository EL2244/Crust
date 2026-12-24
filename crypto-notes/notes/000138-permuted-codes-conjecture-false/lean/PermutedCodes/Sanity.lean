import PermutedCodes.Binary.TupleTest
import PermutedCodes.Explicit
import PermutedCodes.FewEntries
import PermutedCodes.FunctionField.Rational
import Shared.Algebra.Codes.ReedSolomon
import Shared.Algebra.Fields.Defs

/-!
# Tests of the definitions

The fields that the theorems speak of exist. The conjectures are not false by their wording. The noise and the keys are all
there, and the model has no leak that a test could use at full noise, or on the code of all words. A puzzle has none as long
as a sample shows fewer symbols than the dual distance. Explicit codes have polynomial length. The definition of an AG code
includes the example that everybody knows, every AG code has its designed distance, and a binary image loses nothing.
-/

noncomputable section

namespace PermutedCodes

open Complexity Finset

/-- "For every coded field with `2 ^ b` elements" is not vacuous. -/
theorem exists_coded_field {b : ℕ} (hb : 1 ≤ b) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Coded K) (_ : Algebra (ZMod 2) K),
      Fintype.card K = 2 ^ b ∧ Nonempty (Module.Basis (Fin b) (ZMod 2) K) :=
  ⟨GaloisField 2 b, _, _, .comap (Fintype.equivFin _) (Equiv.injective _), _, GaloisField.fintype_card 2 b (by omega),
    ⟨Module.finBasisOfFinrankEq _ _ (GaloisField.finrank 2 (by omega))⟩⟩

variable {K : Type} [Field K] {N Q : ℕ}

section Model

variable [Fintype K]

/-- The noise is the channel of Christ et al.: each entry is kept with probability `1 - η`, and is otherwise uniform,
independently of the others. -/
theorem mass_disguise [DecidableEq K] {η : ℝ} (η0 : 0 ≤ η) (η1 : η ≤ 1) (σ : Equiv.Perm (Fin N)) (π : Fin N → Equiv.Perm K)
    (c Y : Fin Q → Fin N → K) : (disguise η σ π c).mass Y =
      ∏ t, ∏ i, ((if Y t i = π i (c t (σ i)) then 1 - η else 0) + η / Fintype.card K) := by
  simp only [disguise, Law.mass_pi]
  refine prod_congr rfl fun t _ => prod_congr rfl fun i _ => ?_
  rw [resample, Law.mass_def, Law.pr_bind, ex_coin η0 η1, ite_eq_left rfl, pr_unif_eq]
  by_cases h : Y t i = π i (c t (σ i)) <;> simp [Law.pr, h, eq_comm, div_eq_mul_inv, add_comm]

/-- The key hides the order of the positions and the names of the symbols at each position: reordering the rows and the
columns, and relabeling each column separately, leaves the distribution as it is. -/
theorem permutedCode_rekey (C : LinearCode K (Fin N)) (η : ℝ) (s : Equiv.Perm (Fin Q)) (τ : Equiv.Perm (Fin N))
    (ρ : Fin N → Equiv.Perm K) : ((permutedCode C η Q).map fun Y t i => ρ i (Y (s t) (τ i))) = permutedCode C η Q := by
  have symbol (ρ : Equiv.Perm K) (a : K) : (resample η a).map ρ = resample η (ρ a) := Law.ext' fun φ => by
    simp only [resample, Law.ex_map, Law.ex_bind]
    exact Law.ex_congr _ fun hit => by cases hit <;> simp [ex_unif_equiv ρ φ]
  have row (x : Fin N → K) : ((Law.pi fun i => resample η (x i)).map fun y i => ρ i (y (τ i))) =
      Law.pi fun i => resample η (ρ i (x (τ i))) := by
    simp only [← symbol, Law.pi_map, ← Law.pi_map_comp (fun i => resample η (x i)) τ.injective]
    rfl
  have moved (σ π) (c : Fin Q → Fin N → K) : ((disguise η σ π c).map fun Y t i => ρ i (Y (s t) (τ i))) =
      disguise η (σ * τ) (fun i => ρ i * π (τ i)) fun t => c (s t) := by
    simp only [disguise, Equiv.Perm.mul_apply, ← fun t => row fun i => π i (c t (σ i)), Law.pi_map,
      ← Law.pi_map_comp (fun t => Law.pi fun i => resample η (π i (c t (σ i)))) s.injective]
    rfl
  refine Law.ext' fun φ => ?_
  let ψ (σ π) (c : Fin Q → C) := (disguise η σ π fun t => (c t).1).ex φ
  refine .trans ((unif _).ex_congr fun σ => ?_)
    (ex_unif_comp (law_mul_right τ) fun σ => (unif _).ex fun π => (unif _).ex (ψ σ π))
  refine .trans ((unif _).ex_congr fun π => ?_) (ex_unif_equiv
    ((τ.symm.arrowCongr (.refl _)).trans (.piCongrRight fun i => .mulLeft (ρ i))) fun π => (unif _).ex (ψ (σ * τ) π))
  refine .trans ((unif _).ex_congr fun c => ?_) (ex_unif_equiv (s.symm.arrowCongr (.refl _)) (ψ _ _))
  exact congrArg (Law.ex · φ) (moved σ π fun t => c t)

/-- The code of all words, in disguise, is uniform. -/
theorem permutedCode_top (η : ℝ) : permutedCode (⊤ : LinearCode K (Fin N)) η Q = unif _ := by
  have all := entries_uniform (Q := Q) (C := (⊤ : LinearCode K (Fin N)))
    (lt_dualDistance_iff.2 fun _ _ y => ⟨y, trivial, fun _ _ => rfl⟩) η Function.injective_id le_rfl
  exact (congrArg (Law.map · Function.curry) all).trans (law_bijective (Equiv.curry ..).bijective)

/-- At noise rate 1, every code is uniform. -/
theorem permutedCode_one (C : LinearCode K (Fin N)) : permutedCode C 1 Q = unif _ := by
  simp [permutedCode, disguise, resample, ← unif_pi]

/-- So the conjecture holds at that rate. -/
theorem conjecture_at_full_noise [Coded K] : PermutedCodesConjecture K 1 := fun C _ _ d A _ => by
  simp only [Adv, permutedCode_one, sub_self]
  exact Asymptotics.superpolynomialDecay_zero _ _

/-- An explicit family has polynomial length, as the conjectures require. -/
theorem CodeFamily.Explicit.length_le [Coded K] {C : CodeFamily K} (h : C.Explicit) : ∃ c, ∀ n, C.N n ≤ (2 * n + 2) ^ c :=
  h.1.ptime.pbound.imp fun _ hc n => by simpa only [size_enc_nat] using hc n

/-- At fewer positions than the dual distance, repeated or not, a uniform codeword looks like a uniform word. -/
theorem ex_positions {C : LinearCode K (Fin N)} {d : ℕ} (hd : d < dualDistance C) {ι : Type} [Fintype ι]
    (few : Fintype.card ι ≤ d) (I : ι → Fin N) (φ : (ι → K) → ℝ) :
    ((unif C).ex fun c => φ fun s => c.1 (I s)) = (unif (⊤ : LinearCode K (Fin N))).ex fun c => φ fun s => c.1 (I s) := by
  classical
  let read (D : LinearCode K (Fin N)) : D →+ ι → K := ⟨⟨fun c s => c.1 (I s), rfl⟩, fun _ _ => rfl⟩
  refine congrArg (Law.ex · φ) (law_eq_of_range_eq (read C) (read ⊤) (le_antisymm ?_ ?_))
  · rintro _ ⟨c, rfl⟩
    exact ⟨⟨c.1, trivial⟩, rfl⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨c, hc, agree⟩ := lt_dualDistance_iff.1 hd (univ.image I) (card_image_le.trans few) y.1
    exact ⟨⟨c, hc⟩, funext fun s => agree _ (mem_image_of_mem _ (mem_univ s))⟩

variable [NeZero N] {C : LinearCode K (Fin N)} {w : ℕ}

/-- A sample of a puzzle shows pairs of the word at independent uniform positions. -/
theorem mass_reveal [DecidableEq K] (π : Equiv.Perm (Fin N × K)) (c : Fin N → K) (y : Fin w → Fin N × K) :
    (reveal π w c).mass y = ∏ s, if c (π.symm (y s)).1 = (π.symm (y s)).2 then (1 / N : ℝ) else 0 := by
  rw [reveal, unif_fun, ← Law.pi_map _ fun _ i => π (i, c i), Law.mass_pi]
  refine prod_congr rfl fun s _ => ?_
  obtain ⟨⟨i, a⟩, h⟩ := π.surjective (y s)
  rw [← h, π.symm_apply_apply, Law.mass_def, Law.pr_map]
  split_ifs with same
  · exact (Law.pr_congr _ fun j => by simp +contextual [show c i = a from same]).trans ((pr_unif_eq i).trans (by simp))
  · exact Law.pr_eq_zero_iff.2 fun j _ => by simp +contextual [same]

/-- The key of a puzzle hides the names of all pairs of a position and a symbol. -/
theorem puzzle_rekey (ρ : Equiv.Perm (Fin N × K)) : ((puzzle C w Q).map fun Y t s => ρ (Y t s)) = puzzle C w Q := by
  refine Law.ext' fun φ => .trans ((unif _).ex_congr fun π => ?_)
    (ex_unif_comp (law_mul_left ρ) fun π => (Law.pi fun _ => (unif C).bind fun c => reveal π w c).ex φ)
  exact congrArg (Law.ex · φ) (Law.pi_map (fun _ => (unif C).bind fun c => reveal π w c) fun _ y s => ρ (y s)).symm

/-- The same holds in the second form, for all but the hints. -/
theorem hintedPuzzle_rekey (ρ : Equiv.Perm (Fin N × K)) :
    ((hintedPuzzle C w Q).map fun Y t => ((Y t).1, fun s => ρ ((Y t).2 s))) = hintedPuzzle C w Q := by
  let sample (π : Equiv.Perm (Fin N × K)) := (unif C).bind fun c => (unif (Fin N)).bind fun i₀ => (unif K).bind fun a =>
    (reveal π w (Function.update c.1 i₀ a)).map fun pairs => ((i₀, c.1 i₀), pairs)
  refine Law.ext' fun φ => .trans ((unif _).ex_congr fun π => ?_)
    (ex_unif_comp (law_mul_left ρ) fun π => (Law.pi fun _ => sample π).ex φ)
  exact congrArg (Law.ex · φ) (Law.pi_map (fun _ => sample π) fun _ y => (y.1, fun s => ρ (y.2 s))).symm

/-- A puzzle whose samples show fewer symbols than the dual distance is the puzzle of the code of all words. -/
theorem puzzle_eq_top (hw : w < dualDistance C) : puzzle C w Q = puzzle ⊤ w Q := by
  refine congrArg (unif _).bind (funext fun π => congrArg Law.pi (funext fun _ => Law.ext' fun φ => ?_))
  refine (Law.ex_comm ..).trans (.trans (Law.ex_congr _ fun I => ?_) (Law.ex_comm ..).symm)
  exact ex_positions hw (by simp) I fun y => φ fun s => π (I s, y s)

/-- The same holds in the second form, where the hint counts as one more symbol. -/
theorem hintedPuzzle_eq_top (hw : (w + 1 : ℕ) < dualDistance C) : hintedPuzzle C w Q = hintedPuzzle ⊤ w Q := by
  refine congrArg (unif _).bind (funext fun π => congrArg Law.pi (funext fun _ => Law.ext' fun φ => ?_))
  refine (Law.ex_comm ..).trans (.trans (Law.ex_congr _ fun i₀ => ?_) (Law.ex_comm ..).symm)
  refine (Law.ex_comm ..).trans (.trans (Law.ex_congr _ fun a => ?_) (Law.ex_comm ..).symm)
  refine (Law.ex_comm ..).trans (.trans (Law.ex_congr _ fun I => ?_) (Law.ex_comm ..).symm)
  simp only [Function.update_apply]
  exact ex_positions hw (ι := Option (Fin w)) (by simp) (·.elim i₀ I)
    fun y => φ ((i₀, y none), fun s => π (I s, if I s = i₀ then a else y (some s)))

/-- Boyle et al. draw the hint first, and then a codeword that agrees with it. This is their structured distribution. -/
theorem hintedPuzzle_eq_structured (hC : (1 : ℕ) < dualDistance C) : hintedPuzzle C w Q =
    (unif (Equiv.Perm (Fin N × K))).bind fun π => Law.iid (ι := Fin Q) <| (unif (Fin N × K)).bind fun hint =>
      ((unif C).cond fun c => c.1 hint.1 = hint.2).bind fun c => (unif K).bind fun a =>
        (reveal π w (Function.update c.1 hint.1 a)).map fun pairs => (hint, pairs) := by
  refine congrArg (unif _).bind (funext fun π => congrArg Law.pi (funext fun _ => Law.ext' fun φ => ?_))
  refine (Law.ex_comm ..).trans (.trans (Law.ex_congr _ fun i₀ => ?_) (ex_unif_pair _).symm)
  let read : C →+ K := ⟨⟨fun c => c.1 i₀, rfl⟩, fun _ _ => rfl⟩
  have uniform : (unif C).map read = unif K := law_of_surjective read fun a => by
    obtain ⟨c, hc, agree⟩ := lt_dualDistance_iff.1 hC {i₀} (by simp) fun _ => a
    exact ⟨⟨c, hc⟩, agree _ (mem_singleton_self _)⟩
  let ψ (b : K) (c : C) := (unif K).ex fun a => (reveal π w (Function.update c.1 i₀ a)).ex fun pairs => φ ((i₀, b), pairs)
  exact ((unif C).ex_ex_cond read ψ).symm.trans (by rw [uniform]; rfl)

/-- For the code of all words, the hint is independent of the other pairs, which come from a uniform word. This is how Boyle
et al. describe their random distribution. -/
theorem hintedPuzzle_top : hintedPuzzle (⊤ : LinearCode K (Fin N)) w Q = (unif (Equiv.Perm (Fin N × K))).bind fun π =>
    ((unif (Fin N × K)).prod ((unif (Fin N → K)).bind (reveal π w))).iid (Fin Q) := by
  refine congrArg (unif _).bind (funext fun π => congrArg Law.pi (funext fun _ => Law.ext' fun φ => ?_))
  refine (Law.ex_comm ..).trans (.trans (Law.ex_congr _ fun i₀ => ?_) (ex_unif_pair _).symm)
  let swap : (⊤ : LinearCode K (Fin N)) × K →+ K × (Fin N → K) :=
    ⟨⟨fun x => (x.1.1 i₀, Function.update x.1.1 i₀ x.2), by simp⟩, fun x y => by simp [Function.update_add]⟩
  have onto : Function.Surjective swap := fun x => ⟨(⟨Function.update x.2 i₀ x.1, trivial⟩, x.2 i₀), by simp [swap]⟩
  let ψ (x : K × (Fin N → K)) := (reveal π w x.2).ex fun pairs => φ ((i₀, x.1), pairs)
  exact (ex_unif_pair fun x => ψ (swap x)).symm.trans
    ((ex_unif_comp (law_of_surjective swap onto) ψ).trans (ex_unif_pair ψ))

end Model

/-- The Reed–Solomon code of degree `D` is an AG code of degree `D`, on the line. -/
theorem reedSolomon_isAGCode {a : Fin N → K} (distinct : Function.Injective a) {D : ℕ} {κ : ℝ} (hD : D ≤ κ * N) :
    IsAGCode κ (LinearCode.reedSolomon a (D + 1)) := by
  obtain ⟨infinity, simple, pole, -, places, -⟩ := rational_function_field K
  generalize (RatFunc.X : RatFunc K) = x at pole places
  choose P value using places
  have one : deg (poles K x) = 1 := by simp [pole, simple]
  have regular (c) : poles K x (P c) = 0 := by simpa using (Place.mem_atLeast_of_nonpos _ le_rfl).1 (value c).regular
  -- If `P c` had a higher degree, then `x - c` would have more zeros than poles.
  have rational (c) : (P c).degree = 1 := by
    have mem : x - algebraMap K _ c ∈ riemannRoch (poles K x - Finsupp.single (P c) 1) := mem_riemannRoch.2 fun Q => by
      obtain rfl | ne := eq_or_ne (P c) Q
      · rw [Finsupp.sub_apply, regular, Finsupp.single_eq_same]
        exact value c
      · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne' ne, poles_apply]
        exact sub_mem (Q.mem_of_le_ord (by omega)) (Place.mem_of_le (Q.const_mem c) (by omega))
    by_contra high
    have := (P c).degree_pos
    obtain rfl := sub_eq_zero.1 (eq_zero_of_deg_neg mem (by rw [map_sub, deg_single]; omega))
    rw [poles_eq_zero (isAlgebraic_algebraMap c), map_zero] at one
    omega
  refine ⟨⟨RatFunc K, fun i => P (a i), fun i j (h : P _ = P _) => distinct ((value _).unique (h ▸ value _)),
    fun _ => rational _, (D : ℤ) • poles K x, fun _ => by rw [Finsupp.smul_apply, regular, smul_zero]⟩,
    by rwa [map_zsmul, smul_eq_mul, one, mul_one], fun c hc => ?_⟩
  obtain ⟨v, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hc
  refine ⟨∑ k, v k • x ^ k.1, sum_mem fun k _ => Submodule.smul_mem _ _ (pow_mem_riemannRoch_poles x k.is_le), fun i => ?_⟩
  rw [Finset.sum_apply]
  exact .sum fun k _ => ((value (a i)).pow k).smul (v k)

/-- A `(q, κ)`-AG code has relative distance at least `1 - κ`. -/
theorem IsAGCode.designed_distance [DecidableEq K] {C : LinearCode K (Fin N)} {κ : ℝ} (h : IsAGCode κ C) :
    C.DistanceAtLeast ((1 - κ) * N) := fun c hc c0 => by
  classical
  obtain ⟨X, degree, code⟩ := h
  obtain ⟨f, hf, value⟩ := code hc
  have mem : f ∈ riemannRoch (X.G - ∑ i with c i = 0, Finsupp.single (X.P i) 1) := mem_riemannRoch.2 fun P => by
    obtain ⟨i, rfl⟩ | other := exists_or_forall_not (X.P · = P)
    · by_cases zero : c i = 0
      · simpa [Finsupp.single_apply, X.distinct.eq_iff, X.disjoint, zero, Place.hasValue_zero_iff] using value i
      · simpa [Finsupp.single_apply, X.distinct.eq_iff, X.disjoint, zero] using (value i).regular
    · simpa [other] using mem_riemannRoch.1 hf P
  have zeros : (#{i | c i = 0} : ℤ) ≤ deg X.G := not_lt.1 fun many => c0 <| funext fun i => by
    obtain rfl := eq_zero_of_deg_neg mem (by simpa [X.rational] using many)
    exact (value i).unique (Place.hasValue_zero_iff.2 (zero_mem _))
  have all : (#{i | c i = 0} + hammingNorm c : ℝ) = N :=
    mod_cast (card_filter_add_card_filter_not (s := univ) (c · = 0)).trans (card_fin N)
  linarith [(mod_cast zeros : (#{i | c i = 0} : ℝ) ≤ deg X.G)]

/-- Writing symbols in bits loses nothing: a binary image has `b` times the dimension. -/
theorem dim_binaryImage [Algebra (ZMod 2) K] {b : ℕ} (B : Fin N → Module.Basis (Fin b) (ZMod 2) K) (C : LinearCode K (Fin N))
    (hN : 0 < N) : (binaryImage B C).dim = b * C.dim := by
  have injective : Function.Injective (toBits B) := fun c c' h => funext fun i => (B i).ext_elem fun u => by
    have := congrFun h (finProdFinEquiv (i, u))
    rwa [toBits_apply, toBits_apply] at this
  have := Module.Finite.of_basis (B ⟨0, hN⟩)
  rw [LinearCode.dim, binaryImage, ← (Submodule.equivMapOfInjective _ injective _).finrank_eq,
    ← Fintype.card_fin b, ← Module.finrank_eq_card_basis (B ⟨0, hN⟩)]
  exact (Module.finrank_mul_finrank (ZMod 2) K C).symm

end PermutedCodes
