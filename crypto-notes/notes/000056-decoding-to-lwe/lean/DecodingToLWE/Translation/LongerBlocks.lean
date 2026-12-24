import DecodingToLWE.Preliminaries.Reductions.Hardness
import DecodingToLWE.Translation.RegularVectors

/-! # Longer blocks are harder (Lemma 7.1 (a), for blocks of any lengths)

The proof works with lists of equal length, and the theorem allows unequal ones. To pass between them, fill up each block with
uniform columns and permute it. -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix
local prefix:max "#" => Fintype.card
variable {R I N N' m : Type}

/-- The working form, one entry from each of several equal lists, is a uniform regular vector. -/
theorem oneFromEach_isRegular (q : ℕ) (I V : Type) [Fintype I] [Fintype V] [Nonempty V] :
    IsRegularLaw Prod.fst (modulo q (oneFromEach I V)) where
  selects := .map <| .map fun b _ => ⟨fun i => (i, b i), fun _ => rfl, fun ⟨i, v⟩ => by
    simp +contextual [regularVector, eq_comm (a := b i)]⟩
  symmetric π F := by
    have injective (i : I) : Function.Injective fun v => (π.1 (i, v)).2 := fun v v' e =>
      (Prod.mk.inj (π.1.injective (a₁ := (i, v)) (a₂ := (i, v')) (Prod.ext ((π.2 _).trans (π.2 (i, v')).symm) e))).2
    simp only [modulo, oneFromEach, ex_map]
    rw [← ex_unif_bijective (g := fun (b : I → V) i => (π.1 (i, b i)).2)
      (Finite.injective_iff_bijective.1 fun b b' e => funext fun i => injective i (congrFun e i))]
    refine ex_congr fun b => congrArg F (funext fun ⟨i, v⟩ => ?_)
    simp only [Function.comp_apply, regularVector, π.2 (i, v), (injective i).eq_iff]

variable [Subroutines] [Fintype m] [Fintype N] [Fintype N'] {L L' : ℕ}

/-- **Longer blocks are harder**, whatever the errors. -/
theorem ProgramHard.longer_blocks [CommRing R] [Finite R] {block : N → I} {block' : N' → I} {σ : Law (N → R)}
    {σ' : Law (N' → R)} {χ : Law (m → R)} (h : ProgramHard (noisyEquations (unif _) σ χ).adv L)
    (hσ : IsRegularLaw block σ) (hσ' : IsRegularLaw block' σ') {f : N → N'} (injective : Function.Injective f)
    (keeps : ∀ j, block' (f j) = block j) (pos : 0 < L') (le : L' + #m * (#N' * 2 + 1) ≤ L) :
    ProgramHard (noisyEquations (unif _) σ' χ).adv L' := by
  let widen (π : BlockPerm block') (U : Matrix m N' R) (A : Matrix m N R) : Matrix m N' R :=
    fun i j => Function.extend f (A i) (U i) (π.1 j)
  -- The new matrix is uniform.
  have uniform (π) (F : Matrix m N' R → ℝ) :
      ((unif _).ex fun U => (unif _).ex fun A => F (widen π U A)) = (unif _).ex F := by
    rw [← ex_unif_pair fun p : Matrix m N' R × Matrix m N R => F (widen π p.1 p.2)]
    refine ex_unif_onto _ (fun p p' => funext₂ fun i j => ?_) (fun A' => ?_) F
    · exact congrFun (Function.extend_add f (p.2 i) (p'.2 i) (p.1 i) (p'.1 i)) (π.1 j)
    · refine ⟨(fun i j => A' i (π.1.symm j), fun i j => A' i (π.1.symm (f j))), funext₂ fun i j => ?_⟩
      simp only [widen, Function.extend_def]
      split
      next old => rw [Classical.choose_spec old, Equiv.symm_apply_apply]
      next => rw [Equiv.symm_apply_apply]
  -- The old secret, padded with zeros and permuted, selects the same columns.
  have product (π U A) (x : N → R) : widen π U A *ᵥ (Function.extend f x 0 ∘ π.1) = A *ᵥ x := funext fun i => by
    refine (Equiv.sum_comp π.1 fun j => Function.extend f (A i) (U i) j * Function.extend f x 0 j).trans ?_
    refine (Fintype.sum_of_injective f injective (fun j => A i j * x j) _ (fun j new => ?_) fun j => ?_).symm
    · rw [Function.extend_apply' x _ _ new]; exact mul_zero _
    · simp only [injective.extend_apply]
  have padded {x : N → R} : Selects block x → Selects block' (Function.extend f x 0) := fun ⟨pick, inBlock, hx⟩ =>
    ⟨fun i => f (pick i), fun i => (keeps _).trans (inBlock i), fun j' => by
      by_cases old : ∃ j, f j = j'
      · obtain ⟨j, rfl⟩ := old
        simpa only [keeps, injective.extend_apply, ne_eq, injective.eq_iff] using hx j
      · exact ⟨fun e => absurd ⟨_, e⟩ old, fun _ => Function.extend_apply' _ _ _ old⟩⟩
  refine h.of_advice (unif (BlockPerm block' × Matrix m N' R)) (fun ω p => (widen ω.1 ω.2 p.1, p.2))
    (fun ω => Fn.pair (d := 0) (Fn.matrix (c := 1) fun i j => ?efficient) Fn.id.snd) (fun F => ?real) (fun F => ?random) pos le
  case efficient =>
    simp only [widen, Function.extend_def]
    split
    exacts [(Fn.entry Fn.id.fst).le zero_le_one, Fn.const]
  all_goals
    simp only [noisyEquations, ex_bind, ex_pure, ex_unif_pair]
  case random => exact (ex_congr fun π => uniform π fun A => (unif _).ex fun y => F (A, y)).trans (ex_const _ _)
  case real =>
    simp only [ex_comm _ σ, ex_comm _ σ']
    refine (ex_congr_supp fun x hx => ?_).trans (ex_const _ _)
    rw [← hσ'.shuffle (padded (hσ.selects x hx))]
    refine ex_congr fun π => ?_
    rw [← uniform π fun A => χ.ex fun e => F (A, A *ᵥ (Function.extend f x 0 ∘ π.1) + e)]
    simp only [product]

/-! ## Rows and columns -/

variable {q : ℕ} [NeZero q] {D : Law (N → ℤ)} {χ : Law (m → ZMod q)}

/-- It does not matter whether a matrix is given by its rows or by its columns. -/
theorem columns_iff_rows (pos : 0 < L') (le : L' + (#m + 1) * (#N + 1) ≤ L) :
    (ProgramHard (noisyKnapsack (D.prod χ)).adv L → ProgramHard (noisyEquations (unif _) (modulo q D) χ).adv L') ∧
    (ProgramHard (noisyEquations (unif _) (modulo q D) χ).adv L → ProgramHard (noisyKnapsack (D.prod χ)).adv L') := by
  let flip : (N → m → ZMod q) ≃ Matrix m N (ZMod q) := (Equiv.piComm _).trans of
  have product (h : N → m → ZMod q) (x : N → ℤ) : flip h *ᵥ (fun j => (x j : ZMod q)) = ∑ j, x j • h j := funext fun i => by
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => (mul_comm (h j i) _).trans (zsmul_eq_mul (h j i) (x j)).symm
  have real : (fun p => (flip p.1, p.2)) <$> (noisyKnapsack (D.prod χ)).real = (noisyEquations (unif _) (modulo q D) χ).real :=
    ext_ex fun F => by
      simp only [noisyKnapsack, vsUniform, planted, noisyEquations, modulo, ex_bind, ex_map, ex_pure, Law.ex_prod,
        ← ex_unif_equiv flip, product]
  have random : (fun p => (flip p.1, p.2)) <$> (noisyKnapsack (D.prod χ)).random =
      (noisyEquations (unif _) (modulo q D) χ).random := ext_ex fun F => by
    simp only [noisyKnapsack, vsUniform, noisyEquations, ex_bind, ex_map, ex_pure, ex_unif_pair, ← ex_unif_equiv flip]
  constructor <;> intro h
  · exact h.tight (Reduces.of_maps (f := fun p => pure (flip p.1, p.2))
      (Fn.pair (Fn.matrix (c := 0) fun i j => Fn.get (i := i) (Fn.get (i := j) Fn.id.fst)) Fn.id.snd) real random) pos
      (by linarith)
  · exact h.tight (Reduces.of_maps (f := fun p => pure (flip.symm p.1, p.2))
      (Fn.pair (Fn.array fun j => Fn.array (c := 0) fun i => Fn.entry (i := i) (j := j) Fn.id.fst) Fn.id.snd)
      (by rw [← real]; rfl) (by rw [← random]; rfl)) pos (by linarith)

end DecodingToLWE
