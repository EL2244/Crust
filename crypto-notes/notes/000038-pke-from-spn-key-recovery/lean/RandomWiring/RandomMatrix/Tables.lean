import RandomWiring.Algorithms.Parities
import RandomWiring.RandomMatrix.Combinations
import RandomWiring.RandomMatrix.Moves

/-!
# Truth tables from ciphertexts

To test guesses for the key word at one position, the attacker puts the words of an array at that position, and lets the
other words of the column vary as random affine functions of `z`. It tabulates a random parity of the ciphertexts of all
rows, as a function of `z`, and applies the natural property. A constant array gives a shallow table and a random array
often a uniform one. A fault in the matrix acts on the array as a move for the true key word. This is Step 1 of
Lemma 17.3.
-/

noncomputable section
namespace RandomWiring.RandomMatrix
open Complexity Cryptography Matrix

variable {F R : Type} [Words F] {a h μ : ℕ} (y₀ : Fin h) {j : Fin a}

/-- The other positions in the column. -/
abbrev Others (j : Fin a) : Type := {i // i ≠ j}

/-- For each row and each other position, an affine function of `z`. -/
abbrev Trial (R : Type) (μ : ℕ) (j : Fin a) : Type := Coefficient R μ → Others j → F2

/-- The plaintext for `z` in row `l`. It has the word `ω` at position `j` of column `y₀`, and zeros in the other
columns. -/
def plaintext (χ : Trial R μ j) (z : Str μ) (l : R) (ω : F) : Block F a h :=
  fun y i => if y = y₀ then if here : i = j then ω else affine (fun t => χ t ⟨i, here⟩) z l • (1 : F) else 0

/-! ## A fault in the matrix is a move for the true key word -/

theorem affine_combine {I : Type} [Fintype I] (χ : Coefficient R μ → I → F2) (b : I → F) (z : Str μ) (l : R) :
    affine (combine χ b) z l = ∑ i, affine (fun t => χ t i) z l • b i := by
  simp only [affine, combine, Finset.smul_sum, Finset.sum_smul, smul_smul, smul_eq_mul]
  exact Finset.sum_comm

/-- The fault that adds `b i` to word `j` for each other word `i` whose bit number `m i` is 1. -/
def leak (m : Others j → Fin (width F)) (b : Others j → F) : Mixer F a :=
  shear (fun x => Pi.single j (∑ i : Others j, toBits (x i) (m i) • b i))
    (fun x x' => by simp [add_smul, Finset.sum_add_distrib, Pi.single_add]) fun x => by simp [fun i : Others j => i.2]

theorem leak_apply (m : Others j → Fin (width F)) (b : Others j → F) (x : Fin a → F) :
    leak m b x = x + Pi.single j (∑ i : Others j, toBits (x i) (m i) • b i) := rfl

/-- **Rereading the matrix.** The cipher with a fault `U b` treats an array as the intended cipher treats that array
after a move for the true key word. The coefficients of the move are combinations of the secret words `b`. -/
theorem exists_fault (S : Equiv.Perm F) (G : Block F a h → Equiv.Perm (Block F a h)) (k : Block F a h) :
    ∃ (U : (Others j → F) → Fin h → Mixer F a) (shift : Trial R μ j), ∀ b α (χ : Trial R μ j) z l ω,
      encrypt S G (α * U b) k (plaintext y₀ χ z l ω) =
        encrypt S G α k (plaintext y₀ χ z l (move S (k y₀ j) (affine (combine (χ + shift) b) z l) ω)) := by
  -- At each other position, some bit of the S-box output tells the plaintext word 1 from the word 0.
  have differs (i : Others j) : ∃ m, toBits (S (1 + k y₀ i)) m ≠ toBits (S (k y₀ i)) m :=
    Function.ne_iff.1 fun same => by simpa using S.injective (toBits.injective same)
  choose m differs using differs
  let shift : Trial R μ j := fun t i => if t.2 = none then toBits (S (k y₀ i)) (m i) else 0
  refine ⟨fun b => Pi.mulSingle y₀ (leak m b), shift, fun b α χ z l ω => ?_⟩
  have read (i : Others j) : toBits (S (plaintext y₀ χ z l ω y₀ i + k y₀ i)) (m i) =
      affine (fun t => (χ + shift) t i) z l := by
    have sum : affine (fun t => (χ + shift) t i) z l = affine (fun t => χ t i) z l + toBits (S (k y₀ i)) (m i) := by
      simp [affine, shift, Fintype.sum_option, add_right_comm]
    rw [sum, plaintext, ite_eq_left rfl, dite_eq_right i.2]
    rcases F2.eq_zero_or_one (affine (fun t => χ t i) z l) with value | value <;> rw [value]
    · simp
    · rw [one_smul, ← F2.add_one_eq_of_ne (differs i), add_comm]
  refine congrArg (G k) (funext fun y => congrArg (α y) (funext fun i => ?_))
  by_cases column : y = y₀
  · subst column
    simp only [Pi.mulSingle_eq_same, LinearEquiv.coe_coe, leak_apply, read, ← affine_combine]
    by_cases here : i = j <;> simp [plaintext, here]
  · simp [plaintext, column]

/-! ## The table -/

variable [Fintype R]

/-- The parity `u` of the ciphertexts of all rows, as a function of `z`. -/
def table (E : Block F a h → Block F a h) (χ : Trial R μ j) (u : R → Idx (Block F a h) → F2) (x : WordArray F R μ)
    (z : Str μ) : F2 :=
  ∑ l, u l ⬝ᵥ bits (E (plaintext y₀ χ z l (x z l)))

theorem size_table (χ : Trial R μ j) (u : R → Idx (Block F a h) → F2) (x : WordArray F R μ) :
    HasCirc (fun E => table y₀ E χ u x) (2 ^ μ * (Fintype.card R * (len (Block F a h) + 1))) :=
  (HasCirc.pi_const fun z => HasCirc.sum Finset.univ fun l _ =>
    hasCirc_const_dotProduct (u l) (IsProj.apply (plaintext y₀ χ z l (x z l))).bits).mono (by simp [card_idx])

omit [Fintype R] in
theorem depth_affine {t : ℕ} (μ_lt : μ < 2 ^ t) (c : Coefficient R μ → F2) (l : R) :
    HasDepth (1 + t) fun z => affine c z l :=
  HasDepth.sum Finset.univ (fun i _ => (HasDepth.of_isProj (.elim i (.const 1) .id)).mul (.const (c (l, i))))
    (by simpa [Nat.succ_le_iff] using μ_lt)

/-- A constant array has a shallow table, even after one move. -/
theorem depth_table {E : Block F a h → Block F a h} {d t : ℕ} (shallow : ∀ i, HasDepth d fun x => bit i (E x))
    (μ_lt : μ < 2 ^ t) (rows : Fintype.card R ≤ 2 ^ t) (short : len (Block F a h) ≤ 2 ^ t) (χ : Trial R μ j)
    (u : R → Idx (Block F a h) → F2) (S : Equiv.Perm F) (ζ : F) (B : Coefficient R μ → F) (ω : F) :
    HasDepth (d + 3 * t + 2 * width F + 3) (table y₀ E χ u (moveAll S ζ B fun _ _ => ω)) := by
  have input (l : R) (i : Idx (Block F a h)) :
      HasDepth (t + 2 * width F + 2) fun z => bit i (plaintext y₀ χ z l (move S ζ (affine B z l) ω)) := by
    obtain ⟨y, i, b⟩ := i
    show HasDepth _ fun z => toBits (plaintext y₀ χ z l (move S ζ (affine B z l) ω) y i) b
    by_cases here : i = j
    · simp only [plaintext, dite_eq_left here]
      refine (HasDepth.of_bits (e := 1 + t) (f := fun z => affine B z l)
        (fun e => toBits (if y = y₀ then move S ζ e ω else 0) b) fun m => ?_).mono (by rw [len_word]; omega)
      exact (depth_affine μ_lt (fun c => bit m (B c)) l).congr fun z => by
        simp only [affine, bit_sum, bit_smul, smul_eq_mul]
    · simp only [plaintext, dite_eq_right here]
      exact ((depth_affine μ_lt _ l).unary fun c => toBits (if y = y₀ then c • (1 : F) else 0) b).mono (by omega)
  have parity (l : R) := HasDepth.sum (k := t) Finset.univ
    (fun i _ => (HasDepth.const (u l i)).mul ((shallow i).comp (input l))) (by rwa [Finset.card_univ, card_idx])
  exact (HasDepth.sum Finset.univ (fun l _ => parity l) rows).mono (by omega)

/-- The probability, over the parity, that the test accepts the table of an array. -/
def accept (test : (Str μ → F2) → F2) (E : Block F a h → Block F a h) (χ : Trial R μ j) (x : WordArray F R μ) : ℝ :=
  (unif _).pr fun u => test (table y₀ E χ u x) = 1

/-- If each entry of the array is one of two words at random, then the table is uniform for half of the parities. -/
theorem accept_random {test : (Str μ → F2) → F2} (accepts : 1 / 2 ≤ (unif _).pr (test · = 1))
    {E : Block F a h → Block F a h} (injective : Function.Injective E) (rows : Fintype.card R = μ + 1) (χ : Trial R μ j)
    (word : Str μ → R → F2 → F) (distinct : ∀ z l, word z l 0 ≠ word z l 1) :
    1 / 4 ≤ (unif (Str μ → R → F2)).ex fun β => accept y₀ test E χ fun z l => word z l (β z l) := by
  have rarely := pr_parities_not_uniform (fun z l b => E (plaintext y₀ χ z l (word z l b))) fun z l same =>
    distinct z l (by simpa [plaintext] using congrFun (congrFun (injective same) y₀) j)
  have half : (Fintype.card (Str μ) : ℝ) * (1 / 2 ^ Fintype.card R) = 1 / 2 := by
    rw [rows, show Fintype.card (Str μ) = 2 ^ μ by simp, pow_succ]
    push_cast
    field_simp
  classical
  let Uniform (u : R → Idx (Block F a h) → F2) : Prop :=
    (law fun β : Str μ → R → F2 => table y₀ E χ u fun z l => word z l (β z l)) = unif _
  have often : 1 - (unif _).pr Uniform ≤ 1 / 2 := (Law.pr_not _ _).ge.trans (rarely.trans half.le)
  calc 1 / 4 ≤ (unif _).ex fun u => if Uniform u then 1 / 2 else 0 := by rw [Law.ex_ite]; linarith
    _ ≤ (unif _).ex fun u =>
        (law fun β : Str μ → R → F2 => table y₀ E χ u fun z l => word z l (β z l)).pr (test · = 1) :=
      Law.ex_mono _ fun u => by
        split_ifs with uniform
        · exact accepts.trans_eq (congrArg (Law.pr · _) uniform).symm
        · exact Law.pr_nonneg ..
    _ = _ := Law.ex_comm (unif _) (unif _) _

end RandomWiring.RandomMatrix
