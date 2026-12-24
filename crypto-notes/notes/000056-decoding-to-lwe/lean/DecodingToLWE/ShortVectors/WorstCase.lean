import DecodingToLWE.Attackers.Hybrids
import DecodingToLWE.ShortVectors.Basis
import DecodingToLWE.ShortVectors.Inverse
import DecodingToLWE.Translation.RegularVectors
import Shared.Cryptography.Spaces

/-! # From random lattices to the worst case

An attacker that approximates λ₁ for every basis would tell (H | H x) from a uniform (H | y): compute a basis of the lattice and
ask whether it has a short vector. The basis is right if the first `u` columns of H are invertible, which they are with
probability at least 1/4. Otherwise it does not depend on y, and so it does no harm. -/

noncomputable section
namespace DecodingToLWE
open Complexity Cryptography Matrix
variable {𝒜 : Attackers}

/-- One form of the definition serves for both kinds of attackers. -/
theorem Attackers.separates_iff {X : Type} [Bits X] {yes no : Set X} {S : ℕ} : 𝒜.Separates yes no S ↔
    ∃ D : X → Law F2, 𝒜.Computes D S ∧ (∀ x ∈ yes, 2 / 3 ≤ (D x).pr (· = 1)) ∧ ∀ x ∈ no, (D x).pr (· = 1) ≤ 1 / 3 := by
  cases 𝒜 with
  | quantum => exact Iff.rfl
  | «classical» =>
    have certain (b : F2) : (2 / 3 ≤ (Law.pure b).pr (· = 1) ↔ b = 1) ∧ ((Law.pure b).pr (· = 1) ≤ 1 / 3 ↔ b = 0) := by
      rw [Law.pr_pure, (by decide : ∀ b : F2, b = 0 ↔ ¬b = 1) b]
      by_cases one : b = 1 <;> norm_num [one]
    constructor
    · rintro ⟨D, circuit, accepts, rejects⟩
      exact ⟨_, ⟨D, circuit, rfl⟩, fun x h => (certain _).1.2 (accepts x h), fun x h => (certain _).2.2 (rejects x h)⟩
    · rintro ⟨_, ⟨D, circuit, rfl⟩, accepts, rejects⟩
      exact ⟨D, circuit, fun x h => (certain _).1.1 (accepts x h), fun x h => (certain _).2.1 (rejects x h)⟩

namespace ShortVectors

/-- A test of the statement: a large enough attacker does solve GapSVP, by a table. So only the size is at issue. -/
theorem large_attackers_succeed (𝒜 : Attackers) (N : ℕ) {r R : ℝ} (gap : r ≤ R) :
    ∃ S, 𝒜.Separates (basesWithMinimum N (· ≤ r)) (basesWithMinimum N (· > R)) S := by
  classical
  have table := HasCirc.table fun B => if B ∈ basesWithMinimum N (· ≤ r) then (1 : F2) else 0
  refine ⟨_, Attackers.separates_iff.2 ⟨_, .of_circ table, fun B yes => ?_, fun B no => ?_⟩⟩
  · norm_num [yes]
  · have : B ∉ basesWithMinimum N (· ≤ r) := fun yes => not_le.2 no.2 (le_trans yes.2 gap)
    norm_num [this]

/-! ## Writing the basis down -/

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {q N K : ℕ} [NeZero q] [NeZero (2 * N)]
  (number : Fin N ≃ ι ⊕ κ)

/-- The basis of the lattice of (1 | T), as the attacker reads it. -/
def written (T : Matrix ι κ (ZMod q)) : Matrix (Fin N) (Fin N) (Fin (2 * N)) :=
  fun i j => .ofNat _ (systematicBasis T (number i) (number j)).toNat

theorem written_mem (small : q < 2 * N) {T : Matrix ι κ (ZMod q)} {P : ℝ → Prop} (h : P (firstMinimum (systematicBasis T))) :
    written number T ∈ basesWithMinimum N P := by
  have same : ((written number T).map fun a => (a.val : ℤ)) = (systematicBasis T).submatrix number number := by
    ext i j
    have := systematicBasis_entries T (number i) (number j)
    show (((systematicBasis T (number i) (number j)).toNat % (2 * N) : ℕ) : ℤ) = systematicBasis T (number i) (number j)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [basesWithMinimum, Set.mem_ofPred_eq, same, det_submatrix_equiv_self, firstMinimum_submatrix]
  exact ⟨det_systematicBasis T, h⟩

/-- Each entry is a constant, or is looked up from one entry of `T`. -/
theorem hasCirc_written (two : 2 ≤ K) (hq : q ≤ K) (hN : 2 * N ≤ K) : HasCirc (written (q := q) number) (K ^ 10) := by
  have digits {n : ℕ} (le : n ≤ K) : Nat.clog 2 n ≤ K := (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans le
  have := digits hq
  have := digits hN
  have : N ≤ K := by omega
  have entry (i j : ι ⊕ κ) :
      HasCirc (fun T : Matrix ι κ (ZMod q) => Fin.ofNat (2 * N) (systematicBasis T i j).toNat) (K ^ 8) := by
    have constant := (IsProj.const (α := Matrix ι κ (ZMod q))
      (Fin.ofNat (2 * N) (systematicBasis (q := q) 0 i j).toNat)).hasCirc (s := K ^ 8)
    rcases i with i | i <;> rcases j with j | j
    case inl.inr =>
      have read : IsProj fun T : Matrix ι κ (ZMod q) => T i j :=
        (IsProj.apply j).comp (IsProj.apply (δ := fun _ : ι => κ → ZMod q) i)
      exact ((HasCirc.table fun t : ZMod q => Fin.ofNat (2 * N) (-t).val).comp_proj read).mono (by rw [len_zmod, len_fin]; poly)
    all_goals exact constant
  exact HasCirc.mono (β := Fin N → Fin N → Fin (2 * N)) (.pi_const fun i => .pi_const fun j => entry (number i) (number j))
    (by poly)

end

/-! ## The reduction -/

/-- The columns of (H | y) are the first `u` columns of H and the rest. -/
def splitColumns (u k : ℕ) : Fin u ⊕ Fin k ⊕ Unit ≃ Fin (u + k) ⊕ Unit :=
  (Equiv.sumAssoc ..).symm.trans (finSumFinEquiv.sumCongr (.refl _))

variable {J u k n w N S K : ℕ} {r : ℝ}

/-- The basis that the reduction computes from (H | y). -/
def basisOf {q : ℕ} [NeZero (2 * N)] (number : Fin N ≃ Fin u ⊕ Fin k ⊕ Unit)
    (p : Matrix (Fin u) (Fin (u + k)) (ZMod q) × (Fin u → ZMod q)) : Matrix (Fin N) (Fin N) (Fin (2 * N)) :=
  written number (solved (splitColumns u k) (withColumn p.1 p.2))

theorem hasCirc_basisOf {q : ℕ} [NeZero q] [NeZero (2 * N)] (number : Fin N ≃ Fin u ⊕ Fin k ⊕ Unit) (two : 2 ≤ K)
    (hq : q ≤ K) (hN : 2 * N ≤ K) (hu : u ≤ K) (hk : k < K) : HasCirc (basisOf (q := q) number) (K ^ 40) := by
  have digits := (UnarySize.zmod q).len_le.trans hq
  have ring := ringCirc_small q
  have joined : IsProj fun p : Matrix (Fin u) (Fin (u + k)) (ZMod q) × (Fin u → ZMod q) => withColumn p.1 p.2 := by
    rintro ⟨i, j | _, b⟩
    exacts [.inl ⟨.inl ⟨i, j, b⟩, rfl⟩, .inl ⟨.inr ⟨i, b⟩, rfl⟩]
  have product := ring.matrixMul (n := K) (by simpa) (by simpa) (by simpa using Nat.succ_le_of_lt hk)
    ((hasCirc_inverse ring two (by poly) digits hu).comp_proj (joined.submatrix id (splitColumns u k ∘ .inl)))
    ((joined.submatrix id (splitColumns u k ∘ .inr)).hasCirc (s := 0))
  exact ((hasCirc_written number two hq hN).comp product).mono (by poly)

/-- Let (H, H x) be pseudorandom, and let the lattice of a uniform (H | y) rarely have a vector as short as `r`. Then no attacker
tells the bases with λ₁ ≤ √(w + 1) from those with λ₁ > r. The number `K` bounds all sizes. -/
theorem hard_in_worst_case (hard : 𝒜.DecisionHard (regularSum (2 ^ J) u n w) (K ^ 100) (1 / 30))
    (rare : prShort (2 ^ J) u (Fin n) r ≤ 1 / 30) (rank : n + 1 = N) (rows : u ≤ n) (pos : 0 < w) (weight : w ≤ n)
    (even : J ≠ 0) (small : 2 ^ J < 2 * N) (hN : 2 * N ≤ K) (hS : S ≤ K) :
    ¬ 𝒜.Separates (basesWithMinimum N (· ≤ √(w + 1))) (basesWithMinimum N (· > r)) S := by
  classical
  rw [Attackers.separates_iff]
  rintro ⟨D, size, accepts, rejects⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le rows
  have : NeZero (2 * N) := ⟨by omega⟩
  have number : Fin N ≃ Fin u ⊕ Fin k ⊕ Unit := Fintype.equivOfCardEq (by simp; omega)
  let Invertible (H : Matrix (Fin u) (Fin (u + k)) (ZMod (2 ^ J))) := IsUnit (H.submatrix id (Fin.castAdd k)).det
  let accept (H) (y : Fin u → ZMod (2 ^ J)) : ℝ := (D (basisOf number (H, y))).pr (· = 1)
  let planted (H) := (regular (ZMod (2 ^ J)) (u + k) w).ex fun x => accept H (H *ᵥ x)
  let uniform (H) := (unif (Fin u → ZMod (2 ^ J))).ex (accept H)
  -- The attacker accepts about equally often in the two cases.
  have alike : (unif _).ex planted - (unif _).ex uniform ≤ 1 / 30 := by
    have two : 2 ≤ K := by omega
    have : N ≤ K := by omega
    have : Nat.clog 2 (2 * N) ≤ K := (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans hN
    have bases := Attackers.Indist.map (S' := S) hard (hasCirc_basisOf number two (by omega) hN (by omega) (by omega))
      (by rw [len_matrix, len_fin]; poly)
    refine le_trans (le_trans (le_of_eq (congrArg₂ (· - ·) ?_ rfl)) (le_abs_self _)) (Attackers.indist_iff.1 bases D size)
    exact Law.ex_congr _ fun H => Law.ex_congr _ fun x => congrArg (accept H) (add_zero _).symm
  -- Yet for each H with invertible columns, the promise gives it an advantage of nearly 1/3.
  have apart (H) : (if Invertible H then 1 / 3 else 0) ≤
      planted H - uniform H + (unif _).pr fun y => ∃ z ∈ shortVectors (withColumn H y) r, z ≠ 0 := by
    split_ifs with invertible
    · have minimum (y) {r : ℝ} := firstMinimum_solved (r := r) (e := splitColumns u k) (M := withColumn H y) invertible
      have yes : 2 / 3 ≤ planted H := Law.const_le_ex_support _ fun x regular => by
        obtain ⟨T, rfl, rfl⟩ := exists_set_of_regular pos weight regular
        exact accepts _ (written_mem number small ((minimum _).2 (short_of_solution H T le_rfl)))
      have no : uniform H ≤ 1 / 3 + (unif _).pr fun y => ∃ z ∈ shortVectors (withColumn H y) r, z ≠ 0 :=
        Law.ex_le_add_pr _ (by norm_num) (fun _ => Law.pr_le_one _ _) fun y empty =>
          rejects _ (written_mem number small (not_le.1 (mt (minimum y).1 empty)))
      linarith only [yes, no]
    · have blind : accept H = fun _ => (D (written number (0 : Matrix _ _ (ZMod (2 ^ J))))).pr (· = 1) := funext fun y =>
        congrArg (fun T => (D (written number T)).pr (· = 1))
          (solved_eq_zero (e := splitColumns u k) (M := withColumn H y) invertible)
      simpa only [planted, uniform, blind, Law.ex_const, sub_self, zero_add] using Law.pr_nonneg _ _
  have average := (unif _).ex_mono apart
  rw [Law.ex_ite, Law.ex_add, Law.ex_sub] at average
  rw [prShort, Law.pr_prod] at rare
  have often : 1 / 4 ≤ (unif _).pr Invertible := pr_invertible even (Fin.castAdd_injective u k)
  linarith only [alike, average, rare, often]

end ShortVectors
end DecodingToLWE
