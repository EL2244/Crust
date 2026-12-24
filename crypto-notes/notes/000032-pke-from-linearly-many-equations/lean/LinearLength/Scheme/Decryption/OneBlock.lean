import LinearLength.Background.Equations
import LinearLength.Definitions.Scheme
import Shared.LinearAlgebra.Estimates

/-!
# What the receiver sees in one block

Here `A` and `x` are the values of the two secrets at the fifteen places of the block. If the message is `0` and the
block is clean, then the weighted sum of its nine values is an equation in which the coefficient of each unknown depends
only on that unknown. A block is clean with probability almost `ψ`. If the message is `1`, the weighted sum is uniform.
-/

noncomputable section

namespace LinearLength
open Finset

variable {K : Type} [Field K] {η : ℝ} {A : Fin 15 → K} {key : Fin 6 → KeyEntry K}

/-! ## Ones in disguise -/

/-- The value that the entry `b` of corner `i` has, unless it is corrupted. -/
def cornerValue (A : Fin 15 → K) (i : Fin 6) (r r' : K) : K := A (corner i) + r * A (side i) + r' * A (side (i - 1))

/-- The coefficient of an unknown in the place `p` whose value in the secret key is `a`. -/
def disguise (p : Fin 15) (a : K) : K := if ∃ k, diagonal k = p then 1 else a

theorem sum_places (f : Fin 15 → K) : ∑ p, f p = ∑ i, f (corner i) + ∑ i, f (side i) + ∑ k, f (diagonal k) :=
  (Fin.sum_univ_add (a := 6 + 6) (b := 3) f).trans (congrArg (· + _) (Fin.sum_univ_add _))

/-- **The hexagon identity.** The corner `i` lies on three lines, with the coefficients `r`, `r'` and `b`. The
receiver's weights add these up to `A (corner i)`, precisely because the key's equation for that corner holds. -/
theorem weightedSum_lineValue [CharP K 2] (fits : ∀ i, (key i).b = cornerValue A i (key i).r (key i).r')
    (x : Fin 15 → K) : weightedSum A (lineValue key x) = ∑ p, disguise p (A p) * x p := by
  have collected : weightedSum A (lineValue key x) =
      ∑ i, ((key i).r * A (side i) + (key i).r' * A (side (i - 1)) + (key i).b) * x (corner i) +
        ∑ i, A (side i) * x (side i) + ∑ k, x (diagonal k) := by
    simp [weightedSum, lineValue, nearEnd, farEnd, Fin.sum_univ_six, Fin.sum_univ_three, show (-1 : Fin 6) = 5 from rfl]
    ring
  have adds_up (i : Fin 6) : (key i).r * A (side i) + (key i).r' * A (side (i - 1)) + (key i).b = A (corner i) := by
    rw [add_comm, ← CharTwo.sub_eq_add, fits, cornerValue]
    ring
  have distinct : ∀ k i, diagonal k ≠ corner i ∧ diagonal k ≠ side i := by decide
  simp [collected, adds_up, sum_places, disguise, distinct]

/-- **The key turns the coefficients into ones.** An unknown has the same place in all its blocks, and hence the same
coefficient, so its product with that coefficient can be taken as the unknown. -/
theorem Hypergraph.IsPartite.exists_all_ones [CharP K 2] {H : Hypergraph 15} (partite : H.IsPartite)
    (A x : H.Unknown → K) : ∃ x' : H.Unknown → K, ∀ e (key : Fin 6 → KeyEntry K),
      (∀ i, (key i).b = cornerValue (A ∘ H.unknown e) i (key i).r (key i).r') →
        weightedSum (A ∘ H.unknown e) (lineValue key (x ∘ H.unknown e)) = ∑ p, x' (H.unknown e p) := by
  have one_place (v : H.Unknown) : ∃ place, ∀ e p, H.unknown e p = v → place = p := by
    by_cases used : ∃ e p, H.unknown e p = v
    · obtain ⟨e, p, rfl⟩ := used
      exact ⟨p, fun _ _ same => partite _ _ _ _ same.symm⟩
    · exact ⟨0, fun e p same => (used ⟨e, p, same⟩).elim⟩
  choose place place_eq using one_place
  refine ⟨fun v => disguise (place v) (A v) * x v, fun e key fits => ?_⟩
  simp only [weightedSum_lineValue fits, place_eq _ e _ rfl, Function.comp]

/-! ## Clean blocks -/

/-- The six entries that key generation draws for a block, each with a mark if it is corrupted. -/
abbrev Drawn (K : Type) := Fin 6 → KeyEntry K × Bool

/-- The receiver keeps the block: it is usable, and none of its entries is corrupted. -/
def Kept (drawn : Drawn K) : Prop := Usable (fun i => (drawn i).1) ∧ ∀ i, (drawn i).2 = false

/-- The block is **clean**: it is kept, and its nine values in the ciphertext are correct. -/
def Clean (x : Fin 15 → K) (run : Drawn K × (Line → K)) : Prop :=
  Kept run.1 ∧ run.2 = lineValue (fun i => (run.1 i).1) x

variable [Fintype K]

/-- One block's part of key generation, and then of an encryption of `0`. -/
def runBlock (η : ℝ) (x A : Fin 15 → K) : Law (Drawn K × (Line → K)) :=
  (Law.pi (drawEntry η A)).bind fun drawn => (encryptBlock η 0 x fun i => (drawn i).1).map (drawn, ·)

theorem drawEntry_eq_bind (η : ℝ) (A : Fin 15 → K) (i : Fin 6) : drawEntry η A i =
    ((nonzero K).prod (nonzero K)).bind fun r => (coin η).bind fun corrupted => (unif K).map fun u =>
      ((r.1, r.2, if corrupted then u else cornerValue A i r.1 r.2), corrupted) := rfl

/-- In a block that is kept, the six equations of the key hold. -/
theorem Kept.fits {drawn : Drawn K} (kept : Kept drawn) (possible : drawn ∈ (Law.pi (drawEntry η A)).support)
    (i : Fin 6) : (drawn i).1.b = cornerValue A i (drawn i).1.r (drawn i).1.r' := by
  have entry := Law.mem_support_pi.1 possible i
  have uncorrupted := kept.2 i
  simp only [drawEntry_eq_bind, Law.mem_support_bind, Law.mem_support_map] at entry
  obtain ⟨r, -, corrupted, -, u, -, same⟩ := entry
  rw [← same] at uncorrupted ⊢
  exact ite_eq_right (Bool.ne_true_of_eq_false uncorrupted)

/-- The probability, over `r` and `r'`, that the correct value of `b` is zero. -/
def zeroChance (A : Fin 15 → K) (i : Fin 6) : ℝ :=
  ((nonzero K).prod (nonzero K)).pr fun r => cornerValue A i r.1 r.2 = 0

/-- Each `b` is uniform, because `A (corner i)` is. -/
theorem ex_zeroChance (i : Fin 6) : (unif (Fin 15 → K)).ex (zeroChance · i) = 1 / Fintype.card K := by
  have uniform (r : K × K) : (unif (Fin 15 → K)).pr (cornerValue · i r.1 r.2 = 0) = 1 / Fintype.card K := by
    have distinct : ∀ i j, side j ≠ corner i := by decide
    let value : (Fin 15 → K) →+ K := .mk' (cornerValue · i r.1 r.2) fun A A' => by simp [cornerValue]; ring
    have onto : Function.Surjective value := fun b => ⟨Pi.single (corner i) b, by simp [value, cornerValue, distinct]⟩
    exact pr_eq_of_unif (law_of_surjective value onto) 0
  calc _ = ((nonzero K).prod (nonzero K)).ex fun r => (unif (Fin 15 → K)).pr (cornerValue · i r.1 r.2 = 0) :=
        Law.ex_comm ..
    _ = _ := by simp only [uniform, Law.ex_const]

section
variable (nonneg : 0 ≤ η) (le_one : η ≤ 1)
include nonneg le_one

/-- Given `A`, the six entries are independent. -/
theorem pr_kept (A : Fin 15 → K) : (Law.pi (drawEntry η A)).pr Kept = (1 - η) ^ 6 * ∏ i, (1 - zeroChance A i) := by
  classical
  have one_entry (i : Fin 6) :
      (drawEntry η A i).pr (fun entry => entry.1.b ≠ 0 ∧ entry.2 = false) = (1 - η) * (1 - zeroChance A i) := by
    rw [zeroChance, ← Law.pr_not, drawEntry_eq_bind, Law.pr_bind, Law.pr_eq, ← Law.ex_const_mul]
    exact Law.ex_congr _ fun r => by simp [ex_coin nonneg le_one, Law.pr_eq]
  calc _ = ∏ i, (drawEntry η A i).pr fun entry => entry.1.b ≠ 0 ∧ entry.2 = false := by
        rw [← Law.pr_pi_forall]
        exact Law.pr_congr _ fun _ => forall_and.symm
    _ = _ := by simp only [one_entry, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

/-- A block is kept unless one of its six entries is corrupted or has `b = 0`. -/
theorem le_pr_kept :
    (1 - η) ^ 6 * (1 - 6 / Fintype.card K) ≤ (unif (Fin 15 → K)).ex fun A => (Law.pi (drawEntry η A)).pr Kept := by
  simp only [pr_kept nonneg le_one, Law.ex_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ = (unif (Fin 15 → K)).ex fun A => 1 - ∑ i, zeroChance A i := by
        simp [Law.ex_sub, Law.ex_sum, ex_zeroChance, div_eq_mul_inv]
    _ ≤ _ := Law.ex_mono _ fun A =>
        Real.one_sub_sum_le_prod_one_sub _ (fun _ _ => Law.pr_nonneg ..) fun _ _ => Law.pr_le_one ..

theorem le_mass_corrupt (y : K) : 1 - η ≤ (corrupt η y).mass y := by
  have wrong := pr_corrupt_ne nonneg y
  rw [Law.pr_not] at wrong
  exact sub_le_comm.1 wrong

/-- A block that is kept is clean unless one of its nine values is corrupted. -/
theorem pr_kept_mul_le_pr_clean (x A : Fin 15 → K) :
    (Law.pi (drawEntry η A)).pr Kept * (1 - η) ^ 9 ≤ (runBlock η x A).pr (Clean x) := by
  classical
  rw [runBlock, Law.pr_bind, Law.pr_eq, ← Law.ex_mul_const]
  refine Law.ex_mono _ fun drawn => ?_
  split_ifs with kept
  · calc _ = ∏ _l : Line, (1 - η) := by simp
      _ ≤ ∏ l, (corrupt η (lineValue (fun i => (drawn i).1) x l)).mass (lineValue (fun i => (drawn i).1) x l) :=
          prod_le_prod₀ (fun _ _ => sub_nonneg.2 le_one) fun _ _ => le_mass_corrupt nonneg le_one _
      _ = _ := by
          rw [← Law.mass_pi, Law.pr_map, encryptBlock, ite_eq_left kept.1, ite_eq_left rfl]
          exact Law.pr_congr _ fun _ => (and_iff_right kept).symm
  · exact (zero_mul _).trans_le (Law.pr_nonneg ..)

/-- A block is clean with probability at least `(1 - 6 / 2 ^ n) ψ`. -/
theorem le_pr_clean (x : Fin 15 → K) :
    (1 - 6 / Fintype.card K) * ψ η ≤ ((unif (Fin 15 → K)).bind (runBlock η x)).pr (Clean x) :=
  calc _ = (1 - η) ^ 6 * (1 - 6 / Fintype.card K) * (1 - η) ^ 9 := by rw [ψ]; generalize 1 - η = p; ring
    _ ≤ (unif (Fin 15 → K)).ex fun A => (Law.pi (drawEntry η A)).pr Kept * (1 - η) ^ 9 := by
        rw [Law.ex_mul_const]
        exact mul_le_mul_of_nonneg_right (le_pr_kept nonneg le_one) (pow_nonneg (sub_nonneg.2 le_one) 9)
    _ ≤ _ := Law.ex_mono _ (pr_kept_mul_le_pr_clean nonneg le_one x)

end

/-! ## An encryption of `1` -/

/-- The weighted sum of nine uniform values is uniform, because the diagonals have weight `1`. -/
theorem map_weightedSum_encryptBlock_one (usable : Usable key) (A x : Fin 15 → K) :
    (encryptBlock η 1 x key).map (weightedSum A) = unif K := by
  rw [encryptBlock, ite_eq_left usable, ite_eq_right one_ne_zero]
  let sum : (Line → K) →+ K := .mk' (weightedSum A) fun y y' => by simp [weightedSum, mul_add, sum_add_distrib]; ring
  exact law_of_surjective sum fun z => ⟨Pi.single (.inr 0) z, by simp [sum, weightedSum, Pi.single_apply]⟩

end LinearLength
