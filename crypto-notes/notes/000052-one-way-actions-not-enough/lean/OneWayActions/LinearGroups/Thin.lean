import OneWayActions.LinearGroups.Kernels
import OneWayActions.LinearGroups.GramPatterns
import OneWayActions.LinearGroups.Elementary

/-!
# The small random subgroup misses the cosets of a thin subgroup

Let `K` consist of the matrices `γ` for which the rows of `γ - 1` lie in one small random subspace, and its columns in
another. Suppose that `K` often meets a coset of `H` outside the identity. Then the pairs of subspaces for which this
happens are dense, so they contain any pattern, and `H` has all six elementary matrices of a copy of `SL₃`. We can even
keep their vectors away from any given small set.

This one argument serves for all three kinds of subgroup in Section 8. The patterns come from Lemma 8.3 (`GramPatterns`).
The tower needs only that `K` meets the coset with probability at most 1/4, because our transporter algorithm is a vote.
Lemma 8.4, with uniform subspaces and the bound `9 * Q ^ (-k)`, is in `Misses`.
-/

noncomputable section
namespace OneWayActions.LinearGroups
open Matrix
open Fintype (card)

variable {E : Type} [Field E] {m k ρ N : ℕ} {H H' : Subgroup (GL (Fin m) E)}

/-- Whenever `H` has all six elementary matrices of a copy of `SL₃`, one of their vectors or functionals has a nonzero multiple
in `S`. -/
def Blocks (S : Set (Fin m → E)) (H : Subgroup (GL (Fin m) E)) : Prop :=
  ∀ c d, HasElementary H c d → ∃ a, ∃ t : E, t ≠ 0 ∧ (t • c a ∈ S ∨ t • d a ∈ S)

/-- `H` is *thin* if `N` vectors are enough to block it in this way. -/
def IsThin (H : Subgroup (GL (Fin m) E)) (N : ℕ) : Prop := ∃ S : Set (Fin m → E), S.ncard ≤ N ∧ Blocks S H

theorem IsThin.mono {N' : ℕ} (thin : IsThin H N) (sub : H' ≤ H) (le : N ≤ N') : IsThin H' N' :=
  thin.imp fun _ ⟨small, blocks⟩ => ⟨small.trans le, fun c d h => blocks c d (h.mono sub)⟩

variable [Fintype E]

/-! ## Finding a nonzero entry -/

theorem half_le_pr_dotProduct_ne_zero {v : Fin k → E} (ne : v ≠ 0) : 1 / 2 ≤ (unif (Fin k → E)).pr fun w => v ⬝ᵥ w ≠ 0 := by
  have two : (2 : ℝ) ≤ card E := by exact_mod_cast Fintype.one_lt_card
  rw [Law.pr_not, pr_eq_of_unif (law_dotProduct ne)]
  linarith [one_div_le_one_div_of_le two_pos two]

theorem quarter_le_pr_entry_ne_zero {X : Matrix (Fin k) (Fin k) E} (ne : X ≠ 0) :
    1 / 4 ≤ ((unif (Fin k → E)).prod (unif (Fin k → E))).pr fun p => p.1 ⬝ᵥ X *ᵥ p.2 ≠ 0 := by
  classical
  obtain ⟨i, row⟩ : ∃ i, X i ≠ 0 := Function.ne_iff.1 ne
  have given (e : Fin k → E) : (if X i ⬝ᵥ e ≠ 0 then 1 / 2 else 0) ≤ (unif (Fin k → E)).pr fun l => l ⬝ᵥ X *ᵥ e ≠ 0 := by
    split_ifs with h
    · simpa only [dotProduct_comm (X *ᵥ e)] using half_le_pr_dotProduct_ne_zero (v := X *ᵥ e) fun zero => h (congrFun zero i)
    · exact Law.pr_nonneg _ _
  rw [Law.pr_prod']
  refine le_trans ?_ (Law.ex_mono _ given)
  rw [Law.ex_ite]
  linarith [half_le_pr_dotProduct_ne_zero row]

/-- One pair of vectors detects a quarter of any random family of nonzero matrices. -/
theorem exists_common_entry {Ω : Type} (μ : Law Ω) (P : Ω → Matrix (Fin k) (Fin k) E → Prop) :
    ∃ l e : Fin k → E, (μ.pr fun ω => ∃ X, X ≠ 0 ∧ P ω X) / 4 ≤ μ.pr fun ω => ∃ X, l ⬝ᵥ X *ᵥ e ≠ 0 ∧ P ω X := by
  classical
  set vectors := (unif (Fin k → E)).prod (unif (Fin k → E))
  obtain ⟨p, best⟩ := vectors.exists_ex_le fun p => μ.pr fun ω => ∃ X, p.1 ⬝ᵥ X *ᵥ p.2 ≠ 0 ∧ P ω X
  refine ⟨p.1, p.2, ?_⟩
  calc (μ.pr fun ω => ∃ X, X ≠ 0 ∧ P ω X) / 4
      ≤ μ.ex fun ω => vectors.pr fun p => ∃ X, p.1 ⬝ᵥ X *ᵥ p.2 ≠ 0 ∧ P ω X := by
        rw [μ.pr_eq, ← Law.ex_div_const]
        refine Law.ex_mono _ fun ω => ?_
        split_ifs with h
        · obtain ⟨X, ne, hX⟩ := h
          exact (quarter_le_pr_entry_ne_zero ne).trans (Law.pr_mono _ fun _ entry => ⟨X, entry, hX⟩)
        · exact (zero_div _).trans_le (Law.pr_nonneg _ _)
    _ = vectors.ex fun p => μ.pr fun ω => ∃ X, p.1 ⬝ᵥ X *ᵥ p.2 ≠ 0 ∧ P ω X := Law.ex_comm _ _ _
    _ ≤ μ.pr fun ω => ∃ X, p.1 ⬝ᵥ X *ᵥ p.2 ≠ 0 ∧ P ω X := best

/-! ## Matrices of low rank in a coset -/

/-- No nontrivial combination of the rows of `A` lies in `S`. -/
def Avoids (S : Set (Fin m → E)) (A : Matrix (Fin k) (Fin m) E) : Prop := ∀ y, y ≠ 0 → y ᵥ* A ∉ S

/-- A random matrix usually avoids a small set. -/
theorem pr_not_avoids_le {S : Set (Fin m → E)} (small : S.ncard ≤ N) :
    ((unif (Matrix (Fin k) (Fin m) E)).pr fun A => ¬Avoids S A) ≤ card E ^ k * (N / card E ^ m) := by
  refine ((Law.pr_mono _ fun A h => by simpa [Avoids] using h).trans (pr_exists_vecMul_mem_le S)).trans ?_
  rw [Fintype.card_fin, Fintype.card_fin]
  gcongr

/-- Few pairs `(A, B)` avoid a blocking set and give a member of the coset, or else they would contain the pattern. -/
theorem Blocks.pr_lt {S : Set (Fin m → E)} (blocks : Blocks S H) (γ₀ : GL (Fin m) E) (l e : Fin k → E) {δ : ℝ}
    (nonneg : 0 ≤ δ) (wide : 2 * (card E : ℝ) ^ (49 * k - m / 2 : ℝ) < δ ^ 7) :
    ((twoMatrices E k m).pr fun (A, B) => ∃ X : Matrix (Fin k) (Fin k) E, l ⬝ᵥ X *ᵥ e ≠ 0 ∧
      Avoids S A ∧ Avoids S B ∧ ∃ h ∈ H, (h * γ₀).val = 1 + Bᵀ * X * A) < δ := by
  by_contra! dense
  have seven : card Vertex = 7 := rfl
  obtain ⟨A, B, good, products⟩ := exists_pattern
    (fun A B => ∃ X : Matrix (Fin k) (Fin k) E, l ⬝ᵥ X *ᵥ e ≠ 0 ∧
      Avoids S A ∧ Avoids S B ∧ ∃ h ∈ H, (h * γ₀).val = 1 + Bᵀ * X * A)
    (fun u v => (pattern u v : E) • vecMulVec e l) <| by
      rw [seven, show ((7 : ℕ) : ℝ) ^ 2 = 49 by norm_num]
      exact wide.trans_le (pow_le_pow_left₀ nonneg dense 7)
  choose X entry avoidsA avoidsB h mem form using good
  have coset (u v : Vertex) : h u * γ₀ * (h v * γ₀)⁻¹ ∈ H := by simpa [mul_assoc] using mul_mem (mem u) (inv_mem (mem v))
  obtain ⟨a, t, ne, column | row⟩ := blocks _ _ (hasElementary_of_pattern coset form entry products)
  · have nonzero : X (source a) *ᵥ e ≠ 0 := fun zero => entry (source a) (by rw [zero, dotProduct_zero])
    exact avoidsB (source a) _ (smul_ne_zero ne nonzero) (by rwa [smul_vecMul])
  · have nonzero : l ᵥ* X (sink a) ≠ 0 := fun zero => entry (sink a) (by rw [dotProduct_mulVec, zero, zero_dotProduct])
    exact avoidsA (sink a) _ (smul_ne_zero ne nonzero) (by rwa [smul_vecMul])

/-- For random `A` and `B`, a coset of a thin subgroup rarely contains a matrix `1 + Bᵀ X A` with `X ≠ 0`. -/
theorem IsThin.pr_low_rank_le (thin : IsThin H N) (γ₀ : GL (Fin m) E) {δ : ℝ} (nonneg : 0 ≤ δ)
    (wide : 2 * (card E : ℝ) ^ (49 * k - m / 2 : ℝ) < δ ^ 7) :
    ((twoMatrices E k m).pr fun (A, B) =>
      ∃ X : Matrix (Fin k) (Fin k) E, X ≠ 0 ∧ ∃ h ∈ H, (h * γ₀).val = 1 + Bᵀ * X * A) ≤
      4 * δ + 2 * (card E ^ k * (N / card E ^ m)) := by
  obtain ⟨S, card_le, blocks⟩ := thin
  have avoids := pr_not_avoids_le (k := k) card_le
  have first : ((twoMatrices E k m).pr fun p => ¬Avoids S p.1) ≤ card E ^ k * (N / card E ^ m) := by
    rwa [← Law.pr_map _ Prod.fst fun A => ¬Avoids S A, Law.prod_map_fst]
  have second : ((twoMatrices E k m).pr fun p => ¬Avoids S p.2) ≤ card E ^ k * (N / card E ^ m) := by
    rwa [← Law.pr_map _ Prod.snd fun A => ¬Avoids S A, Law.prod_map_snd]
  let Gives (p : Matrix (Fin k) (Fin m) E × Matrix (Fin k) (Fin m) E) (X : Matrix (Fin k) (Fin k) E) : Prop :=
    Avoids S p.1 ∧ Avoids S p.2 ∧ ∃ h ∈ H, (h * γ₀).val = 1 + p.2ᵀ * X * p.1
  have avoiding : ((twoMatrices E k m).pr fun p => ∃ X, X ≠ 0 ∧ Gives p X) ≤ δ * 4 := by
    obtain ⟨l, e, quarter⟩ := exists_common_entry (twoMatrices E k m) Gives
    exact (div_le_iff₀ (by norm_num)).1 (quarter.trans (blocks.pr_lt γ₀ l e nonneg wide).le)
  calc _ ≤ ((twoMatrices E k m).pr fun p => ∃ X, X ≠ 0 ∧ Gives p X) +
          (twoMatrices E k m).pr fun p => ¬Avoids S p.1 ∨ ¬Avoids S p.2 := by
        refine Law.pr_le_add _ fun (A, B) ⟨X, ne, form⟩ => ?_
        by_cases both : Avoids S A ∧ Avoids S B
        exacts [.inl ⟨X, ne, both.1, both.2, form⟩, .inr (not_and_or.1 both)]
    _ ≤ _ := add_le_add avoiding ((Law.pr_or_le _ _ _).trans (add_le_add first second))
    _ = _ := by ring

/-- A negative power of the size of the field is at most that power of 2. -/
theorem card_rpow_le {x : ℝ} {t : ℕ} (le : x ≤ -t) : (card E : ℝ) ^ x ≤ 1 / 2 ^ t := by
  have two : (2 : ℝ) ≤ card E := by exact_mod_cast Fintype.one_lt_card
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith) le).trans ?_
  rw [Real.rpow_neg (by linarith), Real.rpow_natCast, ← one_div]
  gcongr

/-- **A random `K` usually meets a coset of a thin subgroup in the identity at most.** -/
theorem IsThin.pr_meets_le (thin : IsThin H N) (γ₀ : GL (Fin m) E) (sum : ρ + k = m) (six : 6 ≤ k) (wide : 4000 * k ≤ m)
    (small : 32 * N ≤ card E ^ ρ) :
    ((twoMatrices E ρ m).pr fun W => ∃ h ∈ H, h * γ₀ ≠ 1 ∧ W.1 * ((h * γ₀).val - 1)ᵀ = 0 ∧ W.2 * ((h * γ₀).val - 1) = 0) ≤
      1 / 4 := by
  set Γ := fun x : Matrix (Fin m) (Fin m) E => x ≠ 0 ∧ ∃ h ∈ H, (h * γ₀).val = 1 + x
  have dense : 2 * (card E : ℝ) ^ (49 * k - m / 2 : ℝ) < (1 / 32) ^ 7 := by
    have exponent : (49 * k - m / 2 : ℝ) ≤ -(37 : ℕ) := by
      have : (6 : ℝ) ≤ k := by exact_mod_cast six
      have : (4000 * k : ℝ) ≤ m := by exact_mod_cast wide
      push_cast
      linarith
    linarith [card_rpow_le (E := E) exponent]
  have avoids : (card E ^ k * (N / card E ^ m) : ℝ) ≤ 1 / 32 := by
    have count : card E ^ k * (32 * N) ≤ card E ^ m :=
      (Nat.mul_le_mul_left _ small).trans_eq (by rw [← pow_add, add_comm, sum])
    have pos : (0 : ℝ) < card E ^ m := pow_pos (Nat.cast_pos.2 Fintype.card_pos) m
    rw [← mul_div_assoc, div_le_div_iff₀ pos (by norm_num), one_mul, mul_assoc, mul_comm (N : ℝ)]
    exact_mod_cast count
  have rare : ((twoMatrices E k m).pr fun (A, B) => ∃ X : Matrix (Fin k) (Fin k) E, Γ (Bᵀ * X * A)) ≤ 3 / 16 :=
    le_trans (Law.pr_mono _ fun _ ⟨X, ne, form⟩ => ⟨X, fun zero => ne (by simp [zero]), form⟩)
      ((thin.pr_low_rank_le γ₀ (by norm_num) dense).trans (by linarith))
  calc _ ≤ (twoMatrices E ρ m).pr fun W => ∃ x, Γ x ∧ W.1 * xᵀ = 0 ∧ W.2 * x = 0 :=
        Law.pr_mono _ fun _ ⟨h, mem, ne, zero⟩ =>
          ⟨_, ⟨sub_ne_zero.2 fun eq => ne (Units.ext eq), h, mem, (add_sub_cancel _ _).symm⟩, zero⟩
    _ ≤ 3 / 16 + 2 / 2 ^ 6 + 2 / 2 ^ 6 :=
        (pr_in_kernels_le Γ sum (by omega) six).trans (add_le_add (add_le_add rare le_rfl) le_rfl)
    _ = 1 / 4 := by norm_num

end OneWayActions.LinearGroups
