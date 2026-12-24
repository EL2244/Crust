import SmallMemory.Levels.Guessing
import SmallMemory.Levels.Approximation
import SmallMemory.Levels.Planting

/-!
# The amplitude of touching given rows (Proposition 7.1)

To touch `j` given rows of the next level, Eve needs `k j` given names. We plant these in the tables at an adjustable rate. Her chance
is close to a polynomial of low degree in the planted bits, and it is tiny when few names are planted. So it is small at the true rate.
-/

noncomputable section
namespace SmallMemory
open Finset Shared.Quantum
open Real (exp exp_le_exp)
namespace Wiring
variable {X Y Work Row Vertex Index Name Token : Type} [DecidableEq Vertex] [DecidableEq Name] {k : ℕ}
  (W : Wiring X Y Vertex Index Name Token Row k)

/-- The names at the vertex `u` that the rows in `A` need. -/
def marked (A : Finset Row) (u : Vertex) : Finset Name :=
  {p ∈ A ×ˢ (univ : Finset (Fin k)) | (W.needs p.1 p.2).1 = u}.image fun p => (W.needs p.1 p.2).2

theorem card_marked_le (A : Finset Row) (u : Vertex) : #(W.marked A u) ≤ #A := by
  refine card_image_le.trans (card_le_card_of_injOn Prod.fst (fun p hp => by simp_all) ?_)
  rintro ⟨ρ, ℓ⟩ h ⟨_, ℓ'⟩ h' (rfl : ρ = _)
  exact Prod.ext rfl (W.needs_vertex_injective ρ ((mem_filter.1 h).2.trans (mem_filter.1 h').2.symm))

variable [Fintype Vertex]

theorem sum_card_marked_le (A : Finset Row) : ∑ u, #(W.marked A u) ≤ k * #A := by
  refine (sum_le_sum fun u _ => card_image_le).trans ?_
  rw [← card_eq_sum_card_fiberwise fun _ _ => mem_univ _]
  simp [mul_comm]

variable [Fintype Index]

/-- If few marked names have been planted, then many of the rows lack a token. -/
theorem exists_missing {A : Finset Row} {j' : ℕ} (hj : j' ≤ #A) {g : Vertex → Index → Bool → Name}
    (unmarked : ∀ u i, g u i false ∉ W.marked A u) {β : Vertex × Index → Bool} (few : #{ρ | β ρ} < k * (#A - j' + 1)) :
    ∃ S ⊆ A, #S = j' ∧ ∀ ρ ∈ S, ∃ ℓ, ∀ u i, W.needs ρ ℓ ≠ (u, g u i (β (u, i))) := by
  classical
  let Lacks (ρ) := ∃ ℓ, ∀ u i, W.needs ρ ℓ ≠ (u, g u i (β (u, i)))
  have planted : #({ρ ∈ A | ¬Lacks ρ} ×ˢ (univ : Finset (Fin k))) ≤ #{ρ | β ρ} := by
    refine (card_le_card_of_injOn _ ?_ W.needs_injective.injOn).trans (card_image_le (f := fun r => (r.1, g r.1 r.2 true)))
    rintro ⟨ρ, ℓ⟩ h
    obtain ⟨hρ, complete⟩ := mem_filter.1 (mem_product.1 h).1
    obtain ⟨u, i, e⟩ : ∃ u i, W.needs ρ ℓ = (u, g u i (β (u, i))) := by by_contra! no; exact complete ⟨ℓ, no⟩
    rcases hβ : β (u, i) <;> rw [hβ] at e
    · exact (unmarked u i (mem_image.2 ⟨(ρ, ℓ), by simpa [e] using hρ, by rw [e]⟩)).elim
    · exact mem_image.2 ⟨(u, i), by simpa using hβ, e.symm⟩
  rw [card_product, card_univ, Fintype.card_fin, mul_comm] at planted
  have := Nat.lt_of_mul_lt_mul_left (planted.trans_lt few)
  have := card_filter_add_card_filter_not (s := A) Lacks
  obtain ⟨S, sub, card⟩ := exists_subset_card_eq (show j' ≤ #(A.filter Lacks) by omega)
  exact ⟨S, sub.trans (filter_subset _ _), card, fun ρ hρ => (mem_filter.1 (sub hρ)).2⟩

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype Work] [DecidableEq Work] [DecidableEq Row]
  [DecidableEq Index] [Fintype Name] [Nonempty (Index ↪ Name)] [Fintype Token] [DecidableEq Token] [Nontrivial Token]

/-- **Proposition 7.1.** An interval that consists of `R` sparse ones is very unlikely to touch `j` given rows of the next level.
The three terms are Eve's three ways of succeeding. She may find `r` of the tokens in the tables, which have at least `N` rows. She may
guess a token for each of `j'` rows, with a chance of `guess` each. Or she may profit from the error `ε`. -/
theorem ex_weight_amplitude_le {P : Program X Y Work} {level : Law (Layout X Y (Vertex × Index))} {a q R s j j' r N : ℕ}
    {ε guess : ℝ} (pieces : Pieces (P.Sparse level s ε) a R q) (ε0 : 0 ≤ ε) (small : R * ε ≤ 1 / 2)
    (hk : 1 ≤ k) (one_le : 1 ≤ j') (le_j : j' ≤ j) (hr : r = k * (j - j' + 1))
    (few : 20 * j ≤ N) (rows : N ≤ Fintype.card Index) (spare : Fintype.card Index + j ≤ Fintype.card Name)
    (hguess : exp 1 ^ 4 * (2 * q : ℕ) ^ 2 / Fintype.card Token ≤ guess)
    (J : X → Option Y) (f : Row → Y) {A : Finset Row} (hA : #A = j) {ψ : Ket ((X × Y) × Work)} (hψ : IsState ψ) :
    ((W.next level).ex fun L => weight (P.amplitude L J a q f A) ψ) ≤
      3 ^ (k * j) * ((4 * exp 1 ^ 2 * R ^ 2 * s ^ 2 * j / (N * r ^ 2)) ^ r +
        exp (2 * (k * j)) * (guess ^ j' + 2 ^ (j + 2) * (R * ε))) := by
  have : Nonempty Index := Fintype.card_pos_iff.1 (by omega)
  have j0 : (0 : ℝ) < j := by exact_mod_cast (by omega)
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega)
  have I0 : (0 : ℝ) < Fintype.card Index := by exact_mod_cast (by omega)
  have chance0 : 0 ≤ exp 1 ^ 4 * (2 * q : ℕ) ^ 2 / Fintype.card Token := div_nonneg (by positivity) (Nat.cast_nonneg _)
  have guess0 := chance0.trans hguess
  have marked_le (u) := hA ▸ W.card_marked_le A u
  have total_le := hA ▸ W.sum_card_marked_le A
  -- Her chance, as a function of the names in the tables.
  let F (π : Vertex → Index → Name) : ℝ :=
    (unif (Vertex × Name → Token)).ex fun token => level.ex fun L => weight (P.amplitude (W.climb L π token) J a q f A) ψ
  have F0 (π) : 0 ≤ F π := Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => weight_nonneg _ _
  have real : ((W.next level).ex fun L => weight (P.amplitude L J a q f A) ψ) =
      (unif (Vertex → (Index ↪ Name))).ex fun π => F fun u => π u := by
    simp only [next, Law.ex_bind, ex_law]
    rw [Law.ex_comm, ex_unif_pair]
  -- Replace the shuffles by tables with planted names.
  obtain ⟨candidates, unmarked, planting⟩ := exists_planting_all (Index := Index) (W.marked A)
    (fun u => by have := marked_le u; omega) fun u => by have := marked_le u; omega
  refine real.trans_le <| (planting F F0).trans <| mul_le_mul (pow_le_pow_right₀ (by norm_num) total_le)
    (Law.ex_le_const_support _ fun g hg => ?_) (Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => F0 _) (by positivity)
  -- It is close to a polynomial of degree `2 R s`,
  have near := NearDegree.ex (unif (Vertex × Name → Token))
    (W.nearDegree P J f pieces ε0 small (card_pos.1 (show 0 < #A by omega)) hψ g)
  rw [Law.ex_const, hA] at near
  -- and it is tiny when fewer than `r` names are planted.
  have tiny (β : Vertex × Index → Bool) (hβ : #{ρ | β ρ} < r) : |F fun u i => g u i (β (u, i))| ≤ guess ^ j' := by
    obtain ⟨S, sub, rfl, missing⟩ := W.exists_missing (j' := j') (by omega) (unmarked g hg) (β := β) (by rwa [hA, ← hr])
    rw [abs_of_nonneg (F0 _)]
    refine (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun L => ?_)
    exact (W.ex_weight_le_of_missing P J a q f L sub (card_pos.1 one_le) missing hψ).trans (pow_le_pow_left₀ chance0 hguess _)
  -- The rate can go up to `N / j`.
  have expected : ∑ ρ : Vertex × Index, (#(W.marked A ρ.1) / Fintype.card Index : ℝ) ≤ k * j := by
    simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ I0.ne']
    exact_mod_cast total_le
  refine (near.ex_le (M := N / j) (hr ▸ Nat.mul_pos hk (Nat.succ_pos _)) tiny ((one_le_div j0).2 (by exact_mod_cast (by omega)))
    (fun _ => div_nonneg (Nat.cast_nonneg _) I0.le) fun ρ => ?_).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [div_mul_div_comm, div_le_one (mul_pos j0 I0), mul_comm]
    exact_mod_cast Nat.mul_le_mul (marked_le ρ.1) rows
  · congr 1
    push_cast
    field_simp
    ring
  · exact mul_le_mul (exp_le_exp.2 (by linarith)) (le_of_eq (by ring)) (by positivity) (by positivity)

end Wiring
end SmallMemory
