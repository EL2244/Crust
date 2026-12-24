import DualDistance.Background.ParityChecks
import DualDistance.Expander.Draw.Deletion
import DualDistance.Expander.Draw.UnionBound

/-!
# Drawing the equations

Lemma 6.3. Variables are placed at the hubs of a graph and equations at its sites, and each equation draws its variables
at random from the neighbouring hubs. Some equations clump together by chance, and we delete them. What remains has
small excess on all sets up to a linear size, and therefore expands. The four steps of the proof are in `Draw.Excess`,
`Draw.Moment`, `Draw.UnionBound` and `Draw.Deletion`.
-/

noncomputable section
namespace DualDistance
open Finset Real

/-- Numbering equations and variables turns a list of the variables of each equation into a matrix. -/
theorem exists_system {E V : Type} [Fintype E] [Fintype V] [DecidableEq V] (vars : E → Finset V) :
    ∃ (S : System) (row : Fin S.M ≃ E) (column : Fin S.N ≃ V),
      ∀ e, vars (row e) = (S.vars e).map column.toEmbedding := by
  let row := (Fintype.equivFin E).symm
  let column := (Fintype.equivFin V).symm
  refine ⟨⟨_, _, .of fun e x => if column x ∈ vars (row e) then 1 else 0⟩, row, column, fun e => ?_⟩
  ext x
  simp [System.vars, mem_map_equiv]

namespace SiteGraph
variable {Q k κ ℓ : ℕ} {Γ : SiteGraph Q} {ρ ε : ℝ}

variable (Γ) in
/-- A system with its variables at the hubs and its equations at the sites, as in the conclusion of Lemma 6.3. -/
structure Wiring (k κ ℓ : ℕ) (ε : ℝ) extends System where
  site : Fin M → Γ.Site
  hub : Fin N → Γ.Hub
  N_eq : N = k * ℓ * Γ.size
  card_at_site_le : ∀ g, #{e | site e = g} ≤ κ * ℓ
  le_M : κ * ℓ * Γ.size ≤ 2 * M
  arity : toSystem.HasArity k
  adjacent : ∀ e, ∀ x ∈ toSystem.vars e, hub x ∈ Γ.hubs (site e)
  card_star_le : ∀ x, #(toSystem.star x) ≤ 8 * k * κ
  excess_le : ∀ U, Q * #U ≤ Γ.size → excess toSystem.vars U ≤ (1 + ε) * #U

/-- The equations that are kept form such a system, if there are enough of them. -/
theorem Outcome.nonempty_wiring [NeZero Q] [NeZero ℓ] {ω : Γ.Outcome k κ ℓ} (hω : ω ∈ (Γ.draw k κ ℓ).support)
    (hε : 0 ≤ ε) (half : κ * ℓ * Γ.size ≤ 2 * #(ω.kept ε)) : Nonempty (Γ.Wiring k κ ℓ ε) := by
  obtain ⟨S, row, column, vars_eq⟩ := exists_system fun e : ω.kept ε => ω.vars e
  have mem_vars {e x} (hx : x ∈ S.vars e) : column x ∈ ω.vars (row e) := vars_eq e ▸ mem_map_of_mem _ hx
  have injective : Function.Injective fun e => (row e).1 := Subtype.val_injective.comp row.injective
  refine ⟨S, fun e => (row e).1.1, fun x => (column x).1.2, ?_, fun g => ?_, ?_, fun e => ?_,
    fun e x hx => ω.hub_mem hω (mem_vars hx), fun x => ?_, fun U small => ?_⟩
  · simpa [Γ.card_hub, mul_right_comm k ℓ] using Fintype.card_congr column
  · exact (card_le_card_of_injOn (t := {g} ×ˢ univ) _ (fun e he => mem_product.2 (by simpa using he))
      injective.injOn).trans (by simp)
  · rwa [← Fintype.card_coe, ← Fintype.card_congr row, Fintype.card_fin] at half
  · rw [← ω.card_vars (row e), vars_eq, card_map]
  · refine le_trans (card_le_card_of_injOn _ (fun e he => ?_) injective.injOn) (ω.card_kept_star_le (ε := ε) (column x))
    exact mem_filter.2 ⟨(row e).2, mem_vars (System.mem_star_iff.1 he)⟩
  · have := ω.excess_kept_le hε (U := U.map column.toEmbedding) (by rwa [card_map])
    rw [excess, ← row.sum_comp] at this
    simpa only [vars_eq, ← map_inter, card_map, excess] using this

/-- **Lemma 6.3.** It holds for any graph that contracts small sets by a factor `ρ` satisfying (6.2). -/
theorem ContractsSmallSets.nonempty_wiring [NeZero Q] (hΓ : Γ.ContractsSmallSets ρ) (hρ : 0 ≤ ρ) (hk : 3 ≤ k)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (κ_pos : 0 < κ) (hκ : κ * k ^ 2 * exp (4 * k) * ρ ^ (3 / 4 : ℝ) ≤ 1)
    (hℓ : (2 * k ^ 2 * Q ^ 4 : ℝ) ^ (4 / ε) ≤ ℓ) : Nonempty (Γ.Wiring k κ ℓ ε) := by
  have base : (2 * k ^ 2 : ℝ) ≤ 2 * k ^ 2 * Q ^ 4 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Nat.one_le_cast.2 (NeZero.pos Q)))
  have base' : (2 * 3 ^ 2 : ℝ) ≤ 2 * k ^ 2 * Q ^ 4 := le_trans (by gcongr; exact_mod_cast hk) base
  have large : 64 * k ^ 2 ≤ (ℓ : ℝ) :=
    calc (64 * k ^ 2 : ℝ) ≤ (2 * 3 ^ 2) ^ 3 * (2 * k ^ 2) := by linarith [sq_nonneg (k : ℝ)]
      _ ≤ (2 * k ^ 2 * Q ^ 4) ^ 3 * (2 * k ^ 2 * Q ^ 4) := mul_le_mul (by gcongr) base (by positivity) (by positivity)
      _ ≤ (2 * k ^ 2 * Q ^ 4 : ℝ) ^ (4 / ε) := by
          rw [← pow_succ, ← rpow_natCast _ (3 + 1)]
          exact rpow_le_rpow_of_exponent_le (by linarith) ((le_div_iff₀ hε).2 (by push_cast; linarith))
      _ ≤ ℓ := hℓ
  have very_large : 2 * (k * Q ^ 2) ^ 2 ≤ (ℓ : ℝ) ^ (ε / 4) := by
    rw [← inv_div, rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity)] at hℓ
    linarith
  have k_pos : 0 < k := by omega
  have : NeZero ℓ := ⟨Nat.cast_ne_zero.1 (large.trans_lt' (by positivity)).ne'⟩
  obtain ⟨ω, hω, half⟩ := exists_half_kept k_pos κ_pos large (ex_card_badVars_le hΓ hρ hκ hε k_pos hε₁ very_large)
  exact ω.nonempty_wiring hω hε.le half

end SiteGraph
end DualDistance
