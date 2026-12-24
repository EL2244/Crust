import MerklePuzzles.Method.Function
import MerklePuzzles.Method.ChangeOfBasis

/-!
# Disguising a zero of Φ as a random puzzle (Lemma 10.6, steps (i) to (v))

Suppose that the entries of an index on the hyperedge `j` are fixed, and that `U(j)` lies in the span of the masks.
Random symmetries of Φ move `j` to a random place, give it a random value, and make its entries random. None of them
needs to know `j`. So an inverter for random puzzles finds `j`, with a quarter of its usual probability.
-/

noncomputable section
namespace MerklePuzzles
open Matrix

/-! ## Random terms with a given total -/

section
variable {C V : Type} [Fintype C] [Inhabited C] [DecidableEq C] [AddCommGroup V]

/-- Change the first term of `γ` so that the total is `σ`. -/
def withSum (σ : V) (γ : C → V) : C → V := fun t => γ t + if t = default then σ - ∑ t, γ t else 0

@[simp] theorem sum_withSum (σ : V) (γ : C → V) : ∑ t, withSum σ γ t = σ := by
  simp [withSum, Finset.sum_add_distrib]

theorem add_withSum (a γ : C → V) (σ : V) : (fun t => a t + withSum σ γ t) = withSum (∑ t, a t + σ) (a + γ) := by
  funext t
  simp [withSum, Finset.sum_add_distrib, add_assoc]

/-- To draw uniform terms, one may draw their total first. -/
theorem ex_withSum [Finite V] (φ : (C → V) → ℝ) :
    (unif (C → V)).ex φ = (unif V).ex fun σ => (unif (C → V)).ex fun γ => φ (withSum σ γ) := by
  have twice : Function.Involutive fun p : V × (C → V) => (∑ t, p.2 t, withSum p.1 p.2) := fun p => by
    refine Prod.ext (sum_withSum ..) (funext fun t => ?_)
    show withSum p.1 p.2 t + (if t = default then ∑ t, p.2 t - ∑ t, withSum p.1 p.2 t else 0) = _
    rw [sum_withSum, withSum]
    split_ifs <;> abel
  simpa only [ex_unif_pair, Law.ex_const] using (ex_unif_comp (law_bijective twice.bijective) fun p => φ p.2).symm

end

/-! ## The symmetries -/

variable {F : Type} [Field F] {D κ : ℕ}

/-- Steps (i) and (ii): add the combination `z` of the masks to `U`, and change the basis by `M`. -/
def twist (M : Matrix (Fin (D + κ)) (Fin (D + κ)) F) (z : Fin D → F) (σ : Entry F D κ) : Entry F D κ :=
  (M *ᵥ (σ.1 + ∑ i, z i • σ.2 i), fun i => M *ᵥ σ.2 i)

/-- Twisting the entries of a hyperedge twists its sum. -/
theorem sum_twist {C : Type} [Fintype C] (M : Matrix _ _ F) (z : Fin D → F) (a : C → Entry F D κ) :
    ∑ t, twist M z (a t) = twist M z (∑ t, a t) := by
  refine (map_sum (AddMonoidHom.mk' (twist M z) fun σ τ =>
    Prod.ext ?_ (funext fun i => mulVec_add M (σ.2 i) (τ.2 i))) a _).symm
  simp only [twist, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib, mulVec_add]
  abel

variable [Fintype F]

theorem bijective_twist {M : Matrix (Fin (D + κ)) (Fin (D + κ)) F} (unit : IsUnit M) (z : Fin D → F) :
    Function.Bijective (twist M z) := by
  have cancel := mulVec_injective_iff_isUnit.2 unit
  refine Finite.injective_iff_bijective.1 fun σ τ same => ?_
  have masks : σ.2 = τ.2 := funext fun i => cancel (congrFun (congrArg Prod.snd same) i)
  exact Prod.ext (by simpa [masks] using cancel (congrArg Prod.fst same)) masks

/-- The random choices `M`, `z`, `y`, `δ` and `γ` of a disguise. -/
abbrev Disguise (J C F : Type) (D κ : ℕ) : Type :=
  (Fin (D + κ) → Fin (D + κ) → F) × (Fin D → F) × (Fin κ → F) × J × (C → Entry F D κ)

/-- The translation `δ`, which has to be undone on the inverter's answer. -/
def Disguise.shift {J C F : Type} : Disguise J C F D κ → J := fun (_, _, _, δ, _) => δ

namespace Hypergraph
variable {J C P : Type} [AddCommGroup J] [AddCommGroup P] [Fintype C] [Finite P] (H : Hypergraph J C P)

/-- Step (v): move every hyperedge by `δ`. -/
def translate {V : Type} (δ : J) (W : Table C P V) : Table C P V := fun e => W (e.1, e.2 - H.place e.1 δ)

/-- A translation moves the planted entries, and leaves the others uniform. -/
theorem ex_translate_plant {V : Type} [Finite V] [Nonempty V] (δ j : J) (a : C → V) (φ : Table C P V → ℝ) :
    ((unif (Table C P V)).ex fun W => φ (H.translate δ (H.plant j a W))) =
      (unif (Table C P V)).ex fun W => φ (H.plant (j + δ) a W) := by
  have uniform : law (H.translate (V := V) δ) = unif _ :=
    law_restrict (e := fun e : C × P => (e.1, e.2 - H.place e.1 δ)) fun ⟨t, z⟩ ⟨t', z'⟩ same => by
      obtain ⟨rfl, h⟩ := Prod.mk.inj same
      simpa using h
  rw [← ex_unif_comp uniform fun W => φ (H.plant (j + δ) a W)]
  refine Law.ex_congr _ fun W => congrArg φ (funext fun e => ?_)
  have moved : e.2 - H.place e.1 δ = H.place e.1 j ↔ e.2 = H.place e.1 (j + δ) := by rw [H.place_add, sub_eq_iff_eq_add]
  simp only [translate, plant]
  split_ifs <;> tauto

variable [Finite J] [Inhabited C] [DecidableEq C] (inverter : Table C P (Entry F D κ) × (Fin κ → F) → Law J)

/-- The puzzle for the inverter. Steps (iii) and (iv) add a constant to each class, in such a way that `(0, y)` is
added to `U(j)` for every `j`. -/
def disguise (s : Table C P (Entry F D κ)) : Disguise J C F D κ → Table C P (Entry F D κ) × (Fin κ → F)
  | (M, z, y, δ, γ) => (fun e => twist (.of M) z (H.translate δ s e) + withSum (padded D y, 0) γ e.1, y)

/-- Look for a zero of `Φ s`: show the inverter a disguised copy of `s`, and move its answer back. -/
def findZero (s : Table C P (Entry F D κ)) : Law J :=
  (unif (Disguise J C F D κ)).bind fun c => (inverter (H.disguise s c)).map (· - c.shift)

/-! ## The disguised puzzle is a random puzzle -/

/-- The probability that the inverter, asked for the value `y`, finds a random hyperedge whose sums are `σ`. -/
def chance (σ : Entry F D κ) (y : Fin κ → F) : ℝ :=
  (unif J).ex fun j => (unif (C → Entry F D κ)).ex fun γ => (unif (Table C P (Entry F D κ))).ex fun s =>
    (inverter (H.plant j (withSum σ γ) s, y)).pr (· = j)

/-- To draw a random puzzle, one may draw the sums of its hidden hyperedge first. -/
theorem recovery_eq_ex_chance :
    recovery (H.Φ F D κ) inverter = (unif (Entry F D κ)).ex fun σ => (valueOfSums σ).elim 0 (H.chance inverter σ) := by
  rw [recovery, Law.ex_comm]
  refine (Law.ex_congr _ fun j => (H.ex_plant j _).trans (ex_withSum _)).trans ?_
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun σ => ?_
  simp only [Φ_eq, sum_plant, sum_withSum]
  cases valueOfSums σ with
  | none => simp only [Option.elim, Law.ex_const]
  | some y => rfl

/-- After steps (iv) and (v), nothing is left of `j` and its entries but their sums. -/
theorem ex_disguise (j : J) (a : C → Entry F D κ) {M} (unit : IsUnit (Matrix.of M)) (z y) :
    ((unif J).ex fun δ => (unif (C → Entry F D κ)).ex fun γ => (unif (Table C P (Entry F D κ))).ex fun s =>
      (inverter (H.disguise (H.plant j a s) (M, z, y, δ, γ))).pr (· - δ = j)) =
      H.chance inverter (twist (.of M) z (∑ t, a t) + (padded D y, 0)) y := by
  -- The new hyperedge `j + δ` is uniform, and so are its entries, given their sum.
  refine (Law.ex_congr _ fun δ => ?_).trans (ex_unif_comp (law_add_left j) _)
  refine (Law.ex_congr _ fun γ => ?_).trans (ex_unif_comp (law_add_left fun t => twist (.of M) z (a t)) _)
  -- The other entries go through bijections, and stay uniform.
  let f (e : C × P) (σ : Entry F D κ) := twist (.of M) z σ + withSum (padded D y, 0) γ e.1
  have bijective (e : C × P) : Function.Bijective (f e) := (Equiv.addRight _).bijective.comp (bijective_twist unit z)
  refine (H.ex_translate_plant δ j a fun s => (inverter (fun e => f e (s e), y)).pr (· - δ = j)).trans ?_
  refine (H.ex_map_plant (j + δ) a bijective fun s => (inverter (s, y)).pr (· - δ = j)).trans ?_
  simp only [f, add_withSum, sum_twist, sub_eq_iff_eq_add]

/-- **The inverter finds any given zero,** as long as the entries outside it are uniform. -/
theorem findZero_finds (j : J) (a : C → Entry F D κ) (independent : LinearIndependent F (∑ t, a t).2)
    (zero : (∑ t, a t).1 ∈ Submodule.span F (Set.range (∑ t, a t).2)) :
    recovery (H.Φ F D κ) inverter / 4 ≤
      (unif (Table C P (Entry F D κ))).ex fun s => (H.findZero inverter (H.plant j a s)).pr (· = j) := by
  have nonneg (R : Fin D → Fin (D + κ) → F) : 0 ≤ (unif (Fin D → F)).ex fun z => (unif (Fin κ → F)).ex fun y =>
      H.chance inverter (∑ i, z i • R i + padded D y, R) y := by
    iterate 5 refine Law.ex_nonneg _ _ fun _ => ?_
    exact Law.pr_nonneg _ _
  rw [Submodule.mem_span_range_iff_exists_fun] at zero
  obtain ⟨z₀, zero⟩ := zero
  simp only [findZero, Law.pr_bind, Law.pr_map]
  rw [Law.ex_comm, recovery_eq_ex_chance, ex_valueOfSums]
  simp only [ex_unif_pair]
  -- Step (ii) makes the sums of the masks uniform.
  refine (ex_change_of_basis independent (fun R => by split_ifs; exacts [nonneg R, le_rfl])
    fun R h => ite_eq_right (mt linearIndependent_of_pivots h)).trans (Law.ex_mono _ fun M => ?_)
  by_cases unit : IsUnit M
  · rw [ite_eq_left unit]
    refine le_trans (b := (unif (Fin D → F)).ex fun z => (unif (Fin κ → F)).ex fun y =>
      H.chance inverter (∑ i, z i • M *ᵥ (∑ t, a t).2 i + padded D y, fun i => M *ᵥ (∑ t, a t).2 i) y)
      (by split_ifs; exacts [le_rfl, nonneg _]) ?_
    -- Step (i) makes the combination `z₀ + z` uniform.
    rw [← ex_unif_comp (law_add_left z₀)]
    refine Law.ex_mono _ fun z => Law.ex_mono _ fun y =>
      le_of_eq (.trans ?_ (H.ex_disguise inverter j a (M := M) unit z y).symm)
    show _ = H.chance inverter (twist M z _ + _) y
    simp only [twist, ← zero, Prod.mk_add_mk, add_zero, mulVec_add, mulVec_sum, mulVec_smul, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
  · rw [ite_eq_right unit]
    iterate 5 refine Law.ex_nonneg _ _ fun _ => ?_
    exact Law.pr_nonneg _ _

end Hypergraph
end MerklePuzzles
