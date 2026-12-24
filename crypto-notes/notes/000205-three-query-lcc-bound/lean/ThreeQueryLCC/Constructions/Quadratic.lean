import ThreeQueryLCC.Constructions.Checks

/-!
# Quadratic codes over every finite field (Proposition 12.1)

Over `F₂` and `F₃` a line has too few points to fit a parabola, so we need variants of the Reed–Muller code. We take the
tables of the quadratic forms `(z, z') ↦ ∑ cᵢⱼ Q (zᵢ, z'ⱼ)`, where `Q` is a fixed bilinear form.

* In odd characteristic, `Q` is multiplication, and the corrector uses the parallelogram law: it reads the points
  `z + d`, `z - d` and `d`, for a random `d`.
* In characteristic two, `Q` is the dot product on `F²`. Here `ω (a, b) = (b, a + b)` is a cube root of unity, and a
  codeword sums to zero over `z`, `z + d`, `z + ω d` and `z + ω² d`. For `F₂` these are the points of a line over `F₄`.

The paper's codes use more of the quadratic forms, which gains a constant factor in the dimension.
-/

namespace ThreeQueryLCC.Constructions

open Finset Function
open Fintype (card)

variable {F B : Type} [Field F]

/-- A nonzero form `Q` whose value at `(z, z')` is a combination of its values at three points, each of which is uniform
when `(d, d')` is. -/
structure ThreePointRule (F B : Type) [Field F] [Zero B] where
  form : B → B → F
  point : Fin 3 → B → B → B
  weight : Fin 3 → F
  spread : ∀ h z, Injective (point h z)
  rule : ∀ z z' d d', form z z' = ∑ h, weight h * form (point h z d) (point h z' d')
  zero : ∀ z, form 0 z = 0 ∧ form z 0 = 0
  one : ∃ u, form u u = 1

def parallelogramRule (two : (2 : F) ≠ 0) : ThreePointRule F F where
  form z z' := z * z'
  point := ![fun z d => z + d, fun z d => z - d, fun _ d => d]
  weight := ![1 / 2, 1 / 2, -1]
  spread h z d d' := by fin_cases h <;> simp
  rule z z' d d' := by simp [Fin.sum_univ_three]; field_simp; ring
  zero z := by simp
  one := ⟨1, mul_one 1⟩

def cubeRootRule (two : (2 : F) = 0) : ThreePointRule F (F × F) where
  form z z' := z.1 * z'.1 + z.2 * z'.2
  point := ![fun z d => z + d, fun z d => z + (d.2, d.1 + d.2), fun z d => z + (d.1 + d.2, d.1)]
  weight _ := 1
  spread h z d d' := by fin_cases h <;> simp [Prod.ext_iff] <;> grind
  rule z z' d d' := by simp [Fin.sum_univ_three]; grind
  zero z := by simp
  one := ⟨(1, 0), by simp⟩

variable (F) in
/-- For every `r` there is a code of length `bʳ` and dimension `r²` whose three queries are each uniform. -/
def HasQuadraticCodes (b : ℕ) : Prop :=
  ∀ r, ∃ (ι : Type) (_ : Fintype ι) (C : LinearCode F ι),
    card ι = b ^ r ∧ C.dim = r ^ 2 ∧ HasChecks 3 (b ^ r) (C : Set (ι → F))

theorem ThreePointRule.hasQuadraticCodes [Zero B] [Fintype B] (Q : ThreePointRule F B) :
    HasQuadraticCodes F (card (B × B)) := fun r => by
  obtain ⟨table, value⟩ : ∃ table : (Fin r × Fin r → F) →ₗ[F] (Fin r → B × B) → F,
      ∀ c z, table c z = ∑ p, Q.form (z p.1).1 (z p.2).2 * c p :=
    ⟨Matrix.mulVecLin (.of fun z p => Q.form (z p.1).1 (z p.2).2), fun _ _ => rfl⟩
  obtain ⟨u, one⟩ := Q.one
  have coefficient (c) (p : Fin r × Fin r) :
      table c (fun i => (if i = p.1 then u else 0, if i = p.2 then u else 0)) = c p := by
    rw [value, sum_eq_single_of_mem p (mem_univ p) fun p' _ ne => ?_]
    · simp [one]
    · rcases not_and_or.1 (Prod.ext_iff.not.1 ne) with ne | ne <;> simp [ne, Q.zero]
  have injective : Injective table := fun c c' eq => funext fun p => by rw [← coefficient c, eq, coefficient]
  have length : card (Fin r → B × B) = card (B × B) ^ r := by rw [Fintype.card_fun, Fintype.card_fin]
  refine ⟨_, _, LinearMap.range table, length, (LinearMap.finrank_range_of_inj injective).trans (by simp [sq]),
    fun z => ?_⟩
  let query (h : Fin 3) (d : Fin r → B × B) (i : Fin r) := (Q.point h (z i).1 (d i).1, Q.point h (z i).2 (d i).2)
  have rule (c d) : table c z = ∑ h, Q.weight h * table c (query h d) := by
    simp only [value, mul_sum, ← mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => by rw [← sum_mul, ← Q.rule]
  refine ⟨_, _, query, length.ge, fun h d d' eq => funext fun i => ?_, ?_⟩
  · obtain ⟨first, second⟩ := Prod.ext_iff.1 (congrFun eq i)
    exact Prod.ext (Q.spread _ _ first) (Q.spread _ _ second)
  · rintro d _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ agree
    simp only [rule _ d, agree]

/-- **Proposition 12.1.** Every finite field has three-query codes of length `n = bʳ` and dimension `r² = Θ(log² n)`. -/
theorem exists_quadraticCodes (F : Type) [Field F] [Fintype F] : ∃ b > 1, HasQuadraticCodes F b := by
  by_cases two : (2 : F) = 0
  exacts [⟨_, Fintype.one_lt_card, (cubeRootRule two).hasQuadraticCodes⟩,
    ⟨_, Fintype.one_lt_card, (parallelogramRule two).hasQuadraticCodes⟩]

end ThreeQueryLCC.Constructions
