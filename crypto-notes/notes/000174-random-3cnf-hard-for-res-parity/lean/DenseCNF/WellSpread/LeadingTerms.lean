import DenseCNF.WellSpread.Paths
/-!
# Leading terms

Given a chain of spaces `F 0 ≤ F 1 ≤ ⋯ ≤ F n`, we regard a form of `F (k + 1)` as a vector modulo `F k`, and put these
quotients side by side. Forms from different steps of the chain become independent of each other. Passing to leading
terms can only lose independence, so it is enough to find independence among them.
-/
noncomputable section
namespace DenseCNF.WellSpread
open Finset
variable {E α : Type} [AddCommGroup E] [Module 𝔽₂ E] (F : ℕ → Space E) {n : ℕ}

abbrev Graded (n : ℕ) := (k : Fin n) → E ⧸ F k

/-- The leading term of a form of `F (k + 1)`. -/
def lead (k : Fin n) : E →ₗ[𝔽₂] Graded F n := LinearMap.single 𝔽₂ (fun k : Fin n => E ⧸ F k) k ∘ₗ (F k).mkQ

/-- The space of the leading terms of `Z`, which the paper writes with a bar. -/
def leading (n : ℕ) (Z : Space E) : Space (Graded F n) := univ.sup fun k : Fin n => (Z ⊓ F (k + 1)).map (lead F k)

variable [Finite E]

theorem dim_map_lead (k : Fin n) (X : Space E) : dim (X.map (lead F k)) = dimOver X (F k) := by
  rw [dim_map]
  congr 1
  ext v
  simp [lead]

/-- The steps of the chain are independent. -/
theorem dim_sup_lead (X : Fin n → Space E) (s : Finset (Fin n)) :
    dim (s.sup fun k => (X k).map (lead F k)) = ∑ k ∈ s, dim ((X k).map (lead F k)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s new ih =>
    rw [sup_insert, sum_insert new, ← ih]
    have others : (s.sup fun j => (X j).map (lead F j)) ≤ LinearMap.ker (LinearMap.proj k) :=
      Finset.sup_le fun j hj => Submodule.map_le_iff_le_comap.2 fun v _ => by
        simp [lead, (ne_of_mem_of_not_mem hj new).symm]
    refine Submodule.finrank_sup_of_disjoint (Submodule.disjoint_def.2 ?_)
    rintro _ ⟨v, -, rfl⟩ h
    simpa [lead] using others h

section
variable {F} (mono : Monotone F) (bot : F 0 = ⊥) (top : F n = ⊤)
include mono bot top

theorem dim_leading (Z : Space E) : dim (leading F n Z) = dim Z := by
  simp only [leading, dim_sup_lead, dim_map_lead]
  rw [Fin.sum_univ_eq_sum_range fun k => dimOver (Z ⊓ F (k + 1)) (F k),
    sum_range_induction _ (fun k => dim (Z ⊓ F k)) (by simp [bot]), top, inf_top_eq]
  intro k _
  rw [← dimOver_add_dim_inf (Z ⊓ F (k + 1)) (F k), inf_assoc, inf_eq_right.2 (mono k.le_succ), add_comm]

/-- Leading terms have no more rank than the forms that they come from. -/
theorem dim_leading_sup_le {v : α → E} {part : α → Fin n} (mem : ∀ e, v e ∈ F (part e + 1)) (Z : Space E)
    (S : Finset α) : dim (leading F n Z ⊔ spanOf (fun e => lead F (part e) (v e)) S) ≤ dim (Z ⊔ spanOf v S) := by
  rw [← dim_leading mono bot top (Z ⊔ spanOf v S)]
  refine dim_mono (_root_.sup_le (sup_mono_fun fun k _ => Submodule.map_mono (inf_le_inf_right _ le_sup_left)) ?_)
  refine spanOf_le.2 fun e he => (le_sup (mem_univ (part e)) : _ ≤ leading F n _) ?_
  exact ⟨v e, ⟨Submodule.mem_sup_right (mem_spanOf v he), mem e⟩, rfl⟩

end

/-! ## The chain of tight sets -/

variable {ι : Type} [DecidableEq α] [Fintype α] [DecidableEq ι] {clause : α → ι} {v : α → E} {part : α → Fin (n + 1)}
  {a : ℝ}

variable (v part) in
/-- The paper's `Vₖ`: the span of the first `k` parts, and in the end all forms. -/
def chain (k : ℕ) : Space E := if k ≤ n then spanOf v {e | part e < k} else ⊤

omit [Finite E] [DecidableEq α] in
theorem chain_mono : Monotone (chain v part) := fun j k h => by
  unfold chain
  split_ifs
  exacts [spanOf_mono (by grind), le_top, by omega, le_rfl]

/-- The forest, with each form replaced by its leading term. The parts before a given one form a tight set, so the
weights of that part still fit its rank when they are factored out. -/
def leadingForest {y : α → ℝ} {children : Finset α} (hy : Weights (fun S => dim (spanOf v S)) clause a y)
    (tight : ∀ e, Polytope.Tight (fun S => dim (spanOf v S)) y {e' | part e' < part e})
    (rooted : Rooted clause part y children) : Forest clause (fun e => lead (chain v part) (part e) (v e)) part a :=
  let g (e : α) := lead (chain v part) (part e) (v e)
  have within (S : Finset α) (k) :
      spanOf g {e ∈ S | part e = k} = (spanOf v {e ∈ S | part e = k}).map (lead (chain v part) k) := by
    rw [map_spanOf]; exact spanOf_congr fun e he => (mem_filter.1 he).2 ▸ rfl
  have dim_eq_sum (S : Finset α) : dim (spanOf g S) = ∑ k, dim (spanOf g {e ∈ S | part e = k}) := by
    rw [show spanOf g S = univ.sup fun k => spanOf g {e ∈ S | part e = k} from
      eq_of_forall_ge_iff fun _ => by simp [spanOf_le, forall_comm (α := Fin _)]]
    simp only [within, dim_sup_lead]
  have feasible (S : Finset α) (k) : ∑ e ∈ S with part e = k, y e ≤ dim (spanOf g {e ∈ S | part e = k}) := by
    obtain empty | ⟨e, he⟩ := {e ∈ S | part e = k}.eq_empty_or_nonempty
    · simp [empty]
    obtain rfl := (mem_filter.1 he).2
    have := hy.le_rank (({e' | part e' < part e} : Finset α) ∪ {e' ∈ S | part e' = part e})
    rw [sum_union (disjoint_left.2 (by grind)), tight e, spanOf_union] at this
    rw [within, dim_map_lead, cast_dimOver, chain, ite_eq_left (part e).is_le]
    exact le_sub_iff_add_le'.2 this
  { y, children, rooted, dim_eq_sum
    weights := ⟨⟨hy.nonneg, fun S => by
      rw [dim_eq_sum, Nat.cast_sum, ← sum_fiberwise S part]; exact sum_le_sum fun k _ => feasible S k⟩, hy.total⟩ }

end DenseCNF.WellSpread
