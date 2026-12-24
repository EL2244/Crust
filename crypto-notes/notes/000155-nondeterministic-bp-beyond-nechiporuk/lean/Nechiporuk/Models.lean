import Nechiporuk.Statements
import Nechiporuk.Models.LeastSizes
import Nechiporuk.Models.AlgebraicPrograms

/-!
# The relations (4.1) between the models
-/

noncomputable section

namespace Nechiporuk

open Finset

variable {ι K : Type} [Field K]

namespace ArithmeticProgram

/-- Over F₂ the weights can be forgotten, once the edges of weight zero are deleted. -/
theorem exists_parityProgram (P : ArithmeticProgram (ZMod 2) ι) :
    ∃ (G : Network ι) (hG : G.Acyclic), G.size ≤ P.size ∧ (G.toArithmetic hG (ZMod 2)).value = P.value := by
  classical
  obtain ⟨rank, increases⟩ := P.acyclic.exists_rank
  let G : Network ι :=
    { Node := P.Node, Edge := {e // P.weight e = 1}, source := P.source, sink := P.sink
      tail := (P.tail ·), head := (P.head ·), label := (P.label ·) }
  have hG : G.Acyclic := Graph.acyclic_of_rank rank fun e => increases e.1
  have sum_edges {M : Type} [AddCommMonoid M] (F : P.Edge → M) :
      ∑ e : G.Edge, F e.1 = ∑ e, if P.weight e = 1 then F e else 0 := by
    rw [← sum_filter]
    exact (sum_subtype _ (by simp) F).symm
  refine ⟨G, hG, ?_, funext fun x => ?_⟩
  · simp only [Network.size_eq_sum]
    exact (sum_edges fun e => if (P.label e).isSome then 1 else 0).trans_le (sum_le_sum fun e _ => by split_ifs <;> simp)
  · simp only [value_eq_pathSum, Graph.pathSum_eq_walkSum]
    generalize hw : (fun e => if Consistent x (P.label e) then P.weight e else 0) = w
    refine hG.walkSum_unique (P.walkSum w · P.sink) (fun u => (P.acyclic.walkSum_eq w u _).trans (congrArg _ ?_)) _
    refine (sum_congr rfl fun e _ => ?_).trans (sum_edges fun e =>
      if P.tail e = u then (if Consistent x (P.label e) then 1 else 0) * P.walkSum w (P.head e) P.sink else 0).symm
    rw [← congrFun hw e]
    obtain h | h := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (P.weight e) <;> simp [h]

/-- The edges of `n` copies of a program in series. Copy `j` leads from the junction `j + 1` to the junction `j`. -/
private abbrev SeriesEdge (P : ArithmeticProgram K ι) (n : ℕ) := Option (Fin n × (P.Edge ⊕ Bool))

/-- `n` copies of the program in series, and an edge of weight -1 that bypasses them. -/
private abbrev powerSubOne (P : ArithmeticProgram K ι) (n : ℕ) (hn : 0 < n) : ArithmeticProgram K ι where
  Node := Fin (n + 1) ⊕ Fin n × P.Node
  Edge := P.SeriesEdge n
  source := .inl (.last n)
  sink := .inl 0
  tail
    | none => .inl (.last n)
    | some (j, .inr false) => .inl j.succ
    | some (j, .inl e) => .inr (j, P.tail e)
    | some (j, .inr true) => .inr (j, P.sink)
  head
    | none => .inl 0
    | some (j, .inr false) => .inr (j, P.source)
    | some (j, .inl e) => .inr (j, P.head e)
    | some (j, .inr true) => .inl j.castSucc
  label e := e.bind fun e => e.2.elim P.label fun _ => none
  weight e := e.elim (-1) fun e => e.2.elim P.weight fun _ => 1
  acyclic := by
    obtain ⟨rank, increases⟩ := P.acyclic.exists_rank
    refine Graph.acyclic_of_rank (α := ℤ ×ₗ ℕ)
      (Sum.elim (fun j => toLex (-2 * j.1, 0)) fun v => toLex (-2 * v.1.1 - 1, rank v.2)) ?_
    rintro (_ | ⟨j, e | _ | _⟩)
    · exact Prod.Lex.left _ _ (by simp; omega)
    · exact Prod.Lex.right _ (increases e)
    · exact Prod.Lex.left _ _ (by simp; omega)
    · exact Prod.Lex.left _ _ (by simp)

theorem exists_power_sub_one (P : ArithmeticProgram K ι) {n : ℕ} (hn : 0 < n) :
    ∃ Q : ArithmeticProgram K ι, Q.size = n * P.size ∧ ∀ x, Q.value x = P.value x ^ n - 1 := by
  classical
  have sum_edges {M : Type} [AddCommMonoid M] (F : P.SeriesEdge n → M) : ∑ e, F e =
      F none + ∑ j, (∑ e, F (some (j, .inl e)) + (F (some (j, .inr true)) + F (some (j, .inr false)))) := by
    simp [Fintype.sum_option, Fintype.sum_prod_type]
  refine ⟨P.powerSubOne n hn, ?_, fun x => ?_⟩
  · simp only [Network.size_eq_sum]
    calc _ = 0 + ∑ _j : Fin n, ∑ e, if (P.label e).isSome then 1 else 0 := sum_edges _
      _ = _ := by simp
  simp only [value_eq_pathSum]
  generalize hw : (fun e => if Consistent x (P.label e) then P.weight e else 0) = w
  rw [Graph.pathSum_eq_walkSum]
  refine ((P.powerSubOne n hn).acyclic.walkSum_unique
    (Sum.elim (fun j => P.pathSum w ^ j.1 + if .last n = j then -1 else 0)
      fun v => P.walkSum w v.2 P.sink * P.pathSum w ^ v.1.1) ?_ _).trans (by simp [sub_eq_add_neg])
  have not_last (j : Fin n) : Fin.last n ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
  rintro (j | ⟨j, u⟩) <;> refine Eq.trans ?_ (congrArg _ (sum_edges _).symm)
  · induction j using Fin.cases <;> simp [hn.ne', pow_succ', Graph.pathSum_eq_walkSum, add_comm]
  · rw [Fintype.sum_eq_single j fun j' ne => by simp [ne]]
    simp [P.acyclic.walkSum_eq w u, add_mul, sum_mul, not_last, mul_assoc, add_comm, eq_comm (a := u)]
    exact hw ▸ rfl

end ArithmeticProgram

variable [Fintype ι] (f : BooleanFunction ι)

theorem AP_rat_le_NBP : AP ℚ f ≤ NBP f :=
  have ⟨G, hG, computes, size⟩ := exists_size_eq_NBP f
  size ▸ AP_le (G.toArithmetic hG ℚ) fun x => (G.value_rat_ne_zero hG x).trans (computes x)

theorem AP_two_eq_ParityBP : AP (ZMod 2) f = ParityBP f := by
  apply le_antisymm
  · obtain ⟨G, hG, computes, size⟩ := exists_size_eq_ParityBP f
    exact size ▸ AP_le (G.toArithmetic hG _) fun x => (G.value_two_ne_zero hG x).trans (computes x)
  · obtain ⟨P, computes, size⟩ := exists_size_eq_AP (ZMod 2) f
    obtain ⟨G, hG, small, value⟩ := P.exists_parityProgram
    exact size ▸ (ParityBP_le hG fun x => by rw [← G.value_two_ne_zero hG, value, computes]).trans small

/-- Over a field with `q` elements, P(x)^(q-1) - 1 is non-zero exactly if P(x) is zero. -/
theorem AP_compl_le (F : Type) [Field F] [Fintype F] : AP F fᶜ ≤ (Fintype.card F - 1) * AP F f := by
  have pos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  obtain ⟨P, computes, size⟩ := exists_size_eq_AP F f
  obtain ⟨Q, sizeQ, value⟩ := P.exists_power_sub_one pos
  rw [← size, ← sizeQ]
  refine AP_le Q fun x => Iff.trans ?_ (not_congr (computes x))
  by_cases h : P.value x = 0
  · simp [value, h, pos.ne']
  · simp [value, h, FiniteField.pow_card_sub_one_eq_one]

theorem ParityBP_compl : ParityBP fᶜ = ParityBP f := by
  have le (g : BooleanFunction ι) : ParityBP gᶜ ≤ ParityBP g := by
    simpa [AP_two_eq_ParityBP] using AP_compl_le g (ZMod 2)
  exact (le f).antisymm (by simpa using le fᶜ)

theorem relations_between_models : RelationsBetweenModels := fun _ _ f =>
  ⟨RS_le_NBP f, AP_rat_le_NBP f, AP_two_eq_ParityBP f, ParityBP_compl f, AP_compl_le f⟩

theorem least_sizes_are_attained : LeastSizesAreAttained := by
  classical
  refine fun K ι _ _ => ⟨fun f => ?_, fun f => ?_, AlgebraicProgram.exists_polynomial_eq⟩
  · exact ⟨exists_size_eq_RS f, exists_size_eq_NBP f, exists_size_eq_ParityBP f, exists_size_eq_AP K f,
      exists_size_eq_SP K f⟩
  · obtain ⟨P, h⟩ := AlgebraicProgram.exists_polynomial_eq (MvPolynomial.multilinearExtension f)
    refine ⟨P.toArithmetic, funext fun x => ?_⟩
    rw [P.value_toArithmetic, h]
    exact MvPolynomial.eval_cubePoint_multilinearExtension f x

end Nechiporuk
