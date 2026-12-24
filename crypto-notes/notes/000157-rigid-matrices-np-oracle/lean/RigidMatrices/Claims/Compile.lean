import RigidMatrices.Claims.Terms

/-!
# From terms to a program

A run of the program gives values only to the terms that it computes. The others are given any possible values.
-/

noncomputable section

namespace RigidMatrices.Claims.Term

open Finset

variable {K α : Type} [Field K] {φ : Format} {N n b : ℕ} {T : Tables K φ N n} {val : Term φ α → Square N (Fin n → K)}
  {x : α → Square N (Fin n → K)} {t : Term φ α}

/-- Every matrix has a lift. -/
theorem exists_lift (lifts : T.Lifts) (H : Square N (Fin n → K)) : ∃ z, T.Member .product z ∧ z 0 = H := by
  choose f word leading using lifts.lift_product
  exact ⟨fun k => .of fun u v => f (H u v) k, fun u v => word _, Matrix.ext fun u v => leading _⟩

open Classical in
/-- The valuation with the inputs `x` that follows `val` wherever it may. -/
def repair (lifts : T.Lifts) (b : ℕ) (x : α → Square N (Fin n → K)) (val : Term φ α → Square N (Fin n → K)) :
    Term φ α → Square N (Fin n → K)
  | input a => x a
  | zero => 0
  | add s t => repair lifts b x val s + repair lifts b x val t
  | neg t => -repair lifts b x val t
  | left c t => T.const c * repair lifts b x val t
  | right t c => repair lifts b x val t * T.const c
  | mul s t => if RankAtPlaces b (val (mul s t) - repair lifts b x val s * repair lifts b x val t) then val (mul s t)
      else repair lifts b x val s * repair lifts b x val t
  | lift t k => if (T.Member .product fun k => val (lift t k)) ∧ val (lift t 0) = repair lifts b x val t
      then val (lift t k) else (exists_lift lifts (repair lifts b x val t)).choose k

theorem obeys_repair (lifts : T.Lifts) (t : Term φ α) : t.Obeys T b (repair lifts b x val) := by
  cases t with
  | input => trivial
  | mul s t =>
    rw [Obeys, repair]
    split_ifs with h
    · exact h
    · exact fun P => by rw [sub_self]; exact Matrix.rank_zero.trans_le b.zero_le
  | lift t k =>
    by_cases h : (T.Member .product fun k => val (lift t k)) ∧ val (lift t 0) = repair lifts b x val t
    · simpa only [Obeys, repair, ite_eq_left h] using h
    · simpa only [Obeys, repair, ite_eq_right h] using (exists_lift lifts (repair lifts b x val t)).choose_spec
  | _ => rfl

/-- A term keeps its value if all its parts obey and its inputs are right. -/
theorem repair_eq (lifts : T.Lifts) (h : ∀ s ∈ t.parts, s.Obeys T b val ∧ ∀ a, s = input a → val s = x a) :
    repair lifts b x val t = val t := by
  induction t with
  | input a => exact ((h _ (mem_parts _)).2 a rfl).symm
  | zero => exact Eq.symm (h _ (mem_parts _)).1
  | add s t ihs iht =>
    rw [repair, ihs fun u hu => h u (by simp [parts, hu]), iht fun u hu => h u (by simp [parts, hu])]
    exact Eq.symm (h _ (mem_parts _)).1
  | mul s t ihs iht =>
    rw [repair, ihs fun u hu => h u (by simp [parts, hu]), iht fun u hu => h u (by simp [parts, hu])]
    exact ite_eq_left (h _ (mem_parts _)).1
  | neg t ih | left _ t ih | right t _ ih =>
    rw [repair, ih fun u hu => h u (by simp [parts, hu])]
    exact Eq.symm (h _ (mem_parts _)).1
  | lift t _ ih =>
    obtain ⟨member, leading⟩ := (h _ (mem_parts _)).1
    exact ite_eq_left ⟨member, leading.trans (ih fun u hu => h u (by simp [parts, hu])).symm⟩

/-- **Finitely many terms are computed by a program.** -/
theorem exists_program {ι : Type} [Fintype ι] (default : α) (term : ι → Term φ α) :
    ∃ (R : ℕ) (source : Fin R → α) (program : List (Instruction φ (Fin R))) (result : ι → Fin R),
      ∀ {N n} {T : Tables K φ N n} {b x y}, T.Lifts → Runs T b (x ∘ source) program y →
        ∃ val : Term φ α → _, (∀ t : Term φ α, t.Obeys T b val) ∧ (∀ a, val (input a) = x a) ∧
          ∀ i, y (result i) = val (term i) := by
  classical
  -- There is a register for each part of each term.
  let E := insert zero (univ.biUnion fun i => (term i).parts)
  have inside (i) : (term i).parts ⊆ E := fun s hs => mem_insert_of_mem (mem_biUnion.2 ⟨i, mem_univ i, hs⟩)
  let label (v : Fin (Fintype.card E)) : Term φ α := ((Fintype.equivFin E).symm v).1
  let register (t : Term φ α) := Fintype.equivFin E (if h : t ∈ E then ⟨t, h⟩ else ⟨zero, mem_insert_self ..⟩)
  have inverse (t) (h : t ∈ E) : label (register t) = t := by
    simp only [label, register, dite_eq_left h, Equiv.symm_apply_apply]
  obtain ⟨program, correct⟩ := exists_instructions (K := K) inverse E fun t ht => by
    obtain rfl | ht := mem_insert.1 ht
    · exact singleton_subset_iff.2 (mem_insert_self ..)
    · obtain ⟨i, -, ht⟩ := mem_biUnion.1 ht
      exact (parts_subset ht).trans (inside i)
  let source : Term φ α → α
    | input a => a
    | _ => default
  refine ⟨_, source ∘ label, program, register ∘ term, fun {N n T b x y} lifts runs =>
    ⟨repair lifts b x (y ∘ register), obeys_repair lifts, fun _ => rfl,
      fun i => (repair_eq (val := y ∘ register) lifts ?_).symm⟩⟩
  refine fun s hs => ⟨(correct runs).1 s (inside i hs), ?_⟩
  rintro a rfl
  refine ((correct runs).2 a (inside i hs)).trans ?_
  simp only [Function.comp, inverse _ (inside i hs), source]

end RigidMatrices.Claims.Term
