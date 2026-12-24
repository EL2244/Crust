import OneWayToHiding.Circuits.Gates

/-! # Layers of queries

A layer does not change whether it is crucial, and where it is not crucial it does not depend on the oracle's values on `S`.
This is equation (12.1) of the paper. -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum Function
variable {a b : ℕ} {Q ι : Type}

/-- The queries of `L` act on disjoint registers. -/
abbrev IsLayer (L : List (Fin a ⊕ Fin b ↪ Q)) : Prop := L.Pairwise fun v w => ∀ i j, v i ≠ w j

/-- Some query of `L` has its input in `S`. -/
def Crucial (S : Set (Bits a)) (L : List (Fin a ⊕ Fin b ↪ Q)) (z : Q → Bool) : Prop := ∃ w ∈ L, input w z ∈ S

/-! ## Taking a circuit apart -/

namespace Circuit.HasQueryDepth
variable {C : Circuit a b Q} {d : ℕ}

theorem queries_eq_zero (h : C.HasQueryDepth d) (hd : d = 0) : C.queries = 0 := by
  induction h with
  | gates h => exact h
  | layer => omega
  | append _ _ ih ih' => rw [queries_append, ih (by omega), ih' (by omega)]

/-- The last layer, and the gates after it. -/
theorem last {e : ℕ} (h : C.HasQueryDepth e) (he : e = d + 1) :
    ∃ C' L G, HasQueryDepth C' d ∧ IsLayer L ∧ Circuit.queries G = 0 ∧ C = C' ++ L.map .query ++ G := by
  induction h generalizing d with
  | gates => omega
  | layer hL => exact ⟨[], _, [], (by omega : 0 = d) ▸ .gates rfl, hL, rfl, by simp⟩
  | @append C₁ C₂ d₁ d₂ h₁ h₂ ih₁ ih₂ =>
    rcases d₂ with _ | d₂
    · obtain ⟨C', L, G, hC, hL, hG, rfl⟩ := ih₁ (d := d) (by omega)
      exact ⟨C', L, G ++ C₂, hC, hL, by simp [hG, h₂.queries_eq_zero rfl], by simp⟩
    · obtain ⟨C', L, G, hC, hL, hG, rfl⟩ := ih₂ rfl
      exact ⟨C₁ ++ C', L, G, (by omega : d₁ + d₂ = d) ▸ h₁.append hC, hL, hG, by simp⟩

end Circuit.HasQueryDepth

/-! ## What a layer does -/

theorem one_sub_proj [DecidableEq ι] [Fintype ι] (E : ι → Prop) : 1 - proj E = proj fun i => ¬E i :=
  sub_eq_of_eq_add' (proj_add_proj_not E).symm

theorem proj_mulVec_ket [DecidableEq ι] [Fintype ι] (E : ι → Prop) (i : ι) [Decidable (E i)] :
    proj E *ᵥ ket i = if E i then ket i else 0 := by
  classical
  ext j
  rw [proj_mulVec]
  by_cases h : j = i <;> by_cases hi : E i <;> simp [h, hi, ket_apply]

/-- A map of the basis commutes with the projector on an event that it preserves. -/
theorem basisMap_mul_proj [DecidableEq ι] [Fintype ι] {f : ι → ι} {E : ι → Prop} (h : ∀ i, E (f i) ↔ E i) :
    basisMap f * proj E = proj E * basisMap f := ext_ket fun i => by
  classical
  simp only [← mulVec_mulVec, basisMap_mulVec_ket, proj_mulVec_ket, h]
  split_ifs
  · exact basisMap_mulVec_ket ..
  · exact mulVec_zero _

theorem input_answer_of_disjoint {v w : Fin a ⊕ Fin b ↪ Q} (h : ∀ i j, v i ≠ w j) (O : Oracle a b) (z : Q → Bool) :
    input w (answer v O z) = input w z := funext fun _ => answer_of_ne v O z fun _ => h _ _

/-- The queries of a layer leave one another's inputs alone. -/
theorem IsLayer.crucial_answer {L : List (Fin a ⊕ Fin b ↪ Q)} (hL : IsLayer L) {v} (hv : v ∈ L) (S : Set (Bits a))
    (O : Oracle a b) (z : Q → Bool) : Crucial S L (answer v O z) ↔ Crucial S L z := by
  suffices h : ∀ w ∈ L, input w (answer v O z) = input w z from exists_congr fun w => and_congr_right fun hw => by rw [h w hw]
  exact List.Pairwise.forall_of_forall_of_flip (R := fun v w => input w (answer v O z) = input w z)
    (fun w _ => input_answer w O z) (hL.imp (input_answer_of_disjoint · O z))
    (hL.imp fun h => input_answer_of_disjoint (fun i j => (h j i).symm) O z) hv

variable [Fintype Q] [DecidableEq Q] {L : List (Fin a ⊕ Fin b ↪ Q)} {S : Set (Bits a)} {O O' side : Oracle a b}

theorem Circuit.op_of_no_queries {C : Circuit a b Q} (h : C.queries = 0) (O O' side : Oracle a b) :
    C.op O side = C.op O' side := by
  induction C with
  | nil => rfl
  | cons o C ih => cases o <;> simp_all [op_cons, Operation.op, Operation.queries]

/-- Queries commute with the projector on an event that each of them preserves. -/
theorem queries_mul_proj {E : (Q → Bool) → Prop} (h : ∀ v ∈ L, ∀ z, E (answer v O z) ↔ E z) :
    Circuit.op O side (L.map .query) * proj E = proj E * Circuit.op O side (L.map .query) := by
  induction L with
  | nil => simp
  | cons v L ih =>
    rw [List.map_cons, Circuit.op_cons, Operation.op_query, Matrix.mul_assoc, basisMap_mul_proj (h v (.head _)),
      ← Matrix.mul_assoc, ih fun w hw => h w (.tail _ hw), Matrix.mul_assoc]

theorem IsLayer.commute (hL : IsLayer L) (S : Set (Bits a)) (O side : Oracle a b) :
    Circuit.op O side (L.map .query) * proj (Crucial S L) = proj (Crucial S L) * Circuit.op O side (L.map .query) :=
  queries_mul_proj fun _ hv => hL.crucial_answer hv S O

/-- **Equation (12.1).** -/
theorem IsLayer.agree (hL : IsLayer L) (h : ∀ x, x ∉ S → O' x = O x) (side : Oracle a b) :
    Circuit.op O' side (L.map .query) * (1 - proj (Crucial S L)) =
      Circuit.op O side (L.map .query) * (1 - proj (Crucial S L)) := by
  rw [one_sub_proj]
  set quiet := proj fun z => ¬Crucial S L z with hquiet
  suffices all : ∀ K : List _, K ⊆ L → Circuit.op O' side (K.map .query) * quiet = Circuit.op O side (K.map .query) * quiet from
    all L fun _ => id
  intro K sub
  induction K with
  | nil => rfl
  | cons v K ih =>
    obtain ⟨hv, hK⟩ := List.cons_subset.1 sub
    have comm : basisMap (answer v O) * quiet = quiet * basisMap (answer v O) :=
      basisMap_mul_proj fun z => (hL.crucial_answer hv S O z).not
    have same : basisMap (answer v O') * quiet = basisMap (answer v O) * quiet := ext_ket fun z => by
      classical
      simp only [hquiet, ← mulVec_mulVec, proj_mulVec_ket]
      by_cases hz : Crucial S L z
      · simp only [hz, not_true, ite_false, mulVec_zero]
      · simp only [ite_eq_left hz, basisMap_mulVec_ket, answer_congr v O' z (h _ fun mem => hz ⟨v, hv, mem⟩)]
    simp only [List.map_cons, Circuit.op_cons, Operation.op_query, Matrix.mul_assoc, same, comm]
    simp only [← Matrix.mul_assoc, ih hK]

end OneWayToHiding
