import Join.JointInhabited
/-! The premises of completeness and hiding for the laid approval proof hold together at the plain row. -/
open Finset Polynomial Classical Module
namespace LoggedLedger.ApprovalProof
open ClaimLayer

/-- A family of layouts at rowP (2,112 gates, 7 claims, 32 cells a row, 37 opened columns), one for each matrix μ and port c, of a toy
circuit that is not AES. Each is OK and has coins; every pair of keys gives wires in the relation of its port, with an honest tape, and wires
fix the port. The cells, the mask polynomial, the degree and any draw of columns meet the other premises of Lay.hides, Lay.complete and Plan.hides. -/
theorem laid_met : ∃ (E B L : Type) (_ : Field E) (_ : Field B) (_ : Field L) (_ : Algebra (ZMod 2) B)
    (_ : Algebra (ZMod 2) L) (_ : Algebra B L) (_ : IsScalarTower (ZMod 2) B L) (_ : Algebra E B) (_ : Algebra E L)
    (_ : CharP B 2) (_ : Fintype E) (_ : Fintype B) (_ : Fintype L)
    (p : Plan E B L (Fin 2112) Empty (Fin 1088) Empty (Fin 3 → ZMod 2) rowP)
    (Z : Circ E L (Fin 1088 × Bool) (Fin 2112) 7) (P : Z.Block (Fin 32) (Fin 7)) (F : Z.Block (Fin 32) (Fin 3))
    (Yf : (Fin 7 → Fin 3 → L) → (Fin 7 → L) → p.LayT 7),
    p.Lays Yf (Circ.link P F id id) ∧ 0 < rowP.l ∧
    (∀ μ c, (p.lay Yf μ c).OK ∧ Nonempty (∀ σ, (p.lay Yf μ c).gates.Rs σ)) ∧
    (∀ μ k z, ∃ v, (Circ.link P F id id μ (P.fn k + full μ (F.fn z))).Holds v ∧ v ∘ P.key = k ∧ v ∘ F.key = z ∧
      ∀ sp, ∃ hw : (p.lay Yf μ (P.fn k + full μ (F.fn z))).Rel (p.pack v sp),
        (Tapes (H := Fin rowP.η) (U := Fin 8) (Lay.inner _) p.x (nov B (2 ^ p.ka)) rowP.d (Lay.fill (p.ok Yf _ _) hw)).Nonempty) ∧
    (∀ μ c c' w, (p.lay Yf μ c).Rel w → (p.lay Yf μ c').Rel w → c = c') ∧
    Function.Injective p.x ∧ (nov B (2 ^ p.ka)).natDegree = Fintype.card (Fin (2 ^ p.ka)) ∧ nov B (2 ^ p.ka) ≠ 0 ∧
    ∀ ω, let T := opened p.pt (p.draw 4096 ω);
      #T = 37 ∧ (∀ i, p.x i ∉ T) ∧ rowP.d + 1 = Fintype.card (Fin (2 ^ p.ka)) + #T := by
  obtain ⟨E, B, L, _, _, _, _, _, _, _, _, _, _, _, _, _, _, p, Z, P, F, -, o, -, dj, -⟩ := joint_inhabited std_rows.2
  have lays : p.Lays (p.pick (Circ.link P F id id)) (Circ.link P F id id) := fun μ c => (p.ex _).choose_spec
  refine ⟨E, B, L, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, p, Z, P, F, _, lays, by decide,
    fun μ c => ⟨p.ok _ μ c, ⟨by exact adj p.tag p.cs p.sec p.hs p.ω p.hω 0⟩⟩, fun μ k z => ?_, fun μ c c' w h h' => ?_,
    p.x.injective, p.M_deg, (nov_monic _).1.ne_zero, fun ω => ⟨opened_card _ _, fun i => opened_off p.pt _ (p.off_cells i), ?_⟩⟩
  · obtain ⟨v, hv, a, b⟩ := (Circ.link_iff o P F id id μ (P.fn k + full μ (F.fn z))).2 dj k z rfl
    exact ⟨v, hv, a, b, fun sp => ⟨p.laid lays hv sp, (p.hides 4096 lays hv (by decide) (TapeTheorems.Law.uniform _) 0 0
      (by exact adj p.tag p.cs p.sec p.hs p.ω p.hω 0) 0 (Classical.arbitrary _) 0).choose sp⟩⟩
  · exact ((Circ.link_iff o P F id id μ c).1 _ ((lays μ c w).1 h)).trans ((Circ.link_iff o P F id id μ c').1 _ ((lays μ c' w).1 h')).symm
  · rw [opened_card]; exact p.deg_eq (by decide)
end LoggedLedger.ApprovalProof
#print axioms LoggedLedger.ApprovalProof.laid_met
