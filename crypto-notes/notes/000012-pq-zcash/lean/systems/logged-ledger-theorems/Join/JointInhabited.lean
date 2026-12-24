import Join.JointObject
/-! The premises of the joint object hold together at the sizes of the rows: fields, a plan for 2,112 gates with nothing spare,
and two-part circuits (any forms that read their own part, in any order) with keys of 32 bytes. -/
open Finset Polynomial Classical Module
namespace LoggedLedger.ApprovalProof

/-- Wires split into gates and two keys; side tells the part. Forms that stay in their part give the two blocks. -/
theorem Circ.blocks {E L V Gc K K' O O' : Type} {m : ℕ} [Field E] [Field L] [Algebra E L] [Fintype V] [Fintype Gc]
    (Z : Circ E L V Gc m) (e : Gc ⊕ K ⊕ K' ≃ V) (ho : ∀ u, Z.out u = e (.inl u)) (side : V → Bool)
    (hk : ∀ k, side (e (.inr (.inl k))) = true) (hz : ∀ z, side (e (.inr (.inr z))) = false)
    (cl : ∀ u a, Z.xa u a ≠ 0 → side a = side (Z.out u)) (p0 pa f0 fa) :
    ∃ (P : Z.Block K O) (F : Z.Block K' O'), Disjoint P.A F.A ∧ P.A = univ.filter (side · = true) ∧
      F.A = univ.filter (side · = false) ∧
      (P.o0, P.oa, F.o0, F.oa) = (p0, pa, f0, fa) := by
  refine ⟨⟨{a | side a = true}, (Function.Embedding.inl.trans .inr).trans e.toEmbedding,
    fun u h a n => by simpa [cl u a n] using h, fun a => ?_, p0, pa⟩,
    ⟨{a | side a = false}, (Function.Embedding.inr.trans .inr).trans e.toEmbedding,
    fun u h a n => by simpa [cl u a n] using h, fun a => ?_, f0, fa⟩, disjoint_left.2 fun a => by simp, rfl, rfl, rfl⟩ <;>
  obtain ⟨u | k | z, rfl⟩ := e.surjective a <;> simp [ho, hk, hz]

theorem joint_inhabited {r : Row} (hr : r.Std) : ∃ (E B L : Type) (_ : Field E) (_ : Field B) (_ : Field L) (_ : Algebra (ZMod 2) B)
    (_ : Algebra (ZMod 2) L) (_ : Algebra B L) (_ : IsScalarTower (ZMod 2) B L) (_ : Algebra E B) (_ : Algebra E L)
    (_ : IsScalarTower E B L) (_ : CharP B 2) (_ : Fintype E) (_ : Fintype B) (_ : Fintype L)
    (p : Plan E B L (Fin 2112) Empty (Fin 1088) Empty (Fin 3 → ZMod 2) r)
    (Z : Circ E L (Fin 1088 × Bool) (Fin 2112) 7) (P : Z.Block (Fin 32) (Fin 7)) (F : Z.Block (Fin 32) (Fin 3)),
    (p.nb, p.nr, p.w) = (67, 135, 151) ∧ Z.Ord Fin.val ∧ (∀ u u', u' < u → (u'.1 < 669 ↔ u.1 < 669) → Z.xa u (Z.out u') = 1) ∧
      Disjoint P.A F.A ∧ Fintype.card (Fin 32 → E) = 2 ^ 256 := by
  obtain ⟨E, B, L, _, _, _, _, _, _, _, _, -, _, _, _, hE, hB, hL⟩ := tower
  let _ : Algebra E L := ((algebraMap B L).comp (algebraMap E B)).toAlgebra
  have : IsScalarTower E B L := .of_algebraMap_eq fun _ => rfl
  have : CharP B 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) B).injective 2
  obtain ⟨p, hp⟩ := plan_row (Gc := Fin 2112) (Gs := Empty) (Cs := Fin 1088) (Sp := Empty) (nb := 67) (nr := 135) hr hE hB hL
    (by omega) (by simp) (by simp)
  have e : Fin 2112 ⊕ Fin 32 ⊕ Fin 32 ≃ Fin 1088 × Bool := Fintype.equivOfCardEq (by simp)
  let sd : Fin 2112 ⊕ Fin 32 ⊕ Fin 32 → Bool := Sum.elim (fun u => decide (669 ≤ u.1)) Sum.isLeft
  let Z : Circ E L (Fin 1088 × Bool) (Fin 2112) 7 := ⟨⟨fun u => e (.inl u), fun _ _ h => by simpa using h⟩, 0,
    fun u a => if sd (e.symm a) = sd (.inl u) ∧ ∀ u', e.symm a = .inl u' → u' < u then 1 else 0, .refl _, 0, 0⟩
  obtain ⟨P, F, dj, -⟩ := Z.blocks (O := Fin 7) (O' := Fin 3) e (fun _ => rfl) (fun a => sd (e.symm a)) (by simp [sd])
    (by simp [sd]) (fun u a h => (ite_ne_right_iff.1 h).1.1.trans (congrArg sd (e.symm_apply_apply _).symm)) 0 1 0 1
  have ord : Z.Ord Fin.val := fun u u' h => (ite_ne_right_iff.1 h).1.2 u' (e.symm_apply_apply _)
  simp only [Prod.mk.injEq] at hp
  refine ⟨E, B, L, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, p, Z, P, F, by simp [hp],
    ord, fun u u' lt h => ?_, dj, by simp [hE]⟩
  refine ite_eq_left ((show e.symm (Z.out u') = .inl u' from e.symm_apply_apply _).symm ▸ ⟨decide_eq_decide.2 (by omega),
    fun v w => Sum.inl.inj w ▸ lt⟩)
end LoggedLedger.ApprovalProof
