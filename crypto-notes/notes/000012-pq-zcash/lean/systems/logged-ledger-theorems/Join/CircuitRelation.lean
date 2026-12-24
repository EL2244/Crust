import Join.CircuitToLayout
/-! Rows hold iff c = P(k) + M F(z), for the maps P, F that the two blocks of the circuit compute. Any such circuit. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof.Circ
variable {E L V Gc : Type} {m : ℕ} [Field E] [Field L] [Algebra E L] [Fintype V] [Fintype Gc] (Z : Circ E L V Gc m)
/-- A block of wires, closed under reading, whose free wires are the key. -/
structure Block (K O : Type) where
  A : Finset V
  key : K ↪ V
  closed : ∀ u, Z.out u ∈ A → ∀ a, Z.xa u a ≠ 0 → a ∈ A
  free : ∀ a, a ∈ Set.range key ↔ a ∈ A ∧ a ∉ Set.range Z.out
  o0 : O → L
  oa : O → V → L
variable {Z} {K K' O : Type} [Fintype O]
def Block.form {O : Type} (b : Z.Block K O) (v : V → E) (i : O) : L := b.o0 i + ∑ a ∈ b.A, v a • b.oa i a
/-- The map that the block computes from its key. -/
noncomputable def Block.fn {O : Type} (b : Z.Block K O) (k : K → E) : O → L := b.form (Z.ev (Function.extend b.key k 0))
variable {rk : Gc → ℕ} (o : Z.Ord rk)
include o
theorem Block.form_eq {O : Type} (b : Z.Block K O) {v : V → E} (g : ∀ u, Z.Gate v u) : b.form v = b.fn (v ∘ b.key) :=
  funext fun i => congrArg (b.o0 i + ·) (sum_congr rfl fun a ha => by
    rw [block o (A := b.A) b.closed g (ev_spec o (Function.extend b.key (v ∘ b.key) 0)).2 (fun c hc h => by
      obtain ⟨j, rfl⟩ := (b.free c).2 ⟨hc, h⟩
      rw [(ev_spec o _).1 _ h, b.key.injective.extend_apply]; rfl) a ha])
/- The blocks, so P and F, hang on the gates of Z alone; the claims c0, ca vary with M and c. -/
variable (P : Z.Block K (Fin m)) (F : Z.Block K' O) (M : (O → L) → Fin m → L) (c : Fin m → L) {c0 : Fin m → L}
  {ca : Fin m → V → L} (cl : ∀ v i, c0 i + ∑ a, v a • ca i a = P.form v i + M (F.form v) i - c i)
include cl
theorem rows_imply {v : V → E} (h : Holds { Z with c0 := c0, ca := ca } v) : c = P.fn (v ∘ P.key) + M (F.fn (v ∘ F.key)) := by
  rw [← P.form_eq o h.1, ← F.form_eq o h.1]
  exact funext fun i => (sub_eq_zero.1 ((cl v i).symm.trans (h.2 i))).symm
theorem rows_of (dj : Disjoint P.A F.A) (k : K → E) (z : K' → E) (h : c = P.fn k + M (F.fn z)) :
    ∃ v, Holds { Z with c0 := c0, ca := ca } v ∧ v ∘ P.key = k ∧ v ∘ F.key = z := by
  obtain ⟨fr, g⟩ := ev_spec o (Function.extend P.key k (Function.extend F.key z 0))
  have e1 : Z.ev _ ∘ P.key = k := funext fun j => (fr _ ((P.free _).1 ⟨j, rfl⟩).2).trans (P.key.injective.extend_apply _ _ j)
  have e2 : Z.ev _ ∘ F.key = z := funext fun j => (fr _ ((F.free _).1 ⟨j, rfl⟩).2).trans
    ((Function.extend_apply' _ _ _ fun r => disjoint_left.1 dj ((P.free _).1 r).1 ((F.free _).1 ⟨j, rfl⟩).1).trans
      (F.key.injective.extend_apply _ _ j))
  exact ⟨_, ⟨g, fun i => (cl _ i).trans (by rw [P.form_eq o g, F.form_eq o g, e1, e2, h, Pi.add_apply, sub_self])⟩, e1, e2⟩
omit o cl in
/-- For a matrix μ over L such claims exist. -/
theorem claims_exist (μ : Fin m → O → L) : ∃ (c0 : Fin m → L) (ca : Fin m → V → L), ∀ (v : V → E) i,
    c0 i + ∑ a, v a • ca i a = P.form v i + ∑ j, μ i j * F.form v j - c i := by
  refine ⟨fun i => P.o0 i + ∑ j, μ i j * F.o0 j - c i, fun i a => (if a ∈ P.A then P.oa i a else 0) +
    ∑ j, μ i j * if a ∈ F.A then F.oa j a else 0, fun v i => ?_⟩
  simp only [Block.form, smul_add, smul_sum, sum_add_distrib, mul_add, mul_sum, smul_ite, smul_zero, mul_ite, mul_zero,
    sum_ite_mem, univ_inter, mul_smul_comm]
  rw [sum_comm]
  simp only [sum_ite_mem, univ_inter]
  ring
end LoggedLedger.ApprovalProof.Circ
