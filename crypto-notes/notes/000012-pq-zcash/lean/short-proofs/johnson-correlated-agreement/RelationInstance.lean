import AcceptanceProbability
/-! The hypotheses of the soundness theorem hold together at the sizes of shape9, for a relation with no witness and for one with a witness. -/
open Finset Classical
namespace CorrAgreeCount
open LeafProofGame
abbrev F192 := GaloisField 2 192
noncomputable instance : Fintype F192 := Fintype.ofFinite _
theorem q192 : Fintype.card F192 = 2 ^ 192 := by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 192 (by norm_num)]

theorem exists_r0 : ∃ r : Pt F192 6, Indep (eqw r) := by
  let E : Finset (Cube 6 → F192) := (Fintype.piFinset fun _ => {0, 1}).erase 0
  have c : #E ≤ 2 ^ 64 := (card_erase_le).trans (by
    rw [Fintype.card_piFinset, prod_const, card_univ, card_cube]; exact Nat.pow_le_pow_left card_le_two _)
  have := union_le E (fun e (ρ : F192) => mle (kpt 6 ρ) e = 0) ((0 + 1) * 2 ^ 6) fun e he =>
    kron_roots 0 6 (fun _ => e) (fun h => (mem_erase.1 he).1 (funext (h 0))) _ fun ρ hρ => by simpa using (mem_filter.1 hρ).2
  obtain ⟨ρ, -, hρ⟩ := exists_mem_notMem_of_card_lt_card (s := {c : F192 | ∃ e ∈ E, mle (kpt 6 c) e = 0}) (t := univ)
    (lt_of_le_of_lt (by convert this) ((Nat.mul_le_mul_right _ c).trans_lt (by rw [card_univ, q192]; norm_num)))
  refine ⟨kpt 6 ρ, fun e he h => ?_⟩
  by_contra n
  exact hρ (mem_filter.2 ⟨mem_univ _, e, mem_erase.2 ⟨fun z => n fun i => congrFun z i, Fintype.mem_piFinset.2 fun i => by simpa [IsBit] using he i⟩, h⟩)

theorem exists_words : ∃ (K : Subfield F192) (β : Cube 6 → F192) (bits : F192 → Cube 6 → F192) (w : Fin 48 × Fin (2 ^ 12) → F192),
    Indep β ∧ (∀ x i, IsBit (bits x i)) ∧ (∀ x ∈ K, ∑ i, bits x i * β i = x) ∧ Function.Injective w ∧ ∀ x, w x ∈ K := by
  let E := GaloisField 2 64
  have r : Module.finrank (ZMod 2) E = 64 := GaloisField.finrank 2 (by norm_num)
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := E) (L := F192) (by rw [r, GaloisField.finrank 2 (by norm_num)]; norm_num)
  let b := (Module.finBasisOfFinrankEq (ZMod 2) E r).reindex (Fintype.equivFinOfCardEq (card_cube 6)).symm
  have := Fintype.ofFinite E
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 48 × Fin (2 ^ 12)) (β := E)
    (by rw [← Nat.card_eq_fintype_card (α := E), GaloisField.card 2 64 (by norm_num)]; simp)
  have bit : ∀ a : ZMod 2, IsBit (algebraMap (ZMod 2) F192 a) := fun a => by
    have : a = 0 ∨ a = 1 := by revert a; decide
    rcases this with rfl | rfl <;> simp [IsBit]
  refine ⟨φ.toRingHom.fieldRange, fun i => φ (b i), fun x i => algebraMap (ZMod 2) F192 (b.repr (Function.invFun φ x) i), φ ∘ w,
    fun e he h i => ?_, fun _ _ => bit _, ?_, φ.injective.comp w.injective, fun x => ⟨_, rfl⟩⟩
  · have : ∀ i, ∃ a : ZMod 2, algebraMap (ZMod 2) F192 a = e i := fun i => (he i).elim (fun z => ⟨0, by simp [z]⟩) fun z => ⟨1, by simp [z]⟩
    choose a ha using this
    have z : φ (∑ i, a i • b i) = φ 0 := by
      rw [map_zero, ← h, map_sum]; exact sum_congr rfl fun i _ => by rw [map_smul, Algebra.smul_def, ha, mul_comm]
    rw [← ha, Fintype.linearIndependent_iff.1 b.linearIndependent a (φ.injective z) i, map_zero]
  · rintro _ ⟨y, rfl⟩
    show ∑ i, algebraMap (ZMod 2) F192 (b.repr (Function.invFun φ (φ y)) i) * φ (b i) = φ y
    rw [Function.leftInverse_invFun (f := φ) φ.injective y]
    conv_rhs => rw [← b.sum_repr y, map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, Algebra.smul_def]

/-- One word must equal every public input xx j: no witness unless xx is constant. -/
theorem exists_rel (xx : Cube 3 → F192) : ∃ (R : Rel F192 (Idx 9 [4]) 6) (K : Subfield F192) (w0 : Fin 48 × Fin (2 ^ 12) → F192) (w1 : Fin 28 × Fin (2 ^ 12) → F192),
    R.Good ∧ (R.n = 62 ∧ R.nb = 11 ∧ R.h = 2 ∧ R.mm = 31 ∧ R.Ln = 2) ∧ (R.X = 19 ∧ R.Y = 14) ∧ (∀ x ∈ K, ∑ i, R.bits x i * R.β i = x) ∧
    Function.Injective w0 ∧ Function.Injective w1 ∧ (∀ x, w0 x ∈ K) ∧ ∃ r p, ∀ W, R.Valid W ↔ ∀ j, W r p = xx j := by
  obtain ⟨r0, h0⟩ := exists_r0
  obtain ⟨K, β, bits, w0, a, b, c, d, e⟩ := exists_words
  obtain ⟨node⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (62 + 2)) (β := F192) (by rw [q192]; simp)
  obtain ⟨w1⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 28 × Fin (2 ^ 12)) (β := F192) (by rw [q192]; simp)
  choose γ hγ using fun (j : ℕ) (i : Cube 6) => Finite.injective_iff_surjective.1 (frob_inj (F := F192) j) (β i)
  let pos : Cube 11 × Cube 2 ≃ Idx 9 [4] := Fintype.equivOfCardEq (by rw [c13, Fintype.card_prod, card_cube, card_cube]; rfl)
  obtain ⟨r⟩ : Nonempty (Cube 6) := Fintype.card_pos_iff.1 (by rw [card_cube]; norm_num)
  obtain ⟨p⟩ : Nonempty (Idx 9 [4]) := Fintype.card_pos_iff.1 (by rw [c13]; norm_num)
  exact ⟨⟨62, 3, 3, 2, 11, 2, 6, 31, 2, node, r0, pos, fun _ => True, 0, 0, 0, 0, 0, 0, 0, fun _ => (r, p), xx, bits, β, γ, 0⟩, K, w0, w1,
    ⟨node.injective, h0, fun _ _ _ _ => .inl rfl, fun _ _ _ _ => .inl rfl, fun _ _ _ _ => .inl rfl, b, card_cube 6, a, hγ⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, c, d, w1.injective, e, r, p, fun W =>
      ⟨fun h => h.2.2.2, fun h => ⟨fun _ _ _ _ => by simp [Rel.bc], fun _ _ => by simp [Rel.err, ip], fun _ _ => by simp [ip], h⟩⟩⟩

/-- A false statement at the sizes of the main shape: every hypothesis of sound9 holds, no table is valid,
and whatever the prover commits to with entries in the subfield K, it is accepted with probability at most 62 / 2^128. -/
theorem false_statement : ∃ (R : Rel F192 (Idx 9 [4]) 6) (K : Subfield F192) (w0 : Fin 48 × Fin (2 ^ 12) → F192) (w1 : Fin 28 × Fin (2 ^ 12) → F192),
    (R.Good ∧ (R.n = 62 ∧ R.nb = 11 ∧ R.h = 2 ∧ R.mm = 31 ∧ R.Ln = 2) ∧ (R.X = 19 ∧ R.Y = 14) ∧ (∀ x ∈ K, ∑ i, R.bits x i * R.β i = x) ∧
      Function.Injective w0 ∧ Function.Injective w1 ∧ ∀ x, w0 x ∈ K) ∧ (∀ W, ¬ R.Valid W) ∧
    ∀ pad pad8 u uG, (∀ r x, u r x ∈ K) → val (iopZK (rs 9 512 (par9 w0 w1)) [4] R pad pad8 u uG) ≤ 62 / 2 ^ 128 := by
  obtain ⟨R, K, w0, w1, g, s, t, hK, h0, h1, hw, r, p, v⟩ := exists_rel fun j => if j.1 then 1 else 0
  have no : ∀ W, ¬ R.Valid W := fun W h => by
    have a := (v W).1 h (true, true, true, ())
    have b := (v W).1 h (false, true, true, ())
    simp [a] at b
  exact ⟨R, K, w0, w1, ⟨g, s, t, hK, h0, h1, hw⟩, no, fun pad pad8 u uG hu => sound9 q192 w0 w1 h0 h1 R g s t K hK hw pad pad8 u uG hu fun W _ _ => no W⟩
#print axioms exists_rel
#print axioms false_statement
end CorrAgreeCount
