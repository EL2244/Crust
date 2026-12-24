import Proof.StepInterfaces
/-! Shares of the game: finite, monotone, subadditive; the compression of a cipher. -/
open Classical
namespace ReadStatement
open TowerProofs
instance : Finite W := .of_equiv _ eW.symm
theorem finite : Finite (Ciph × W) := inferInstance
theorem card_W : Nat.card W = 2 ^ 256 := by rw [Nat.card_congr eW, Nat.card_eq_fintype_card, BlakeCipher.card_D]
variable {B B' : List ByteArray → W → Ciph → Set Call → Prop} {u v u' v' : ℝ}
theorem card_or {α : Type} [Finite α] {p q r : α → Prop} (h : ∀ x, p x → q x ∨ r x) : (Nat.card {x // p x} : ℝ) ≤ Nat.card {x // q x} + Nat.card {x // r x} := by
  rw [← Nat.cast_add, Nat.cast_le]; exact (Set.ncard_le_ncard (s := {x | p x}) (t := {x | q x} ∪ {x | r x}) h).trans (Set.ncard_union_le ..)
theorem GameShares.card_subtype_mono {α : Type} [Finite α] {p q : α → Prop} (h : ∀ x, p x → q x) : Nat.card {x // p x} ≤ Nat.card {x // q x} := Set.ncard_le_ncard (s := {x | p x}) (t := {x | q x}) h
theorem Le.mono (h : Le B u v) (i : ∀ fl κ E C, B' fl κ E C → B fl κ E C) (a : u ≤ u') (b : v ≤ v') : Le B' u' v' := fun P Q q =>
  le_trans (Nat.cast_le.2 (GameShares.card_subtype_mono fun _ h => h.imp fun _ => .imp_right (i _ _ _ _))) ((h P Q q).trans (by gcongr))
theorem Le.or (h : Le B u v) (k : Le B' u' v') : Le (fun fl κ E C => B fl κ E C ∨ B' fl κ E C) (u + u') (v + v') := fun P Q q =>
  le_trans (card_or fun _ h => h.elim fun o m => m.2.imp (⟨o, m.1, ·⟩) (⟨o, m.1, ·⟩)) ((add_le_add (h P Q q) (k P Q q)).trans_eq (by ring))
variable {X : Type} (ω : Ci ((Rows.D × Rows.D) ⊕ X) Rows.Out)
theorem res_st (u : Call) : eO (res ω (u.p, u.q) u.st) = ω (.inl ((zc u).m0, (zc u).m1)) ⟨(zc u).cv, (zc u).ct⟩ := rfl
theorem cmp_res (u : Call) : eO (cmp (res ω ·) u) = BlakeCipher.outp (zc u).cv (ω (.inl ((zc u).m0, (zc u).m1)) ⟨(zc u).cv, (zc u).ct⟩) := rfl
theorem cf_res (ω : RecursiveGate.CipherLift.bun.ideal.Ω) : cf (cmp (res ω ·)) = RecursiveGate.CipherLift.cf ω := rfl
theorem zc_one : Function.Injective zc := Function.LeftInverse.injective (g := fun z => ⟨⟨z.ct.c⟩, ⟨z.ct.d⟩, eW.symm z.cv, eW.symm z.m0, eW.symm z.m1⟩) fun _ => rfl
end ReadStatement
