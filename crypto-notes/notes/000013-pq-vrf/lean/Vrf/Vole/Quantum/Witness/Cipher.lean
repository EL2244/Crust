import Vrf.Vole.Quantum.Witness.Forms
/-! # Leaves from a cipher: the premises hold together -/
noncomputable section
namespace Vrf.Vole.QWitness
open Classical Common Gadget Fintype Select Vrf.Math Toy

abbrev Blk := Bits (Fin 128)
abbrev Sc : Shape := G.whole Empty Empty Blk (Blk × Blk) 0 4
@[reducible] def Rc : Rel K (Empty ⊕ Empty) Empty := plain (St := K) (NQ := Unit) (NH := Unit) (fun s _ _ => s) fun _ _ _ => 0
@[reducible] def zc : Sizes := ⟨Bits (Fin 96), Bits (Fin 96), Long, Unit, 1, 1, 1, false, true⟩
abbrev Pos := zc.Salt × Σ i, Idx (Sc.n i)
abbrev Call := (Unit × Blk) × Bool × Blk
/-- The opening lists all seeds. -/
def flat {Z : Type} (V : Z → Type) : Trees Sc V zc.Salt :=
  ⟨Sc.Leaves Blk, Sc.Leaves Blk, fun _ a _ => pure a, fun _ a _ _ => pure (some a), fun _ _ o => pure (some o)⟩
def leaf (b : Pos ⊕ Pos ↪ Blk) (σ : zc.Salt) (i) (j : Idx (Sc.n i)) (s : Blk) : Prog Call (fun _ => Blk) (Sc.Tape i) := do
  pure ((← call (((), s), true, b (.inl (σ, ⟨i, j⟩))), ← call (((), s), true, b (.inr (σ, ⟨i, j⟩)))), 0, 0)
theorem card_pos' : card Pos ≤ 2 ^ 102 := by simp [ZMod.card]
theorem card_room (i : Fintype Pos) (j : Fintype Blk) : @card Pos i ≤ @card Blk j ^ 2 := by
  have a : @card Pos i ≤ 2 ^ 102 := Subsingleton.elim i _ ▸ card_pos'
  have b : @card Blk j = 2 ^ 128 := Subsingleton.elim j _ ▸ Real.card_bits 128
  generalize @card Blk j = n at b
  subst b; exact a.trans (by norm_num)
/-- Distinct blocks exist for all positions under 96-bit salts, and all premises of CipherLeaves hold, with ε_leaf = 2^-128. -/
theorem cipherTree : ∃ b : Pos ⊕ Pos ↪ Blk, (ciphered (X := zc.space Sc Unit Unit (Sc.Leaves Blk)) (flat _) (.refl _) (leaf b)
      (Vole.digests Rc _) (.bare (.refl _)) .fresh).QSound (Core.beside (Core.idealCipher (Unit × Blk) Blk) (.random Pt.law)) (Rc.flatDoom rfl 0)
      fun q d h => let W := Core.work q d (h + (136 : ℕ) + nv Sc Rc)
        W * ((1 : ℕ) / card Blk) + chainBound W (roundErr Sc zc (2 ^ 32 : ℕ) 0) (2 ^ 256) 4 := by
  obtain ⟨b⟩ : Nonempty (Pos ⊕ Pos ↪ Blk) := Function.Embedding.nonempty_of_card_le (by simp [ZMod.card])
  refine ⟨b, ?_⟩
  refine Ops.QSound.mono ((cipherLeaves Sc Rc zc Unit Unit (Sc.Leaves Blk) Unit (Unit × Blk) Blk (flat _) (.refl _) (leaf b) (.bare (.refl _)) .fresh 0
    (Rc.flatDoom rfl 0) (.refl _) (fun _ => ()) (b ∘ .inl) (b ∘ .inr)
    (.refl _) 1 136 iso.injective ⟨fun s _ _ _ _ => ⟨.C (s : K), (Polynomial.natDegree_C _).trans_le (Nat.zero_le _), fun _ => Polynomial.eval_C.symm⟩,
      fun _ _ _ _ _ _ => ⟨0, Nat.zero_le _, fun _ => Polynomial.eval_zero.symm⟩⟩
    (card_congr (.refl _)).le (card_room _ _) (fun x e => nomatch b.injective e) le_rfl (fun _ y => (Set.ncard_le_one (Set.toFinite _)).2
      fun p ⟨_, a⟩ p' ⟨_, a'⟩ => ?_) (fun _ _ _ _ _ => rfl) fun C s π hC => ?_).2 (2 ^ 256) (by positivity) (.inl rfl) (Real.room.trans_eq (congrArg _ (card_congr (.refl _))))) fun q d h => le_of_eq (by rw [card_Ch']; rfl)
  · rcases a with a | a <;> rcases a' with a' | a' <;> cases b.injective (a.trans a'.symm) <;> rfl
  have sm : (hashed (X := zc.space Sc Unit Unit _) (flat _) (.refl _) (Vole.digests Rc _) (.bare (.refl _)) .fresh).Small :=
    small_digests (fun _ _ _ => .pure _ _) (fun _ _ _ _ => .pure _ _) (fun _ _ _ _ => .inr (Option.some_ne_none _)) fun _ _ _ => .pure _ _
  have acc (σ f q π) : Brief (C.accepts s σ f q π) 7 := by
    rcases hC with rfl | ⟨c, rfl⟩
    exacts [sm.accepts .., (small_running c sm).accepts ..]
  have lf (σ i j s) : Brief (leaf b σ i j s) 2 := (Brief.call _).bind fun _ => (Brief.call _).bind fun _ => .pure _ 0
  have := (brief_ciphered (T := flat _) (e := .refl _) (sa := .bare (.refl _)) (co := .fresh) (a := 0) (fun _ _ _ => .pure _ _) lf s acc π).mono
    (show _ ≤ 136 by simp [Shape.width])
  exact ⟨this.1, this.2.law⟩
end Vrf.Vole.QWitness
