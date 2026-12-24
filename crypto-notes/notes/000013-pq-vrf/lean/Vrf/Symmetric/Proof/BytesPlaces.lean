import Vrf.Symmetric.Proof.BytesBits
/-! # Places of bits, products, masks and leaves -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Common Vole AsconVrf
open Vrf.Math (bit Gf)
variable (s : Size) (In : Type)

theorem Size.bounds : 0 < s.τ ∧ s.τ ≤ 14 ∧ 109 ≤ s.b ∧ s.b ≤ 117 ∧ 17 ≤ s.c ∧ s.c ≤ 19 ∧ s.len ≤ 4103 ∧
    ∀ i, 7 ≤ s.G.n i ∧ s.G.n i ≤ 15 ∧ s.G.n i + 1 = Crt.depth s.τ s.b i ∧ Cipher.blocks (P s In) i ≤ 9 := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ ∀ i : Fin s.τ, 7 ≤ Crt.depth s.τ s.b i - 1 ∧ Crt.depth s.τ s.b i - 1 ≤ 15 ∧
    Crt.depth s.τ s.b i - 1 + 1 = Crt.depth s.τ s.b i ∧ (8 * s.c + 712 + (8 + 4) * (Crt.depth s.τ s.b i - 1 + 1) + 127) / 128 ≤ 9
  cases s <;> decide
theorem Size.sum_depth : ∑ i, Crt.depth s.τ s.b i = s.b := by cases s <;> decide
theorem Size.sum_n : ∑ i, (s.G.n i + 1) = s.b :=
  (Finset.sum_congr rfl fun i _ => ((s.bounds Unit).2.2.2.2.2.2.2 i).2.2.1).trans s.sum_depth
theorem sum_forms : ∑ k, (Crt.places k).forms.length = 312 := by decide +kernel
/-- Sums along a numbering. -/
theorem sum_numbered {α M : Type} [Fintype α] [AddCommMonoid M] {p : α → ℕ} {n : ℕ} (i : p.Injective) (l : ∀ a, p a < n)
    (o : ∀ k < n, ∃ a, p a = k) (f : ℕ → M) : ∑ a, f (p a) = ∑ k ∈ Finset.range n, f k :=
  Finset.sum_nbij p (fun a _ => Finset.mem_range.2 (l a)) i.injOn
    (fun k h => (o k (by simpa using h)).imp fun _ e => ⟨by simp, e⟩) fun _ _ => rfl
theorem pos_lt (q : s.G.Pos) : Crt.pos q < s.b := by rw [Crt.pos_eq]; exact (finSigmaFinEquiv q).2.trans_eq s.sum_n
theorem pos_injective : Function.Injective (Crt.pos : s.G.Pos → ℕ) := fun a b e =>
  finSigmaFinEquiv.injective (Fin.ext (by rwa [← Crt.pos_eq, ← Crt.pos_eq]))
theorem pos_onto {k} (h : k < s.b) : ∃ q : s.G.Pos, Crt.pos q = k :=
  ⟨finSigmaFinEquiv.symm ⟨k, h.trans_eq s.sum_n.symm⟩, by rw [Crt.pos_eq, Equiv.apply_symm_apply]⟩
theorem index_lt (e : s.G.E) : Crt.index e < 312 := by rw [Crt.index_eq]; exact (finSigmaFinEquiv e).2.trans_eq sum_forms
theorem index_injective : Function.Injective (Crt.index : s.G.E → ℕ) := fun a b e =>
  finSigmaFinEquiv.injective (Fin.ext (by rwa [← Crt.index_eq, ← Crt.index_eq]))
theorem index_onto {k} (h : k < 312) : ∃ e : s.G.E, Crt.index e = k :=
  ⟨finSigmaFinEquiv.symm ⟨k, h.trans_eq sum_forms.symm⟩, by rw [Crt.index_eq, Equiv.apply_symm_apply]⟩
theorem mno_lt (m : (P s In).S.Mask) : Cipher.mno _ m < 12 := by
  rcases m with (k | k) | k
  · change 8 - 1 - k.val < 12; omega
  · have : k.val < 4 := k.2
    change 8 + k.val < 12; omega
  · exact k.elim
theorem mno_injective : Function.Injective (Cipher.mno (P s In)) := by
  rintro ((k | k) | k) ((l | l) | l) e
  all_goals try exact Empty.elim ‹_›
  · have : k.val < 8 := k.2
    have : l.val < 8 := l.2
    change 8 - 1 - k.val = 8 - 1 - l.val at e
    rw [show k = l from Fin.ext (by omega)]
  · change 8 - 1 - k.val = 8 + l.val at e; omega
  · change 8 + k.val = 8 - 1 - l.val at e; omega
  · change 8 + k.val = 8 + l.val at e
    rw [show k = l from Fin.ext (by omega)]
theorem mno_onto {k} (h : k < 12) : ∃ m, Cipher.mno (P s In) m = k :=
  if l : k < 8 then ⟨.inl (.inl ⟨7 - k, show _ < 8 by omega⟩), show 8 - 1 - (7 - k) = k by omega⟩
  else ⟨.inl (.inr ⟨k - 8, show _ < 4 by omega⟩), show 8 + (k - 8) = k by omega⟩
theorem chalAt_lt (q) : chalAt s q < s.b := pos_lt s _
theorem chalAt_injective : Function.Injective (chalAt s) := fun _ _ e => Subtype.ext (pos_injective s e)
theorem chalAt_onto {k} (h : k < s.b) : ∃ q, chalAt s q = k := (pos_onto s h).elim fun q e => ⟨⟨q, trivial⟩, e⟩
/-- Sums over places are sums over numbers. -/
theorem sum_pos {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∑ q : s.G.Pos, f (Crt.pos q) = ∑ k ∈ Finset.range s.b, f k :=
  sum_numbered (pos_injective s) (pos_lt s) (fun _ => pos_onto s) f
theorem sum_chal {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∑ q, f (chalAt s q) = ∑ k ∈ Finset.range s.b, f k :=
  sum_numbered (chalAt_injective s) (chalAt_lt s) (fun _ => chalAt_onto s) f
theorem sum_index {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∑ e : s.G.E, f (Crt.index e) = ∑ k ∈ Finset.range 312, f k :=
  sum_numbered index_injective (index_lt s) (fun _ => index_onto s) f
theorem leaf_injective {n j k : ℕ} (a : j < 2 ^ (n + 1)) (b : k < 2 ^ (n + 1)) (h : Size.leaf n j = Size.leaf n k) : j = k :=
  eq_of_bit a b fun i l => congrFun h ⟨i, l⟩
theorem leaf_onto {n : ℕ} (x : Idx n) : ∃ j < 2 ^ (n + 1), Size.leaf n j = x :=
  ⟨_, (number (n + 1) fun k => x (Fin.ofNat _ k)).2, funext fun t => by
    rw [Size.leaf, bit_number, if_pos t.2, Fin.ofNat_val_eq_self]⟩
theorem sum_leaf {M : Type} [AddCommMonoid M] {n : ℕ} (f : Idx n → M) :
    ∑ x, f x = ∑ j ∈ Finset.range (2 ^ (n + 1)), f (Size.leaf n j) :=
  (Finset.sum_nbij (Size.leaf n) (fun _ _ => Finset.mem_univ _)
    (fun _ a _ b => leaf_injective (by simpa using a) (by simpa using b))
    (fun x _ => (leaf_onto x).imp fun _ e => ⟨by simpa using e.1, e.2⟩) fun _ _ => rfl).symm
theorem idx_leaf {n j : ℕ} (h : j < 2 ^ (n + 1)) (_l : n < 128) : Cipher.idx (Size.leaf n j) = Cipher.num j := funext fun t => by
  unfold Cipher.idx; split
  · rfl
  · exact (Math.bit_of_lt h (by omega)).symm
theorem spot_eq (c : s.G.Chal) (q) : Gadget.spot c q = c ⟨q, trivial⟩ := dif_pos trivial
theorem part_eq (c : s.G.Chal) (i t) : Gadget.part c i t = c ⟨⟨i, t⟩, trivial⟩ := spot_eq s c _

/-! ## The places of the fields -/
theorem fixAt_lt (x) : fixAt s x < 8 * (89 * s.τ) := (row_lt x.2 x.1.1.2).trans_eq (by change 712 * s.τ = _; omega)
theorem fixAt_injective : Function.Injective (fixAt s) := row_injective (Fin.val_injective.comp Subtype.val_injective)
theorem fixAt_onto {k} (h : k < 8 * (89 * s.τ)) : ∃ x, fixAt s x = k :=
  row_onto (m := s.τ) (f := fun i : {i // s.G.lead i} => i.1.val) (fun k l => ⟨⟨⟨k, l⟩, trivial⟩, rfl⟩) (by omega)
theorem garbledAt_lt (x) : garbledAt s In x < 8 * 468 := by
  have := index_lt s x.1; have := mno_lt s In x.2; unfold garbledAt; omega
theorem garbledAt_injective : Function.Injective (garbledAt s In) := fun x y e => by
  have := mno_lt s In x.2; have := mno_lt s In y.2; unfold garbledAt at e
  exact Prod.ext (index_injective (by omega)) (mno_injective s In (by omega))
theorem garbledAt_onto {k} (h : k < 8 * 468) : ∃ x, garbledAt s In x = k := by
  obtain ⟨e, a⟩ := index_onto s (k := k / 12) (by omega)
  obtain ⟨m, b⟩ := mno_onto s In (k := k % 12) (by omega)
  exact ⟨(e, m), by simp only [garbledAt, a, b]; omega⟩
theorem seedAt_lt (x) : seedAt s x < 8 * (16 * s.b) := (row_lt x.2 (pos_lt s x.1)).trans_eq (by omega)
theorem seedAt_injective : Function.Injective (seedAt s) := row_injective (pos_injective s)
theorem seedAt_onto {k} (h : k < 8 * (16 * s.b)) : ∃ x, seedAt s x = k := row_onto (fun _ => pos_onto s) (by omega)
theorem comAt_lt (x) : comAt s x < 8 * (s.c * s.τ) := (row_lt x.2 x.1.2).trans_eq (mul_assoc ..)
theorem comAt_injective : Function.Injective (comAt s) := row_injective Fin.val_injective
theorem comAt_onto {k} (h : k < 8 * (s.c * s.τ)) : ∃ x, comAt s x = k :=
  row_onto (m := s.τ) (fun k l => ⟨⟨k, l⟩, rfl⟩) (h.trans_eq (mul_assoc ..).symm)
end Vrf.Symmetric.Coded
