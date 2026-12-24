import VrfRefine.LatticeVrf.Proof.Flat
import Vrf.Lattice.Proof.Bytes.Keys
import Vrf.Lattice.Proof.Bytes.Small
/-! # Reads from a stream, and the draws that were kept -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)

theorem read_word {L} (f : Stream L) (i n : ℕ) : Vrf.Lattice.le (read f i n) = word f i n := by
  simp only [Vrf.Lattice.le, read, word, List.map_ofFn]
  congr 2; funext k; simp only [Function.comp]; split_ifs <;> rfl
@[simp] theorem read_len {L} (f : Stream L) (i n : ℕ) : (read f i n).length = n := List.length_ofFn
theorem clone_elt {ty} {inst : core.clone.Clone (IScalar ty)} (h : ∀ x, inst.clone x = ok x) (a : Elt ty) :
    (core.clone.CloneArray 256#usize inst).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := WP.spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => h x)
  exact e
/-- A vector of constant elements. -/
theorem fresh_spec {ty} {inst : core.clone.Clone (IScalar ty)} (h : ∀ x, inst.clone x = ok x) (c : IScalar ty) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneArray 256#usize inst) (Array.repeat 256#usize c) n ⦃ v =>
      v.val.length = n.val ∧ ∀ k < 256 * n.val, co v.val k = c.val ⦄ := by
  refine WP.spec_mono (alloc.vec.from_elem_spec _ _ n (clone_elt h _)) fun v ⟨e, _⟩ => ⟨by simp [e], fun k hk => ?_⟩
  have : k % 256 < 256 := by omega
  rw [co, e, List.getElem!_replicate _ (by omega), Array.repeat_val, List.getElem!_replicate _ (by simpa using this)]
/-- A read of n bytes into the front of a buffer of zeros. -/
theorem front_read {N : Usize} {L} {f : Stream L} {i n : ℕ} {s : Slice U8} {b : Array U8 N} (hn : n ≤ N.val)
    (h : bytes s.val = read f i n) (e : b.val = (Array.repeat N 0#u8).val.setSlice! 0 s.val) :
    Vrf.Lattice.le (bytes b.val) = word f i n := by
  have hl : s.val.length = n := by simpa using congrArg List.length h
  have : b.val = s.val ++ List.replicate (N.val - n) 0#u8 := by
    rw [e]; simp [List.setSlice!, hl, hn]
  rw [this, bytes_append, h, ← read_word]
  simp [bytes, Vrf.Lattice.le]
theorem read_add {L} (f : Stream L) (i m n : ℕ) : read f i (m + n) = read f i m ++ read f (i + m) n := by
  simp [read, List.ofFn_add, add_assoc]
/-- The n bytes of b from `place` on are those of f from i on. -/
def Ahead {L} (f : Stream L) (i : ℕ) (b : Bytes) (place n : ℕ) : Prop := (b.drop place).take n = read f i n
theorem Ahead.next {L} {f : Stream L} {i b place m n} (h : Ahead f i b place (m + n)) :
    Ahead f i b place m ∧ Ahead f (i + m) b (place + m) n := by
  rw [Ahead, read_add, List.take_add, List.drop_drop] at h
  have l := congrArg List.length h
  exact List.append_inj h (by simp only [List.length_append, List.length_take, List.length_drop, read_len] at l ⊢; omega)

section
variable {L : ℕ} (f : Stream L) (start M : ℕ)
/-- The draws that the first t tries give. -/
def kept (t : ℕ) : List ℕ := ((tries f start M).take t).filter (· < M)
variable {f start M} {ty : IScalarTy} {φ : ℕ → ℤ} {rank t filled size : ℕ} {l : List (Elt ty)}
theorem kept_succ (hs : size = (bits M + 7) / 8) (ht : t < (L - start) / size) : kept f start M (t + 1) =
    kept f start M t ++ [word f (start + size * t) size % 2 ^ bits M].filter (· < M) := by
  subst hs
  rw [kept, List.take_add_one, List.filter_append, List.getElem?_eq_getElem (by simpa [tries] using ht)]
  simp [tries, kept]
variable (φ f start M rank t filled l) in
/-- After t tries, l holds the images under φ of the draws so far, and of 0 in the other places. -/
def Kept : Prop := l.length = rank ∧ filled = (kept f start M t).length ∧ filled ≤ 256 * rank ∧
  ∀ k < 256 * rank, co l k = φ ((kept f start M t).getD k 0)
theorem Kept.skip (h : Kept f start M φ rank t filled l) (hs : size = (bits M + 7) / 8) (ht : t < (L - start) / size)
    (hx : ¬ word f (start + size * t) size % 2 ^ bits M < M) : Kept f start M φ rank (t + 1) filled l := by
  unfold Kept; rw [kept_succ hs ht, List.filter_cons_of_neg (by simpa using hx)]; simpa [Kept] using h
theorem Kept.keep (h : Kept f start M φ rank t filled l) (hs : size = (bits M + 7) / 8) (ht : t < (L - start) / size)
    (hx : word f (start + size * t) size % 2 ^ bits M < M) (hf : filled < 256 * rank) (i n : Usize) (hi : i.val = filled / 256)
    (hn : n.val = filled % 256) (y : IScalar ty) (hy : y.val = φ (word f (start + size * t) size % 2 ^ bits M)) :
    Kept f start M φ rank (t + 1) (filled + 1) (l.set i.val (l[i.val]!.set n y)) := by
  obtain ⟨h1, h2, -, h4⟩ := h
  unfold Kept; rw [kept_succ hs ht, List.filter_cons_of_pos (by simpa using hx), List.filter_nil]
  refine ⟨by simpa using h1, by simp [h2], hf, fun k hk => ?_⟩
  rw [co_set l filled (by omega) i n hi hn]
  split_ifs with c
  · rw [hy, c, h2, List.getD_append_right _ _ _ _ le_rfl]; simp
  · rw [h4 k hk]; congr 1
    rcases lt_or_gt_of_ne c with c | c
    · rw [List.getD_append _ _ _ _ (by omega)]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]
theorem Kept.done (h : Kept f start M φ rank t filled l) (hs : size = (bits M + 7) / 8)
    (e : ¬ filled < 256 * rank ∨ (L - start) / size ≤ t) : ∀ k < 256 * rank, co l k = φ (uniform f start M k).toNat := by
  obtain ⟨-, h2, -, h4⟩ := h
  intro k hk
  rw [h4 k hk, uniform, Int.toNat_natCast]; congr 1
  rcases e with e | e
  · conv_rhs => rw [← List.take_append_drop t (tries f start M), List.filter_append]
    exact (List.getD_append _ _ _ _ (show k < (kept f start M t).length by omega)).symm
  · rw [kept, List.take_of_length_le (by simpa [tries, ← hs] using e)]
end
end VrfRefine.LatticeVrf
