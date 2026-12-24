import VrfRefine.Vole.Trees
import VrfRefine.Vole.Loops
/-! # A leaf with its output as a list of blocks, and what is cut from it -/
noncomputable section
namespace VrfRefine.Vole
open Classical Common Vrf.Vole Vrf.Symmetric.Coded Finset Cipher Shape
open Vrf.Math (bit)

/-- Bit k of a list of blocks. -/
def flow (w : ℕ → Blk) (k : ℕ) : F2 := w (k / 128) ⟨k % 128, Nat.mod_lt _ (by omega)⟩
variable (P : Params) (i : Fin P.G.τ)
/-- Block 0 is the leaf. -/
def com (c : ℕ) (w : ℕ → Blk) : Bits (Fin c) := fun k => flow w (128 + k)
def tape (w : ℕ → Blk) : P.S.Tape i :=
  (com P.c w, fun k => flow w (128 + (P.c + k)), fun m t => flow w (128 + (P.c + P.tl + mno P m * (P.G.n i + 1) + t)))
def cut : (ℕ → Blk) →ₗ[F2] Bits P.S.Wit × (P.S.Mask → Idx (P.S.n i)) where
  toFun w := (Sum.elim (w 0) (tape P i w).2.1, (tape P i w).2.2)
  map_add' a b := Prod.ext (funext fun k => by cases k <;> rfl) rfl
  map_smul' a b := Prod.ext (funext fun k => by cases k <;> rfl) rfl
/-- The leaf x, then the blocks E_n(y) + E_0(y) up to n = B. -/
def spread (E : ℕ → Blk → Blk) (B : ℕ) (x y : Blk) (n : ℕ) : Blk := if n = 0 then x else if n ≤ B then E n y + E 0 y else 0
theorem val_leaf (g) (d : Dg) (j x) : val g (Cipher.leaf P d i j x) =
    tape P i (spread (fun n y => val g (under (P := P) d (leafAt i n) y)) (blocks P i) x (x + idx j)) := by
  have key : ∀ k, (if h : k / 128 < blocks P i then (val g (under (P := P) d (leafAt i (k / 128 + 1)) (x + idx j)) +
      val g (under (P := P) d (leafAt i 0) (x + idx j))) ⟨k % 128, Nat.mod_lt _ (by omega)⟩ else 0) =
      flow (spread (fun n y => val g (under (P := P) d (leafAt i n) y)) (blocks P i) x (x + idx j)) (128 + k) := fun k => by
    simp only [flow, spread, show (128 + k) / 128 = k / 128 + 1 by omega, show (128 + k) % 128 = k % 128 by omega,
      Nat.succ_ne_zero, if_false, Nat.succ_le_iff]
    split <;> rfl
  simp only [Cipher.leaf, val_bind, val_all, val_pure, tape, key]
  rfl
theorem share_eq (x : P.S.Leaves P.S.Seed) (t : P.S.Tapes) (j) (w) (h0 : w 0 = x i j) (h : t i j = tape P i w) :
    share x t i j = cut P i w := by
  simp only [share, h, cut, LinearMap.coe_mk, AddHom.coe_mk, h0]; rfl

/-! ## Commitments as bytes -/
theorem pack_congr {n f g} (h : ∀ k < 8 * n, f k = g k) : pack n f = pack n g :=
  ext_bitAt (by simp) fun k hk => by rw [length_pack] at hk; rw [bitAt_pack, bitAt_pack, if_pos hk, if_pos hk, h k hk]
theorem str_eq_pack {n} (v : Bits (Fin (8 * n))) (f) (h : ∀ k, v k = f k.val) : str v = pack n f := by
  rw [str, show (8 * n + 7) / 8 = n by omega]
  refine (eq_put Fin.val_injective (by simp) (fun k hk => ?_) fun k hk e => absurd rfl (e ⟨k, hk⟩)).symm
  rw [bitAt_pack, if_pos hk, h]
theorem pack_split (a b f) : pack (a + b) f = pack a f ++ pack b fun k => f (8 * a + k) := by
  refine ext_bitAt (by simp) fun k hk => ?_
  rw [length_pack] at hk
  simp only [bitAt_append, bitAt_pack, length_pack, if_pos hk]
  split
  · rfl
  · rw [if_pos (by omega)]; congr 1; omega
theorem pack_getD {n e} (f) (h : e < n) : (pack n f).getD e 0 = number 8 fun j => f (8 * e + j) := by
  simp [pack, List.getD_eq_getElem?_getD, h]
theorem batch_congr {c f g} (h : ∀ k < 64, f k = g k) : batch c f = batch c g := by
  unfold batch
  congr 1
  · exact List.flatMap_congr fun k hk => by rw [h k (List.mem_range.1 hk)]
  · exact List.flatMap_congr fun e _ => List.map_congr_left fun k hk => by rw [h k (List.mem_range.1 hk)]
theorem bitAt_flat {g : ℕ → Bytes} {w n i k : ℕ} (h : ∀ i, (g i).length = w) (hi : i < n) (hk : k < 8 * w) :
    bitAt ((List.range n).flatMap g) (8 * w * i + k) = bitAt (g i) k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, bitAt_append, length_flat _ h, ← Nat.mul_assoc]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    · rw [if_pos (by nlinarith), ih c]
    · simp
/-- Fields of w bytes, one after another. -/
theorem flat_eq_put {κ : Type} [Fintype κ] {e : κ → ℕ} (he : e.Injective) {n w : ℕ} (lt : ∀ q, e q < n) (onto : ∀ k < n, ∃ q, e q = k)
    {g : ℕ → Bytes} (hl : ∀ i, (g i).length = w) (v : κ → Bits (Fin (8 * w))) (hg : ∀ q, g (e q) = str (v q)) :
    (List.range n).flatMap g = put (w * n) (fun x : κ × Fin (8 * w) => 8 * w * e x.1 + x.2) (Function.uncurry v) := by
  refine eq_put (fun x y h => ?_) (length_flat _ hl) (fun x _ => ?_) fun k hk h => ?_
  · replace h : 8 * w * e x.1 + x.2 = 8 * w * e y.1 + y.2 := h
    have a := congrArg (· % (8 * w)) h
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.2, Nat.mod_eq_of_lt y.2.2] at a
    exact Prod.ext (he (Nat.eq_of_mul_eq_mul_left x.2.pos (show 8 * w * e x.1 = 8 * w * e y.1 by omega))) (Fin.ext a)
  · rw [bitAt_flat hl (lt _) x.2.2, hg]
    exact bitAt_put Fin.val_injective _ _ (by have := x.2.2; omega)
  · have p : 0 < 8 * w := Nat.pos_of_ne_zero fun z => by rw [← Nat.mul_assoc, z] at hk; omega
    obtain ⟨q, hq⟩ := onto (k / (8 * w)) (by rw [Nat.div_lt_iff_lt_mul p]; nlinarith)
    exact absurd (by simp only [hq]; exact Nat.div_add_mod ..) (h (q, ⟨k % (8 * w), Nat.mod_lt _ p⟩))
end VrfRefine.Vole
