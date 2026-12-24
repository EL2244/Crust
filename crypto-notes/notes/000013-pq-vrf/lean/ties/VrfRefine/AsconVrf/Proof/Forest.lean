import VrfRefine.AsconVrf.Proof.Batch
/-! # Lists that grow tree by tree -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Vole Gadget Shape
open lean lean.vole Finset
namespace Seeds
variable {s : Size} {H : Tables s} {p : lean.params.Params} {i : Fin s.τ}
section
variable {T : Type} [Inhabited T] {l m : List T} {P : s.G.Pos → T → Prop}
/-- The list has an item for each challenge bit of the first k trees. -/
def Upto (l : List T) (k : ℕ) (P : s.G.Pos → T → Prop) : Prop := l.length = (if h : k < s.τ then Size.start s ⟨k, h⟩ else s.b) ∧
  ∀ q : s.G.Pos, q.1.val < k → Crt.pos q < l.length ∧ P q l[Crt.pos q]!
theorem Upto.nil : Upto [] 0 P :=
  ⟨by rw [dif_pos (Size.bounds s (Slice U8)).1]; simp [Size.start, Crt.pos, Crt.start], fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Upto.short (h : Upto l i.val P) : l.length ≤ 117 := by
  have := (Size.bounds s (Slice U8)).2.2.2.1
  have := pos_lt s ⟨i, 0⟩
  rw [h.1, dif_pos i.2]; show Crt.pos (n := s.G.n) ⟨i, 0⟩ ≤ _; omega
theorem Upto.step (h : Upto l i.val P) (hm : Are m (s.G.n i + 1) fun t y => ∀ ht, P ⟨i, ⟨t, ht⟩⟩ y) : Upto (l ++ m) (i.val + 1) P := by
  have e : l.length = Size.start s i := by rw [h.1, dif_pos i.2]
  refine ⟨by rw [List.length_append, e, hm.1, start_succ], fun ⟨j, t⟩ hq => ?_⟩
  rw [List.length_append]
  by_cases c : j.val < i.val
  · obtain ⟨a, b⟩ := h.2 ⟨j, t⟩ c
    exact ⟨by omega, by rwa [get_left _ a]⟩
  · obtain rfl : j = i := Fin.ext (by simp only at hq; omega)
    rw [pos_eq_start, get_right _ e, e, hm.1]
    exact ⟨by omega, hm.2 t t.2 t.2⟩
theorem Upto.done (h : Upto l s.τ P) : l.length = s.b ∧ ∀ q, P q l[Crt.pos q]! :=
  ⟨by rw [h.1, dif_neg (lt_irrefl _)], fun q => (h.2 q q.1.2).2⟩
end
theorem batches (i : Fin s.τ) : 64 * (2 ^ (s.G.n i + 1) / 64) = 2 ^ (s.G.n i + 1) ∧ 2 ^ (s.G.n i + 1) ≤ 2 ^ 16 := by
  obtain ⟨b1, b2, -⟩ := (Size.bounds s (Slice U8)).2.2.2.2.2.2.2 i
  exact ⟨Nat.mul_div_cancel' (pow_dvd_pow 2 (show 6 ≤ _ by omega)), Nat.pow_le_pow_right (by omega) (by omega)⟩
/-- The commitments of the first k trees. -/
def Coms (w : List U8) (k : ℕ) (f : s.G.Leaves (Bits (Fin (8 * s.c)))) : Prop := w.length ≤ 19 * 2 ^ 16 * k ∧ w.length % 64 = 0 ∧
  bytes w = ((List.finRange s.τ).take k).flatMap fun i => (List.range (2 ^ (s.G.n i + 1) / 64)).flatMap fun B =>
    batch s.c fun k => str (f i (Size.leaf _ (64 * B + k)))
theorem Coms.short {w f} (h : Coms (s := s) w i.val f) : w.length < 2 ^ 30 := by
  have := (Size.bounds s (Slice U8)).2.1
  have := i.2
  have := h.1
  omega
theorem Coms.step {w w' f} (h : Coms (s := s) w i.val f) {g : ℕ → Bits (Fin (8 * s.c))} (e : ∀ j < 2 ^ (s.G.n i + 1), g j = f i (Size.leaf _ j))
    (hw : bytes w' = bytes w ++ (List.range (2 ^ (s.G.n i + 1) / 64)).flatMap fun B => batch s.c fun k => str (g (64 * B + k))) :
    Coms (s := s) w' (i.val + 1) f := by
  obtain ⟨-, -, -, -, b0, b1, -⟩ := Size.bounds s (Slice U8)
  obtain ⟨c0, c1⟩ := batches i
  have l := congrArg List.length hw
  rw [List.length_append, length_flat _ fun _ => length_batch (by omega) _, bytes_length, bytes_length, Nat.mul_assoc] at l
  have : s.c * (2 ^ (s.G.n i + 1) / 64) ≤ 19 * 1024 := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, by omega, ?_⟩
  have : (List.finRange s.τ).take (i.val + 1) = (List.finRange s.τ).take i.val ++ [i] := by
    rw [List.take_succ_eq_append_getElem (by simp), List.getElem_finRange]; rfl
  rw [hw, h3, this, List.flatMap_append, List.flatMap_singleton]
  exact congrArg _ (List.flatMap_congr fun B hB => batch_congr fun k hk => congrArg str (e _ (by have := List.mem_range.1 hB; omega)))
theorem room (hp : size p = s) : room_for_commitments p ⦃ v => v.val = [] ⦄ := by
  obtain ⟨b0, b1, -, -, -, b2, -, b⟩ := Size.bounds s (Slice U8)
  have := usize_big
  unfold room_for_commitments
  step with tree_count_spec hp as ⟨n, hn⟩
  refine spec_bind (tree_spec hp 0#usize b0) fun t ht => ?_
  have := (b ⟨0, b0⟩).2.1
  have hd : t.depth.val = s.G.n ⟨0, b0⟩ + 1 := ht.2.1
  step with shl_spec as ⟨m, hm⟩
  step with commitment_bytes_spec hp as ⟨c, hc⟩
  have : n.val * 2 ^ t.depth.val ≤ 14 * 2 ^ 16 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  have : m.val * c.val ≤ 14 * 2 ^ 16 * 19 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨u, hu⟩
  rfl
theorem stand_zero (o) (d : Dg) (x : ℕ → Blk) (j n) (h : Cipher.blocks (PP s) i + 1 ≤ n) : stand o (fun j => out H d i j (x j)) j n = 0 := by
  have b3 : 2 ≤ Cipher.blocks (PP s) i := by rw [blocks_eq]; omega
  have : out H d i j (x j) n = 0 := by rw [out, spread, if_neg (by omega), if_neg (by omega)]
  rcases o with _ | ⟨k, a⟩
  · exact this
  · simp only [stand]; rw [if_neg (by omega), if_neg (by omega), this]
theorem tapes_eq (d : Dg) (x : s.G.Leaves Blk) {j} (h : j < 2 ^ (s.G.n i + 1)) :
    tapes H d x i (Size.leaf _ j) = tape (PP s) i (out H d i j (x i (Size.leaf _ j))) := by
  have := ((Size.bounds s (Slice U8)).2.2.2.2.2.2.2 i).2.1
  rw [tapes, val_leaf, idx_leaf h (by omega)]; rfl
theorem com_stand {a : Array U128 2#usize} {x} (h : ComIs s a x) (j : Usize) (f) : com (8 * s.c) (stand (some (j, a)) f j.val) = x := by
  obtain ⟨-, -, -, -, -, b1, -⟩ := Size.bounds s (Slice U8)
  funext k
  have := k.2
  have e := h k (by omega)
  rw [dif_pos k.2] at e
  simp only [com, flow, stand, true_and, Nat.add_mod_left]
  split_ifs
  · rwa [show k.val / 128 = 0 by omega] at e
  · rwa [show k.val / 128 = 1 by omega] at e
  · omega
variable [Ext] [C : Computes s H]
theorem digest_spec {w : alloc.vec.Vec U8} {t : (PP s).S.Tapes} (h : Coms (s := s) w.val s.τ fun i j => (t i j).1) :
    oracle.digest w.deref ⦃ r => bytes r.val = digestOf H t ⦄ :=
  spec_mono (C.digest _ (by simpa using h.2.1)) fun r hr => by
    rw [hr, digestOf, text, deref_val, h.2.2, List.take_of_length_le (by simp), coms_eq]
end Seeds
end VrfRefine.AsconVrf
