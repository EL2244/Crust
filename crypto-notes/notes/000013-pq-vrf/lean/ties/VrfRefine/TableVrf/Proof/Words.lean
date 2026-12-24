import VrfRefine.TableVrf.Statement.Calls
import Rust.Std.Spec
/-! Words as bytes, lanes, and the calls of node.rs, error.rs and types.rs. -/
namespace VrfRefine.TableVrf
open Aeneas Aeneas.Std Result Rust table_vrf Vrf.Hash
open Common (Bytes)

theorem be_eq (n a : ℕ) : be n a = (le n a).reverse := by simp [be, le, List.map_reverse]
@[simp] theorem be_length (n a : ℕ) : (be n a).length = n := by simp [be]
theorem le_number (x : Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    exact congrArg (· :: x) (Fin.ext (by simp only [Fin.val_ofNat]; omega))
theorem be_word_inj {v w : U32} (h : be 4 v.val = be 4 w.val) : v = w := by
  rw [be_eq, be_eq, List.reverse_inj] at h
  have := congrArg number h
  rw [number_le, number_le, Nat.mod_eq_of_lt (by scalar_tac), Nat.mod_eq_of_lt (by scalar_tac)] at this
  exact UScalar.eq_of_val_eq this
theorem from_be (a : Array U8 4#usize) : be 4 (core.num.U32.from_be_bytes a).val = bytes a.val := by
  have e : (core.num.U32.from_be_bytes a).val = number (bytes a.val.reverse) := by
    rw [← fromLE_toNat, List.map_reverse]; rfl
  have l : (bytes a.val.reverse).length = 4 := by simp
  have := le_number (bytes a.val.reverse)
  rw [l] at this
  rw [e, be_eq, this]; simp [bytes]
theorem to_be (w : U32) : bytes (core.num.U32.to_be_bytes w).val = be 4 w.val := by
  rw [be_eq, ← show bytes (w.bv.toLEBytes.map (@UScalar.mk .U8)) = le 4 w.val from toLE_bytes 4 w.bv]
  simp [core.num.U32.to_be_bytes, BitVec.toBEBytes, bytes]

@[simp] theorem spell_nil : spell [] = [] := rfl
@[simp] theorem spell_cons (w : U32) (l : List U32) : spell (w :: l) = be 4 w.val ++ spell l := rfl
@[simp] theorem spell_append (a b : List U32) : spell (a ++ b) = spell a ++ spell b := by simp [spell]
@[simp] theorem spell_length (l : List U32) : (spell l).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons w l ih => simp [ih]; omega
theorem spell_injective : Function.Injective spell := by
  intro a b h
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simpa using congrArg List.length h
  | cons v a ih => cases b with
    | nil => simpa using congrArg List.length h
    | cons w b =>
      obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
      rw [be_word_inj h1, ih h2]
theorem spell_take (l : List U32) (k : ℕ) : spell (l.take k) = (spell l).take (4 * k) := by
  induction l generalizing k with
  | nil => simp
  | cons w l ih => cases k with
    | zero => simp
    | succ k => simp [ih, List.take_append, List.take_of_length_le, Nat.mul_succ]
theorem ofFn_full (a : Words 8#usize) : List.ofFn (full a) = spell a.val := ofFn_fix _ _ (by simp)
theorem ofFn_half (a : Words 4#usize) : List.ofFn (half a) = spell a.val := ofFn_fix _ _ (by simp)
theorem full_injective : Function.Injective full := fun a b h =>
  Aeneas.Std.Array.ext _ _ (spell_injective (by rw [← ofFn_full, h, ofFn_full]))
theorem half_injective : Function.Injective half := fun a b h =>
  Aeneas.Std.Array.ext _ _ (spell_injective (by rw [← ofFn_half, h, ofFn_half]))
theorem index_eq {w : U32} {n : ℕ} (h : w.val = n) : index w = ix n := by rw [index, h]
theorem index_val (w : U32) : (index w).val = w.val := Nat.mod_eq_of_lt (by scalar_tac)
@[simp] theorem lane_val {n : Usize} (a : Wide n) (i : ℕ) : (lane a i).val = a.val.map (·.val[i]!) := by simp [lane]
theorem lane_get {n : Usize} (a : Wide n) (i : ℕ) {j : ℕ} (h : j < n.val) : (lane a i).val[j]! = a.val[j]!.val[i]! := by
  have := a.property
  rw [lane_val, getElem!_pos _ j (by simpa), getElem!_pos a.val j (by omega), List.getElem_map]
theorem array_ext {T : Type} [Inhabited T] {n : Usize} {a b : Array T n} (h : ∀ j < n.val, a.val[j]! = b.val[j]!) : a = b := by
  have ha := a.property; have hb := b.property
  refine Aeneas.Std.Array.ext _ _ (List.ext_getElem (by omega) fun j h1 h2 => ?_)
  have := h j (by omega); rwa [getElem!_pos _ j h1, getElem!_pos _ j h2] at this
theorem get_set {T : Type} [Inhabited T] {n : Usize} (a : Array T n) (i : Usize) (x : T) (hi : i.val < n.val) (k : ℕ) :
    (a.set i x).val[k]! = if k = i.val then x else a.val[k]! := by
  have hl : i.val < a.val.length := by have := a.property; omega
  split_ifs with c
  · subst c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]

theorem then_ok {α : Type} (c : Result α) : (c >>= fun x => ok x) = c := bind_pure c

theorem branch_ok {T E : Type} (x : T) : core.result.Result.Insts.CoreOpsTry.branch (E := E) (.Ok x) = ok (.Continue x) := rfl
theorem branch_err {T E : Type} (e : E) : core.result.Result.Insts.CoreOpsTry.branch (T := T) (.Err e) = ok (.Break (.Err e)) := rfl
theorem residual_eq {T E : Type} (e : E) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem given_ok {T E U : Type} {c : Result (core.result.Result T E)} {x : T} (h : c = ok (.Ok x)) (k : T → Result (Option U)) :
    given c k = k x := by rw [given, h, bind_tc_ok]
theorem given_err {T E U : Type} {c : Result (core.result.Result T E)} {e : E} (h : c = ok (.Err e)) (k : T → Result (Option U)) :
    given c k = ok none := by rw [given, h, bind_tc_ok]
theorem Parses.cases {T : Type} {c : Result (core.result.Result T error.Error)} {b : Slice U8} {n : ℕ} {P : T → Prop}
    (h : Parses c b n P) : (∃ x, c = ok (.Ok x) ∧ b.val.length = n ∧ P x) ∨ ∃ e, c = ok (.Err e) ∧ b.val.length ≠ n := by
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists h
  cases r with
  | Ok x => exact .inl ⟨x, e, h⟩
  | Err x => exact .inr ⟨x, e, h.1⟩

/-! ## Constants -/
theorem lanes_val : node.LANES.val = 16 := by simp [node.LANES]
theorem bytes_val : node.NodeU32.BYTES.val = 32 := by simp [node.NodeU32.BYTES]
@[step] theorem slots_spec : types.SLOTS ⦃ n => n.val = 2 ^ 20 ⦄ := by
  unfold types.SLOTS; step as ⟨n, h⟩; rw [h]; simp [U32.size, U32.numBits]
theorem slot_new (c : U32) : types.Slot.new c = ok (if c.val < 2 ^ 20 then .Ok c else .Err .SlotOutOfRange) := by
  obtain ⟨n, e, h⟩ := WP.spec_imp_exists slots_spec
  simp only [types.Slot.new, e, bind_tc_ok, UScalar.lt_equiv, h]; split <;> rfl
theorem check_length_eq (b : Slice U8) (n : Usize) : error.check_length b n =
    ok (if b.val.length = n.val then .Ok () else .Err (.Length n b.len)) := by
  simp only [error.check_length, UScalar.eq_equiv, Slice.len_val]; split <;> simp [*]
theorem node_eq (a b : Words 8#usize) :
    node.Node.Insts.CoreCmpPartialEqNode.eq core.cmp.PartialEqU32 a b = ok (decide (full a = full b)) := by
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 a.to_slice b.to_slice
    fun x y => by simp)
  have : a.to_slice = b.to_slice ↔ full a = full b := by
    rw [Slice.eq_iff, full_injective.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : r = decide (full a = full b) := by rw [Bool.eq_iff_iff, h, this]; simp
  rw [← e', ← e]
  simp [node.Node.Insts.CoreCmpPartialEqNode.eq, core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
theorem node_ne (a b : Words 8#usize) : core.cmp.PartialEq.ne.trait_default
    (node.Node.Insts.CoreCmpPartialEqNode core.cmp.PartialEqU32) a b = ok (!decide (full a = full b)) := ne_of_eq _ (node_eq a b)

/-! ## Reading and writing words -/
theorem take_four {α : Type} (l : List α) (a : ℕ) (h : a + 4 ≤ l.length) :
    (l.drop a).take 4 = [l[a], l[a + 1], l[a + 2], l[a + 3]] := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega)]; rfl
@[step] theorem read_word_spec (b : Slice U8) (a : Usize) (h : a.val + 4 ≤ b.val.length) :
    node.read_word b a ⦃ w => be 4 w.val = bytes ((b.val.drop a.val).take 4) ⦄ := by
  unfold node.read_word
  have := b.property
  step*
  rw [from_be, take_four _ _ h]; simp [*]
@[step] theorem read_words_spec (N : Usize) (b : Slice U8) (a : Usize) (h : a.val + 4 * N.val ≤ b.val.length) :
    node.read_words N b a ⦃ w => spell w.val = bytes ((b.val.drop a.val).take (4 * N.val)) ⦄ := by
  unfold node.read_words node.read_words_loop
  have := b.property
  refine index_loop _ (fun k (w : Array U32 N) => spell (w.val.take k) = bytes ((b.val.drop a.val).take (4 * k))) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e hs
    simp only [node.read_words_loop.body, e, bind_tc_ok]
    step*
    have := s.property
    refine ⟨_, rfl, ?_⟩
    rw [Nat.mul_succ, List.take_add (i := 4 * i.val), bytes_append, ← hs, List.drop_drop, ← i1_post, ← i2_post, ← i3_post,
      a_post, List.take_add_one]
    simp [List.take_set_of_le, List.getElem?_set_self (show i.val < s.val.length by omega)]
  · intro it it' s e hs
    simp only [node.read_words_loop.body, e, bind_tc_ok]
    exact WP.spec_ok _ |>.2 ⟨_, rfl, by rwa [List.take_of_length_le s.property.le] at hs⟩
theorem set_four {α : Type} (l : List α) (a : ℕ) (h : a + 4 ≤ l.length) (w x y z : α) :
    (((l.set a w).set (a + 1) x).set (a + 2) y).set (a + 3) z = l.take a ++ [w, x, y, z] ++ l.drop (a + 4) := by
  induction a generalizing l with
  | zero => match l, h with | _ :: _ :: _ :: _ :: _, _ => rfl
  | succ a ih => match l, h with
    | u :: l, h => simpa [Nat.add_right_comm] using ih l (by simpa [Nat.add_right_comm] using h)
@[step] theorem write_words_spec (b : Slice U8) (a : Usize) (w : Slice U32) (h : a.val + 4 * w.val.length ≤ b.val.length) :
    node.write_words b a w ⦃ r => r.val.length = b.val.length ∧ bytes r.val = bytes (b.val.take a.val) ++ spell w.val ++ bytes (b.val.drop (a.val + 4 * w.val.length)) ⦄ := by
  unfold node.write_words node.write_words_loop
  have := b.property
  refine index_loop _ (fun k (r : Slice U8) => bytes r.val =
    bytes (b.val.take a.val) ++ spell (w.val.take k) ++ bytes (b.val.drop (a.val + 4 * k))) _ _ _ _
    (by simp) (by simp [← bytes_append]) ?_ ?_
  · intro i it it' s hi e hs
    have hi : i.val < w.val.length := by simpa using hi
    have hl : s.val.length = b.val.length := by have := congrArg List.length hs; simp at this; omega
    simp only [node.write_words_loop.body, e, bind_tc_ok, lift]
    step*
    · simp [*]; omega
    refine ⟨_, rfl, ?_⟩
    have four : (core.num.U32.to_be_bytes i1).val = [i2, i5, i9, i13] := by
      have := take_four (core.num.U32.to_be_bytes i1).val 0 (by simp)
      rw [List.drop_zero, List.take_of_length_le (by simp)] at this
      rw [this]; simp [*]
    have p : (bytes (b.val.take a.val) ++ spell (w.val.take i.val)).length = a.val + 4 * i.val := by simp; omega
    simp only [s_post, bytes3_post, bytes2_post, bytes1_post, Slice.set_val_eq]
    rw [show i16.val = i4.val + 3 by omega, show i12.val = i4.val + 2 by omega, show i8.val = i4.val + 1 by omega,
      set_four _ _ (by omega), ← four, bytes_append, bytes_append, to_be, bytes_take, bytes_drop, hs,
      show i4.val = a.val + 4 * i.val by omega, List.take_left' p, ← List.drop_drop, List.drop_left' p, ← bytes_drop,
      List.drop_drop, List.take_add_one, List.getElem?_eq_getElem hi, ← i1_post]
    simp [Nat.mul_succ, Nat.add_assoc]
  · intro it it' s e hs
    simp only [node.write_words_loop.body, e, bind_tc_ok]
    refine WP.spec_ok _ |>.2 ⟨_, rfl, ?_, by simpa using hs⟩
    have := congrArg List.length hs; simp at this; omega
@[step] theorem from_bytes_spec (b : Array U8 32#usize) : node.NodeU32.from_bytes b ⦃ y => full y = fixed 32 b.val ⦄ := by
  unfold node.NodeU32.from_bytes
  step*
  rw [full, a_post, fixed]; simp [*, List.take_of_length_le]
@[step] theorem to_bytes_spec (x : Words 8#usize) : node.NodeU32.to_bytes x ⦃ y => bytes y.val = .ofFn (full x) ⦄ := by
  unfold node.NodeU32.to_bytes
  step*
  rw [ofFn_full, to_slice_mut_back_post, Array.from_slice_val _ _ (by simp [*])]; simp [*]
theorem fixed_of {l : List U8} {n : ℕ} {x : Str n} (h : bytes l = .ofFn x) : fixed n l = x := by rw [fixed, h, fix_ofFn]

/-! ## Lanes -/
abbrev Row := alloc.vec.Vec (node.Node U32)
@[step] theorem lane_spec (x : Wide 8#usize) (i : Usize) (h : i.val < 16) : node.NodeLanes.lane x i ⦃ y => y = lane x i.val ⦄ := by
  unfold node.NodeLanes.lane node.NodeLanes.lane_loop
  simp only [then_ok]
  refine index_loop (σ := Wide 8#usize × Words 8#usize) _ (fun k s => s.1 = x ∧ ∀ j < k, s.2.val[j]! = x.val[j]!.val[i.val]!) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro j it it' ⟨_, s⟩ hj e ⟨rfl, hs⟩
    have hj : j.val < 8 := hj
    simp only [node.NodeLanes.lane_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, rfl, fun k hk => ?_⟩
    rw [a_post, get_set _ _ _ hj]; split_ifs with c
    · subst c; simp [*]
    · exact hs k (by omega)
  · rintro it it' ⟨_, s⟩ e ⟨rfl, hs⟩
    simp only [node.NodeLanes.lane_loop.body, e, bind_tc_ok]
    exact WP.spec_ok _ |>.2 ⟨_, rfl, array_ext fun j hj => by rw [lane_get _ _ hj, hs j hj]⟩
@[step] theorem set_lane_spec (x : Wide 8#usize) (i : Usize) (y : Words 8#usize) (h : i.val < 16) :
    node.NodeLanes.set_lane x i y ⦃ z => ∀ k, lane z k = if k = i.val then y else lane x k ⦄ := by
  unfold node.NodeLanes.set_lane node.NodeLanes.set_lane_loop
  refine index_loop (σ := Wide 8#usize × Words 8#usize) _ (fun n s => s.2 = y ∧ ∀ j < 8, ∀ k,
    s.1.val[j]!.val[k]! = if j < n ∧ k = i.val then y.val[j]! else x.val[j]!.val[k]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' ⟨s, _⟩ hj e ⟨rfl, hs⟩
    have hj : j.val < 8 := hj
    simp only [node.NodeLanes.set_lane_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, rfl, fun m hm k => ?_⟩
    have := hs m hm k
    dsimp only at this ⊢
    rw [index_mut_back_post, get_set _ _ _ hj]; split_ifs with c c' c'
    · subst c; rw [a_post, get_set _ _ _ h, if_pos c'.2]; simp [*]
    · subst c; rw [a_post, get_set _ _ _ h, if_neg (by omega)]; rw [if_neg (by omega)] at this; rw [← this]; simp [*]
    · rw [this, if_pos (by omega)]
    · rw [this, if_neg (by omega)]
  · rintro it it' ⟨s, _⟩ e ⟨rfl, hs⟩
    simp only [node.NodeLanes.set_lane_loop.body, e, bind_tc_ok]
    refine WP.spec_ok _ |>.2 ⟨_, rfl, fun k => array_ext fun j hj => ?_⟩
    rw [lane_get _ _ hj, hs j hj k]; by_cases c : k = i.val
    · rw [if_pos ⟨hj, c⟩, if_pos c]
    · rw [if_neg (c ·.2), if_neg c, lane_get _ _ hj]
@[step] theorem counting_spec (a d : U32) (h : a.val + 15 * d.val < 2 ^ 32) :
    node.Lanes.counting a d ⦃ y => ∀ i < 16, y.val[i]!.val = a.val + i * d.val ⦄ := by
  unfold node.Lanes.counting node.Lanes.counting_loop
  simp only [then_ok]
  have := lanes_val
  refine index_loop _ (fun k (s : Words 16#usize) => ∀ j < k, s.val[j]!.val = a.val + j * d.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' s hj e hs
    simp only [node.Lanes.counting_loop.body, e, bind_tc_ok]
    have hj : j.val < 16 := by omega
    have := Nat.mul_le_mul_right d.val (show j.val ≤ 15 by omega)
    step as ⟨i, hi⟩
    have hi : i.val = j.val := by scalar_tac
    step*
    refine ⟨_, rfl, fun k hk => ?_⟩
    rw [a_post, get_set _ _ _ hj]; split_ifs with c
    · rw [i2_post, i1_post, hi, c]
    · exact hs k (by omega)
  · intro it it' s e hs
    simp only [node.Lanes.counting_loop.body, e, bind_tc_ok]
    exact WP.spec_ok _ |>.2 ⟨_, rfl, fun i hi => hs i (this.symm ▸ hi)⟩
@[step] theorem append_lanes_spec (x : node.Node node.Lanes) (n : Usize) (v : Row) (h : n.val ≤ 16)
    (hv : v.val.length + 16 ≤ Usize.max) :
    node.NodeLanes.append_lanes x n v ⦃ r => r.val = v.val ++ (List.range n.val).map (lane x) ⦄ := by
  unfold node.NodeLanes.append_lanes node.NodeLanes.append_lanes_loop
  refine index_loop _ (fun k (r : Row) => r.val = v.val ++ (List.range k).map (lane x)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro j it it' s hj e hs
    simp only [node.NodeLanes.append_lanes_loop.body, e, bind_tc_ok]
    have : s.val.length < Usize.max := by have : j.val < n.val := hj; simp [hs]; omega
    have : j.val < 16 := by have : j.val < n.val := hj; omega
    step as ⟨y, hy⟩
    step as ⟨r, hr⟩
    exact ⟨_, rfl, by simp [hr, hy, hs, List.range_succ]⟩
  · intro it it' s e hs
    simp only [node.NodeLanes.append_lanes_loop.body, e, bind_tc_ok]
    exact WP.spec_ok _ |>.2 ⟨_, rfl, hs⟩
end VrfRefine.TableVrf
