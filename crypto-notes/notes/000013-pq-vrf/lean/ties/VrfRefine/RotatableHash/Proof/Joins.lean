import VrfRefine.RotatableHash.Proof.Text
/-! # Each function reads the stream of its point -/
namespace VrfRefine.RotatableHash
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow rotatable_hash Vrf.Transparency.Bytes Vrf.Math
open Rust (bytes nats byte nextOf Span index_loop)
open Common (Bytes)
open Rotatable
open Primitives (Gives Took)
open Refine.Mldsa (read)
open Fips204.Keccak (shake128 shake256)
variable {M : Bytes} {f : ℕ → Fin 256} {i : ℕ}

@[step] theorem new_spec (s) : hash.Text.new s ⦃ r => Says r (bytes s.val) ⦄ :=
  spec_bind Primitives.shake256_spec fun _ h => spec_bind (Primitives.with_spec _ s h) fun _ h => (spec_ok _).2 h
@[step] theorem finish_spec (t) (h : Says t M) : hash.Text.finish t ⦃ s => Gives s (shake256 (M ++ [41])) 0 ⦄ := by
  unfold hash.Text.finish; simp only [lift, bind_tc_ok]
  exact spec_bind (Primitives.with_spec _ _ h) fun _ h => Primitives.finish_spec _ h
theorem read_add (f : ℕ → Fin 256) (i m n : ℕ) : read f i (m + n) = read f i m ++ read f (i + m) n := by
  simp [Refine.Mldsa.read, List.ofFn_add, Nat.add_assoc]
theorem read_length (f : ℕ → Fin 256) (i n : ℕ) : (read f i n).length = n := List.length_ofFn
@[step] theorem read_number_spec (s) (h : Gives s f i) :
    hash.read_number s ⦃ r t => r.val = number (read f i 16) ∧ Gives t f (i + 16) ⦄ := by
  unfold hash.read_number
  step as ⟨a, t, h1, h2⟩
  simp only [lift, bind_tc_ok, spec_ok, uncurry'_pair]
  exact ⟨(Rust.u128_from_le a).trans (congrArg number h1), h2⟩
theorem num_concat {l : List U64} {k : ℕ} (hl : l.length = k) (h : num l = number (read f i (8 * k))) {a : Array U8 8#usize}
    (ha : bytes a.val = read f (i + 8 * k) 8) : num (l ++ [core.num.U64.from_le_bytes a]) = number (read f i (8 * (k + 1))) := by
  rw [num_append, h, Nat.mul_succ, read_add, number_append, read_length, ← ha, hl, num_cons, Rust.u64_from_le, ← Nat.mul_assoc]
  rfl
@[step] theorem read_lanes_spec (s) (h : Gives s f 0) : hash.read_lanes s ⦃ r => num r.val = number (read f 0 40) ⦄ := by
  unfold hash.read_lanes hash.read_lanes_loop
  refine index_loop _ (fun k (x : _ × Array U64 5#usize) => Gives x.1 f (0 + 8 * k) ∧ num (x.2.val.take k) = number (read f 0 (8 * k)))
    _ _ _ _ (by simp) ⟨h, rfl⟩ ?_ ?_
  · rintro j it it' ⟨s, l⟩ hj e ⟨h1, h2⟩
    simp only [hash.read_lanes_loop.body, e, bind_tc_ok, lift]
    have hj : j.val < l.val.length := by simpa using hj
    step as ⟨a, t, a1, a2⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, a2, ?_⟩
    rw [hy, Array.set_val_eq, List.take_succ_eq_append_getElem (by simpa using hj), List.take_set_of_le le_rfl, List.getElem_set_self]
    exact num_concat (List.length_take_of_le hj.le) h2 a1
  · rintro it it' ⟨s, l⟩ e ⟨-, h⟩
    simp only [hash.read_lanes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
@[step] theorem read_words_spec (s) (n : Usize) (h : Gives s f i) :
    hash.read_words s n ⦃ r => r.val.length = n.val ∧ num r.val = number (read f i (8 * n.val)) ⦄ := by
  unfold hash.read_words hash.read_words_loop
  refine index_loop _ (fun k (x : _ × alloc.vec.Vec U64) => Gives x.1 f (i + 8 * k) ∧ x.2.val.length = k ∧
    num x.2.val = number (read f i (8 * k))) _ _ _ _ (by simp) ⟨h, rfl, rfl⟩ ?_ ?_
  · rintro j it it' ⟨s, l⟩ hj e ⟨h1, h2, h3⟩
    simp only [hash.read_words_loop.body, e, bind_tc_ok, lift] at *
    step as ⟨a, t, a1, a2⟩
    step as ⟨y, hy⟩
    exact ⟨_, rfl, a2, by simp [hy, h2], hy ▸ num_concat h2 h3 a1⟩
  · rintro it it' ⟨s, l⟩ e ⟨-, h⟩
    simp only [hash.read_words_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem out_shake {cap : ℕ} (z : Pt) (a n : ℕ) (h : 8 * a + 8 * n ≤ cap) :
    out (shake cap) z (8 * a) (8 * n) = number (read (stream z) a n) := eq_of_bit fun j => by
  rw [out, bit_field, shake, Fin.val_ofNat, bit_mod, bit_number, bit_number]
  by_cases c : j < 8 * n
  · rw [if_pos c, if_pos (by omega), List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by rw [read_length]; omega),
      show (8 * a + j) % 8 = j % 8 by omega]
    simp [Refine.Mldsa.read, show (8 * a + j) / 8 = a + j / 8 by omega]
  · rw [if_neg c, List.getD_eq_default _ _ (by rw [read_length]; omega)]; exact (bit_zero _).symm
theorem names : ascii "alpha" = [97, 108, 112, 104, 97] ∧ ascii "beta" = [98, 101, 116, 97] ∧
    ascii "directory" = [100, 105, 114, 101, 99, 116, 111, 114, 121] ∧ ascii "K" = [75] ∧ ascii "tree" = [116, 114, 101, 101] ∧
    ascii "leaf" = [108, 101, 97, 102] ∧ ascii "label" = [108, 97, 98, 101, 108] ∧ ascii "R" = [82] ∧
    ascii "inner" = [105, 110, 110, 101, 114] ∧ ascii "chi" = [99, 104, 105] ∧ decimal 1 = [49] ∧ decimal 2 = [50] ∧
    decimal 3 = [51] ∧ decimal 4 = [52] := by decide +kernel
/-- The text of z is M. -/
theorem at_text {cap : ℕ} {z : Pt} {a n x : ℕ} (hx : x = number (read (shake256 M) a n)) (h : 8 * a + 8 * n ≤ cap)
    (e : z.text = .inr M := by simp [Pt.text, Pt.args, Py.repr, Py.commas, ints, Name.text, names, wide, Fin.ext_iff, first, firstPt,
      Stmt.py, tail]) : x = out (shake cap) z (8 * a) (8 * n) := by
  rw [out_shake z a n h, hx, stream, e]; rfl

variable {cap : ℕ} (hc : 384 ≤ cap)
include hc
theorem alpha (s y) : hash.alpha s y ⦃ r => num r.val = out (shake cap) (.alpha (s.val, num y.val)) 0 320 ⦄ := by
  unfold hash.alpha; simp only [lift, bind_tc_ok]
  step; step; step; step as ⟨r, h⟩
  exact at_text h (by omega)
theorem beta (s y) : hash.beta s y ⦃ r => num r.val = out (shake cap) (.beta (s.val, num y.val)) 0 320 ⦄ := by
  unfold hash.beta; simp only [lift, bind_tc_ok]
  step; step; step; step as ⟨r, h⟩
  exact at_text h (by omega)
theorem input (x) : hash.input x ⦃ r => num r.val = out (shake cap) (.input (bytes x.val)) 0 320 ⦄ := by
  unfold hash.input; simp only [lift, bind_tc_ok]
  step; step; step; step as ⟨r, h⟩
  exact at_text h (by omega)
theorem seed (s) : hash.seed_point s ⦃ r => num r.val = out (shake cap) (.seed s.val) 0 320 ⦄ := by
  unfold hash.seed_point; simp only [lift, bind_tc_ok]
  step; step; step; step as ⟨r, h⟩
  exact at_text h (by omega)
theorem tree (σ p s) : hash.tree σ p s ⦃ r => nats r.val = [0, 128].map (out (shake cap) (.tree σ.val p.val s.val) · 128) ⦄ := by
  unfold hash.tree; simp only [lift, bind_tc_ok]
  step; step; step; step; step as ⟨a, _, h, _⟩; step as ⟨b, _, h', _⟩
  exact congrArg₂ ([·, ·]) (at_text h (by omega)) (at_text h' (by omega))
theorem leaf (σ p s) (n : Usize) (h : 256 + 64 * n.val ≤ cap) : hash.leaf σ p s n ⦃ c t =>
    dig c = out (shake cap) (.leaf σ.val p.val s.val) 0 256 ∧ t.val.length = n.val ∧
    num t.val = out (shake cap) (.leaf σ.val p.val s.val) 256 (64 * n.val) ⦄ := by
  unfold hash.leaf; simp only [lift, bind_tc_ok]
  step; step; step; step; step as ⟨a, _, h, _⟩; step as ⟨b, l, h'⟩
  refine ⟨at_text (congrArg number h) (by simp; omega), l, ?_⟩
  rw [show 64 * n.val = 8 * (8 * n.val) by omega]
  exact at_text h' (by simp; omega)
omit hc in
theorem label (σ e) (l : Slice U64) (n : Usize) (hl : Short l.val) (h : 64 * n.val ≤ cap) : hash.label σ e l n ⦃ t =>
    t.val.length = n.val ∧ num t.val = out (shake cap) (.label σ.val e.val (num l.val)) 0 (64 * n.val) ⦄ := by
  unfold hash.label; simp only [lift, bind_tc_ok]
  step; step; step; step; step as ⟨b, l, h'⟩
  rw [show 64 * n.val = 8 * (8 * n.val) by omega]
  exact ⟨l, at_text h' (by omega)⟩
theorem key (s y f) (hf : Fits f) :
    hash.first_of_key s y (here f) ⦃ d => dig d = out (shake cap) (first (.key (s.val, num y.val)) f) 0 256 ⦄ := by
  unfold hash.first_of_key; simp only [lift, bind_tc_ok]
  step; step; step; step; step as ⟨a, _, h, _⟩
  exact at_text (congrArg number h) (by simp; omega)
theorem lookup (s y l f) (hf : Fits f) : hash.first_of_lookup s y l (here f)
    ⦃ d => dig d = out (shake cap) (first (.lookup (s.val, num y.val) (pairs l.val)) f) 0 256 ⦄ := by
  unfold hash.first_of_lookup hash.first_of_lookup_loop; simp only [lift, bind_tc_ok]
  step; step; step as ⟨t, ht⟩
  refine spec_bind (commas_loop _ l.val (fun x => pair (num x.val[0]!.val, num x.val[1]!.val)) _ (by simp) _ ht ?_
    fun _ _ _ e => by simp [hash.first_of_lookup_loop.body, e]) fun t2 h2 => ?_
  · intro i it it' t M hi e h
    simp only [hash.first_of_lookup_loop.body, e, bind_tc_ok, lift]
    have := fun a : Array U64 5#usize => short a
    step; step; step; step as ⟨a, _⟩; have := short a; step; step; step; step as ⟨b, _⟩; have := short b; step; step as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    convert hr using 1
    simp [pair, Py.repr, Py.commas, Fin.ext_iff, *]
  step; step; step; step as ⟨a, _, h, _⟩
  exact at_text (congrArg number h) (by simp; omega) (by
    simp [Pt.text, Pt.args, Py.repr, Py.commas, names, Fin.ext_iff, first, firstPt, Stmt.py, tail, pairs, Function.comp_def])
theorem shard (s y c r f) (hf : Fits f) : hash.first_of_shard s y c r (here f) ⦃ d => dig d = out (shake cap) (first
    (.shard (s.val[0]!.val, num y.val[0]!.val) (s.val[1]!.val, num y.val[1]!.val) (dig c) (bytes r.val)) f) 0 256 ⦄ := by
  unfold hash.first_of_shard; simp only [lift, bind_tc_ok]
  iterate 15 step
  step as ⟨a, _, h, _⟩
  subst_vars
  exact at_text (congrArg number h) (by simp; omega)
theorem line (h r i) : hash.line h r i ⦃ x => x.val = out (shake cap) (.line (dig h) r.val i.val) 0 128 ⦄ := by
  unfold hash.line; simp only [lift, bind_tc_ok]
  iterate 7 step
  step as ⟨a, _, h, _⟩
  exact at_text h (by omega)
theorem second (h α β) : hash.second h α β ⦃ d => dig d = out (shake cap) (.second (dig h) (nats α.val) (nats β.val)) 0 256 ⦄ := by
  unfold hash.second; simp only [lift, bind_tc_ok]
  iterate 7 step
  step as ⟨a, _, h, _⟩
  exact at_text (congrArg number h) (by simp; omega)
theorem inner (h m) : hash.inner h m ⦃ c d => c.val = out (shake cap) (.inner (dig h) (nats m.val)) 0 128 ∧
    dig d = out (shake cap) (.inner (dig h) (nats m.val)) 128 256 ⦄ := by
  unfold hash.inner hash.inner_loop; simp only [lift, bind_tc_ok]
  step; step; step as ⟨t, ht⟩
  refine spec_bind (commas_loop _ m.val (fun x => .int x.val) _ (by simp) _ ht ?_
    fun _ _ _ e => by simp [hash.inner_loop.body, e]) fun t2 h2 => ?_
  · intro i it it' t M hi e h
    simp only [hash.inner_loop.body, e, bind_tc_ok]
    step; step as ⟨v, hv⟩; step as ⟨r, hr⟩
    exact ⟨_, rfl, hv ▸ hr⟩
  refine spec_bind (show _ ⦃ r => Says r (_ ++ if m.val.length = 1 then [44] else []) ⦄ by
    split
    · rw [if_pos (by scalar_tac)]; exact put_spec _ _ h2
    · rw [if_neg (by scalar_tac), List.append_nil]; exact (spec_ok _).2 h2) fun t3 h3 => ?_
  step; step; step as ⟨a, _, h, _⟩; step as ⟨b, _, h', _⟩
  refine (fun e => ⟨at_text h (by omega) e, at_text (congrArg number h') (by simp; omega) e⟩) ?_
  by_cases c : m.val.length = 1 <;> simp [Pt.text, Pt.args, Py.repr, Py.commas, ints, Name.text, names, Fin.ext_iff, nats, c,
    Function.comp_def]
theorem weight (h i) : hash.weight h i ⦃ x => x.val = out (shake cap) (.weight (dig h) i.val) 0 128 ⦄ := by
  unfold hash.weight; simp only [lift, bind_tc_ok]
  iterate 5 step
  step as ⟨a, _, h, _⟩
  exact at_text h (by omega)
theorem third (h a) : hash.third h a ⦃ d => dig d = out (shake cap) (.third (dig h) (nats a.val)) 0 256 ⦄ := by
  unfold hash.third; simp only [lift, bind_tc_ok]
  iterate 5 step
  step as ⟨a, _, h, _⟩
  exact at_text (congrArg number h) (by simp; omega)
theorem last (h c) : hash.last h c ⦃ r => nats r.val = [0, 128].map (out (shake cap) (.last (dig h) c.val) · 128) ⦄ := by
  unfold hash.last; simp only [lift, bind_tc_ok]
  iterate 5 step
  step as ⟨a, _, h, _⟩; step as ⟨b, _, h', _⟩
  exact congrArg₂ ([·, ·]) (at_text h (by omega)) (at_text h' (by omega))
theorem circuit (ns o) : hash.circuit ns o ⦃ d => dig d = out (shake cap) (.circuit (ns.val.map node) (nats o.val)) 0 256 ⦄ := by
  unfold hash.circuit hash.circuit_loop; simp only [lift, bind_tc_ok]
  step as ⟨t, ht⟩
  refine spec_bind (commas_loop _ ns.val (fun x => .tup (ints [(node x).kind, (node x).left, (node x).right, (node x).depth])) _
    (by simp) _ ht ?_ fun _ _ _ e => by simp [hash.circuit_loop.body, e]) fun t2 h2 => ?_
  · intro i it it' t M hi e h
    simp only [hash.circuit_loop.body, e, bind_tc_ok, lift]
    step; step; step as ⟨a, ha⟩; step; step as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    have : nats a.val = [(node a).kind, (node a).left, (node a).right, (node a).depth] := by
      obtain ⟨w, x, y, z, e⟩ : ∃ w x y z, a.val = [w, x, y, z] := List.length_eq_four.1 a.property
      simp [node, nats, e]
    convert hr using 1
    simp [← ha, this, Py.repr, Fin.ext_iff, ints]
  iterate 4 step
  step as ⟨a, _, h, _⟩
  exact at_text (congrArg number h) (by simp; omega) (by simp [Pt.text, Pt.args, Py.repr, Py.commas, Fin.ext_iff, Function.comp_def])
theorem rows (l) : hash.rows l ⦃ d => dig d = out (shake cap) (.rows (l.val.flatMap fun r => le 80 (num r.val))) 0 256 ⦄ := by
  unfold hash.rows hash.rows_loop0
  step as ⟨x, hx⟩
  refine spec_bind (each_loop _ (fun k x => Took x 168 ((l.val.take k).flatMap fun r => le 80 (num r.val))) _ _ _ (by simp) hx ?_
    fun _ _ _ e => by simp [hash.rows_loop0.body, e]) fun x hx => ?_
  · intro i it it' x hi e h
    simp only [hash.rows_loop0.body, e, bind_tc_ok, lift, hash.rows_loop0_loop0]
    have hi : i.val < l.val.length := by simpa using hi
    refine spec_bind (Rust.fill_loop _ (fun j (b : U8) => b.val = field (num l.val[i.val].val) (8 * j) 8) _ _ _ (by simp) (by simp) ?_
      fun _ _ _ e => by simp [hash.rows_loop0_loop0.body, e]) fun b ⟨hb, _⟩ => ?_
    · intro j it it' b _ hj e _ _
      simp only [hash.rows_loop0_loop0.body, e, bind_tc_ok, lift]
      step as ⟨q, hq⟩; step as ⟨a, ha⟩; step as ⟨w, hw⟩; step as ⟨r, hr⟩; step as ⟨s, hs⟩; step as ⟨y, hy, _⟩; step as ⟨c, hc⟩
      refine ⟨_, ?_, congrArg _ (congrArg _ hc)⟩
      rw [UScalar.cast_val_eq, hy, hw, ← getElem!_pos, num_word, Nat.shiftRight_eq_div_pow, ← ha]
      exact (field_field _ _ _ _ 8 (by omega)).trans (by congr 1; omega)
    · step as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton]
      convert hy
      refine List.ext_getElem (by simp) fun j h h' => Fin.ext ?_
      have h : j < 80 := by simpa using h
      have := hb j (by simp) h
      rw [getElem!_pos b.val j (by simpa using h)] at this
      simp [le, bytes, this, field, pow_mul]
  step; step as ⟨a, _, h, _⟩
  rw [show out _ _ 0 256 = _ from out_shake _ 0 32 (by omega), dig, h]
  simp only [Slice.len_val, Slice.length, List.take_length]; rfl
theorem computes : Computes crate (shake cap) :=
  ⟨alpha hc, beta hc, input hc, seed hc, tree hc, fun σ p s n _ => leaf hc σ p s n, label, key hc, lookup hc, shard hc, line hc,
    second hc, inner hc, weight hc, third hc, last hc, circuit hc, rows hc⟩
end VrfRefine.RotatableHash
