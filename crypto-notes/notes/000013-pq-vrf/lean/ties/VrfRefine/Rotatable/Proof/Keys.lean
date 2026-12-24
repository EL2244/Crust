import VrfRefine.Rotatable.Proof.Call
/-! # Keys, and the constraints of their openings -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats index_loop)
open Common (Bytes)
set_option exponentiation.threshold 400
set_option maxRecDepth 4000
variable {cap : ℕ} {g : Table cap} [X : Ext] {long : Bool} {R : Type} {I : vole.ring.Ring R} {v : R → K} {deg : R → ℕ}

omit X
theorem try_run {T E : Type} : (∀ v : T, core.result.Result.Insts.CoreOpsTry.branch (E := E) (.Ok v) = ok (.Continue v)) ∧
    (∀ e : E, core.result.Result.Insts.CoreOpsTry.branch (T := T) (.Err e) = ok (.Break (.Err e))) ∧ ∀ e : E,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame E) (.Err e) =
      ok (.Err e) := ⟨fun _ => rfl, fun _ => rfl, fun _ => bind_tc_ok ..⟩
theorem val_hash (n : ℕ) (z : Pt) : val g (H n z) = out g z 0 n := by simp [H, out, Bytes.field]
theorem keyBits_range (long : Bool) : 128 ≤ keyBits long ∧ keyBits long ≤ 136 := by have := keyBits_eq long; omega
theorem val_pub (seed : U128) (c : F320) : val g (pub seed.val c) =
    let α := el (out g (.alpha (seed.val, num320 c)) 0 320)
    ⟨seed.val.bodd, word 127 (seed.val / 2), c, el (out g (.seed seed.val) 0 320),
      open Classical in if e : α = 0 then 1 else .mk0 α e, el (out g (.beta (seed.val, num320 c)) 0 320)⟩ := by
  simp only [pub, val_bind, val_pure, val_hash, Nat.mod_eq_of_lt (show seed.val < 2 ^ 128 from seed.bv.isLt)]
section
variable {pk : keys.PublicKey} {p : Pub} (h : IsPub g long pk p)
include h
theorem IsPub.odd : p.odd = pk.seed.val.bodd := by rw [h.model, val_pub]
theorem IsPub.image : p.c = e320 pk.image := by rw [h.model, val_pub]
theorem IsPub.point : p.h = el (out g (.seed pk.seed.val) 0 320) := by rw [h.model, val_pub]
theorem pair_eq : Pub.pair p = (pk.seed.val, num pk.image.val) := by
  have lt : pk.seed.val < 2 ^ 128 := pk.seed.bv.isLt
  have := Nat.bodd_add_div2 pk.seed.val
  rw [h.model, val_pub, Pub.pair, num320_e320]
  refine Prod.ext ?_ rfl
  show 2 * (pk.seed.val / 2 % 2 ^ 127) + pk.seed.val.bodd.toNat = pk.seed.val
  rw [Nat.div2_val] at this; omega
theorem parity_spec : keys.PublicKey.parity pk ⦃ r => r = parity p.odd ⦄ := by
  have e : (pk.seed &&& 1#u128).val = p.odd.toNat := by
    rw [UScalar.val_and, h.odd, show (1#u128 : U128).val = 1 from rfl, Nat.and_one_is_mod, Nat.mod_two_of_bodd]
  simp only [keys.PublicKey.parity, lift, bind_tc_ok]
  generalize p.odd = b at e
  cases b
  · rw [if_pos (UScalar.eq_of_val_eq e)]; exact (spec_ok _).2 rfl
  · rw [if_neg fun c => by rw [c] at e; cases e]; exact (spec_ok _).2 rfl
end
theorem IsSecret.isKey {sk k} (h : IsSecret g long sk k) : IsKey long sk.key k.1 := ⟨h.size, h.key⟩
@[step] theorem element_spec (y : keys.Label) :
    keys.Label.element y ⦃ r => e320 r = lab y ∧ num r.val = number (bytes y.val) ⦄ :=
  spec_mono (from_bytes320_spec y) fun r hr => ⟨by rw [e320, hr, lab], hr⟩
theorem el_le (x : ℕ) : el (number (le 40 x)) = el x := by
  rw [show number (le 40 x) = x % 256 ^ 40 from Rust.number_le 40 x, show 256 ^ 40 = 2 ^ 320 by norm_num, el_mod]
theorem between_spec {pk p pk' p'} (h : IsPub g long pk p) (h' : IsPub g long pk' p') : keys.Affine.between pk.mask pk'.mask
    ⦃ r => e320 r.factor = (remask p p').1 ∧ e320 r.offset = (remask p p').2 ⦄ := by
  unfold keys.Affine.between
  refine spec_bind (invert320_spec _) fun a ha => spec_bind (mul320_spec _ _) fun b hb => spec_bind (mul320_spec _ _) fun c hc => ?_
  refine spec_bind (add320_spec _ _) fun d hd => (spec_ok _).2 ?_
  have : e320 b = (remask p p').1 := by rw [hb, ha, e320, e320, h.factor, h'.factor]; simp [remask, div_eq_mul_inv]
  exact ⟨this, by rw [hd, hc, this, e320, e320, h.offset, h'.offset]; rfl⟩
theorem apply_spec (m : keys.Affine) (x) : keys.Affine.apply m x ⦃ r => e320 r = e320 m.factor * e320 x + e320 m.offset ⦄ := by
  unfold keys.Affine.apply
  exact spec_bind (mul320_spec _ _) fun a ha => spec_mono (add320_spec _ _) fun r hr => by rw [hr, ha]
@[step] theorem lifted_bits_spec : ascon.constraints.lifted_key_bits (size long) ⦃ r => r.val = keyBits long + 64 ⦄ := by
  have ⟨_, _⟩ := keyBits_range long
  unfold ascon.constraints.lifted_key_bits
  step*
@[step] theorem witness_bits_spec : keys.key_witness_bits (size long) ⦃ r => r.val = stringBits long ⦄ := by
  have ⟨_, _⟩ := keyBits_range long
  unfold keys.key_witness_bits ascon.constraints.MIDPOINT_BITS stringBits
  step*
theorem label_of_point_spec {sk k} (h : IsSecret g long sk k) (x) : keys.SecretKey.label_of_point sk x
    ⦃ y => lab y = if k.2.odd then (Nets.E k.1).symm (e320 x) else Nets.E k.1 (e320 x) ⦄ := by
  unfold keys.SecretKey.label_of_point
  refine spec_bind (parity_spec h.pub) fun r hr => ?_
  subst hr
  cases k.2.odd
  · refine spec_bind (encrypt_spec h.isKey x) fun y hy => spec_bind (to_bytes320_spec y) fun b hb => (spec_ok _).2 ?_
    rw [lab, hb, el_le]; exact hy
  · refine spec_bind (decrypt_spec h.isKey x) fun y hy => spec_bind (to_bytes320_spec y) fun b hb => (spec_ok _).2 ?_
    rw [lab, hb, el_le]; exact hy
theorem point_of_label_spec {sk k} (h : IsSecret g long sk k) (y) : keys.SecretKey.point_of_label sk y
    ⦃ x => e320 x = if k.2.odd then Nets.E k.1 (lab y) else (Nets.E k.1).symm (lab y) ⦄ := by
  unfold keys.SecretKey.point_of_label
  refine spec_bind (parity_spec h.pub) fun r hr => ?_
  subst hr
  cases k.2.odd
  · exact spec_bind (element_spec y) fun a ha => spec_mono (decrypt_spec h.isKey a) fun b hb => by rw [hb, ha.1]; rfl
  · exact spec_bind (element_spec y) fun a ha => spec_mono (encrypt_spec h.isKey a) fun b hb => by rw [hb, ha.1]; rfl

/-! ## Constraints -/
theorem read_lt {β : Type} [Zero β] {n : ℕ} (x : Fin n → β) {i : ℕ} (h : i < n) : read x i = x ⟨i, h⟩ := dif_pos h
theorem read_ge {β : Type} [Zero β] {n : ℕ} (x : Fin n → β) {i : ℕ} (h : ¬ i < n) : read x i = 0 := dif_neg h
theorem read_nth {n : ℕ} (l : List R) {i : ℕ} (h : i < n) : read (fun k : Fin n => nth v l k) i = nth v l i := dif_pos h
theorem St.slice {l m : List R} {a n b c : ℕ} (e : m = (l.drop a).take 320) (hl : a + 320 ≤ l.length) (hd : ∀ x ∈ l, deg x ≤ 1)
    (hn : b + 320 ≤ n) (hc : c + b = a) : St v deg 1 m (stateAt (fun k : Fin n => nth v l (c + k)) b) := by
  have len : m.length = 320 := by simp [e]; omega
  refine (len ▸ Graph.self (mem_slice e hd)).mono fun i hi => ⟨?_, le_rfl⟩
  obtain ⟨i, j, rfl⟩ := split320 hi
  rw [fl_at', nth_slice e hi, stateAt, Bytes.read, dif_pos (by omega)]
  congr 1; dsimp only; omega
/-- The words of a key among the values l, whose first part is m. -/
theorem words_eq {l m : List R} (e : m = (l.drop 0).take (keyBits long + 64)) (x : Lifted long → K) (hx : ∀ k, x k = nth v l k) :
    ![laneAt v m 0, laneAt v m 64, laneAt v m 192] = keyWords x ∧ laneAt v m 128 = fun j => read x (128 + j.val) := by
  have hk := keyBits_eq long
  have ⟨_, _⟩ := keyBits_range long
  obtain rfl : x = fun k : Lifted long => nth v l k := funext hx
  have part (a) (h : a + 64 ≤ 192) : laneAt v m a = fun j => read (fun k : Lifted long => nth v l k) (a + j.val) := funext fun j => by
    have := j.val_lt
    rw [laneAt, nth_slice e (by omega), read_nth _ (by omega), zero_add]
  refine ⟨?_, part _ (by omega)⟩
  rw [part 0 (by omega), part 64 (by omega), keyWords]
  simp only [zero_add]
  congr 3
  funext j
  have := j.val_lt
  unfold keyBits at e hk
  split
  · rw [laneAt, nth_slice e (by omega), read_nth _ (by unfold keyBits; omega), zero_add]
  · exact nth_of_le (by rw [e, List.length_take]; omega)
theorem push_key_bits_spec (hI : Graded I v deg) (w : Slice R) (hw : w.val.length = keyBits long + 64) (o : alloc.vec.Vec R)
    (ho : o.val.length ≤ 2 ^ 26) : ascon.constraints.push_key_bits I w o
      ⦃ o' => o'.val = o.val ++ w.val.take 128 ++ w.val.drop 192 ⦄ := by
  have hk := keyBits_eq long
  have ⟨_, _⟩ := keyBits_range long
  have := Rust.usize_big
  unfold ascon.constraints.push_key_bits
  step as ⟨a, ha, la⟩
  refine spec_bind (Rust.extend_spec' _ hI.copy o a (by simp at la; omega)) fun o1 h1 => ?_
  step as ⟨b, hb, lb⟩
  refine spec_mono (Rust.extend_spec' _ hI.copy o1 b (by simp at la lb; simp [h1]; omega)) fun o2 h2 => ?_
  simp [h2, h1, ha, hb, List.slice]

/-! ## Witnesses -/
theorem put_midpoint_spec {key k} (h : IsKey long key k) (w : Slice U64) (a : Usize) (x) (hw : a.val + 320 ≤ 64 * w.val.length)
    (ha : a.val ≤ 2 ^ 26) : ascon.constraints.Key.put_midpoint key w a x ⦃ r => r.val.length = w.val.length ∧
      num r.val = num w.val ^^^ numb Fin.val (fun n : Fin 320 => flat (fun _ => middle k (e320 x)) n) * 2 ^ a.val ⦄ := by
  have := Rust.usize_big
  unfold ascon.constraints.Key.put_midpoint vrf_primitives.ascon.ROUNDS ascon.constraints.MIDPOINT_BITS
  step as ⟨n, hn⟩
  refine spec_bind (rounds_spec h x n (by omega)) fun m hm => ?_
  simp only [lift, bind_tc_ok]
  refine spec_mono (put_all_spec w a _ _ hw (by simp; omega) (by simp)) fun r hr => ⟨hr.1, ?_⟩
  rw [hr.2, Rust.to_slice_val]
  refine congrArg (fun y => _ ^^^ y * _) (eq_of_bit fun i => ?_)
  rw [bit_mod, bit_key, Bytes.read]
  by_cases c : i < 320
  · rw [if_pos (by simpa), dif_pos c, flat_low _ c, ← fl_e320 m c, hm, show n.val = 6 by omega]; rfl
  · rw [if_neg (by simpa using c), dif_neg c]
theorem put_lifted_spec {key k} (h : IsKey long key k) (w : Slice U64) (a : Usize) (hw : a.val + (keyBits long + 64) ≤ 64 * w.val.length)
    (ha : a.val ≤ 2 ^ 26) : ascon.constraints.Key.put_lifted key w a ⦃ r => r.val.length = w.val.length ∧ ∃ x,
      num r.val = num w.val ^^^ x * 2 ^ a.val ∧ ∀ n, bit x n = if n < 128 then read k n else
        if n < 192 then read k (n - 128) * read k (n - 64) else if n < keyBits long + 64 then read k (n - 64) else 0 ⦄ := by
  have := Rust.usize_big
  have hk := keyBits_eq long
  have ⟨_, _⟩ := keyBits_range long
  unfold ascon.constraints.Key.put_lifted
  step as ⟨k1, e1⟩
  step as ⟨k2, e2⟩
  step as ⟨k3, e3⟩
  simp only [lift, bind_tc_ok, h.size]
  step as ⟨n, hn⟩
  refine spec_mono (put_all_spec w a _ n (by omega) (by omega) (by simp; omega)) fun r hr => ⟨hr.1, _, hr.2, fun i => ?_⟩
  have b1 := fun j => h.bit 0 j
  have b2 := fun j => h.bit 1 j
  have b3 := fun j => h.bit 2 j
  rw [getElem!_pos _ _ (by simp)] at b1 b2 b3
  rw [← e1] at b1; rw [← e2] at b2; rw [← e3] at b3
  have lt : i % 64 < 64 := by omega
  rw [bit_mod, bit_num, hn, Rust.to_slice_val]
  by_cases c : i < keyBits long + 64
  · rw [if_pos c, if_pos c]
    obtain c | c | c | c : i / 64 = 0 ∨ i / 64 = 1 ∨ i / 64 = 2 ∨ i / 64 = 3 := by omega
    · rw [c, if_pos (by omega)]; exact (b1 _ lt).trans (congrArg _ (by omega))
    · rw [c, if_pos (by omega)]; exact (b2 _ lt).trans (congrArg _ (by omega))
    · rw [c, if_neg (by omega), if_pos (by omega), show i - 128 = 64 * 0 + i % 64 by omega, show i - 64 = 64 * 1 + i % 64 by omega,
        ← b1 _ lt, ← b2 _ lt]
      show bit (k1.val &&& k2.val) _ = _
      simp only [bit, Nat.testBit_and]
      cases k1.val.testBit (i % 64) <;> cases k2.val.testBit (i % 64) <;> rfl
    · rw [c, if_neg (by omega), if_neg (by omega)]; exact (b3 _ lt).trans (congrArg _ (by omega))
  · rw [if_neg c, if_neg c, if_neg (by omega), if_neg (by omega)]

/-! ## The calls that hash -/
variable [X : Ext]
theorem seed_point_spec (hX : Computes X g) (s) : keys.seed_point s ⦃ r => e320 r = el (out g (.seed s.val) 0 320) ⦄ := by
  unfold keys.seed_point
  exact spec_bind (hX.seed s) fun r hr => (spec_ok _).2 (congrArg el hr)
theorem point_spec (hX : Computes X g) {pk p} (h : IsPub g long pk p) (s) : keys.PublicKey.point pk s
    ⦃ r => e320 r = p.α * val g (input (bytes s.val)) + p.β ⦄ := by
  unfold keys.PublicKey.point
  refine spec_bind (hX.input s) fun a ha => spec_mono (apply_spec _ _) fun r hr => ?_
  rw [hr, e320, e320, e320, h.factor, h.offset, ha, input, val_map, val_hash]
theorem new_pub_spec (hX : Computes X g) (s y) : keys.PublicKey.new (size long) s y
    ⦃ pk => IsPub g long pk (val g (pub s.val (e320 y))) ∧ pk.seed = s ∧ pk.image = y ⦄ := by
  unfold keys.PublicKey.new
  refine spec_bind (hX.alpha s y) fun a ha => spec_bind (is_zero320_spec a) fun b hb => ?_
  rw [e320, ha, ← num320_e320] at hb
  cases b <;> simp only [if_true, Bool.false_eq_true, if_false, bind_tc_ok]
  swap
  · have z := of_decide_eq_true hb.symm
    refine spec_bind (hX.beta s y) fun c hc => (spec_ok _).2 ⟨⟨rfl, rfl, ?_, by rw [val_pub, hc, num320_e320]⟩, rfl, rfl⟩
    simp only [val_pub, dif_pos z]; exact e320_one
  · have z := of_decide_eq_false hb.symm
    refine spec_bind (hX.beta s y) fun c hc => (spec_ok _).2 ⟨⟨rfl, rfl, ?_, by rw [val_pub, hc, num320_e320]⟩, rfl, rfl⟩
    simp only [val_pub, dif_neg z, Units.val_mk0]; rw [ha, num320_e320]
theorem new_secret_spec (hX : Computes X g) {key k} (h : IsKey long key k) (s) : keys.SecretKey.new (size long) key s
    ⦃ sk => IsSecret g long sk (val g (secret long k s.val)) ⦄ := by
  unfold keys.SecretKey.new
  refine spec_bind (seed_point_spec hX s) fun a ha => spec_bind (encrypt_spec h a) fun y hy => ?_
  refine spec_bind (new_pub_spec hX s y) fun pk ⟨hp, e, _⟩ => (spec_ok _).2 ?_
  have : val g (secret long k s.val) = (k, val g (pub s.val (e320 y))) := by
    simp only [secret, val_bind, val_map, val_hash, Nat.mod_eq_of_lt (show s.val < 2 ^ 128 from s.bv.isLt), hy, ha]
  rw [this]
  exact ⟨h.size, h.words, hp, by rw [val_pub, hy, ha]; rfl⟩
theorem check_opening_spec (hX : Computes X g) (_hc : 2 ^ 25 ≤ cap) (hI : Graded I v deg) {pk p} (h : IsPub g long pk p)
    (w : Slice R) (hw : w.val.length = stringBits long) (hd : ∀ a ∈ w.val, deg a ≤ 1) (o : alloc.vec.Vec R)
    (ho : o.val.length ≤ 2 ^ 26) : keys.PublicKey.check_opening I pk w o ⦃ o' => Appends v deg 704 o.val o'.val fun n =>
      if h : n < 704 then (keys long).keyCheck p ⟨n, h⟩ fun k : Lifted long => nth v w.val k else 0 ⦄ := by
  have hk := keyBits_eq long
  have ⟨_, _⟩ := keyBits_range long
  unfold keys.PublicKey.check_opening
  unfold stringBits at hw
  rw [h.size]
  step as ⟨n, hn⟩
  step as ⟨l, hl, ll⟩
  step as ⟨m, hm, lm⟩
  replace hl : l.val = (w.val.drop 0).take (keyBits long + 64) := by rw [hl, hn]; rfl
  replace ll : l.val.length = keyBits long + 64 := by simpa [hn] using ll
  refine spec_bind (check_lifting_spec hI l (by omega) (mem_slice hl hd) o (by omega)) fun o1 h1 => ?_
  refine spec_bind (seed_point_spec hX _) fun x hx => ?_
  have := h1.length
  have hs : St v deg 1 m.val (stateAt (fun k : Lifted long => nth v w.val (0 + k)) (keyBits long + 64)) :=
    St.slice (a := keyBits long + 64) (by rw [hm, hn, List.take_of_length_le (by simp; omega)]) (by omega) hd le_rfl (zero_add _)
  simp only [zero_add] at hs
  refine spec_mono (check_call_spec hI l (by omega) (mem_slice hl hd) x _ m hs o1 (by omega)) fun o2 h2 => ?_
  obtain ⟨e1, e2⟩ := words_eq hl (fun k : Lifted long => nth v w.val k) fun _ => rfl
  rw [e1, e2, la, la, hx, ← h.point, ← h.image] at h2
  refine Appends.trans (n := 64) (m := 640) (h1.congr fun i hi => ?_) (h2.congr fun i hi => ?_)
  · rw [dif_pos (by omega), nth_slice hl (by omega), nth_slice hl (by omega), nth_slice hl (by omega)]
    simp only [keys, hi, if_true, zero_add]
    rw [read_nth _ (by omega), read_nth _ (by omega), read_nth _ (by omega)]
  · rw [dif_pos (by omega)]
    simp only [keys, show ¬ 64 + i < 64 by omega, if_false, Nat.add_sub_cancel_left]
theorem put_witness_spec (hX : Computes X g) (_hc : 2 ^ 25 ≤ cap) {sk k} (h : IsSecret g long sk k) (w : Slice U64) (a : Usize)
    (hw : a.val + stringBits long ≤ 64 * w.val.length) (ha : a.val ≤ 2 ^ 25) : keys.SecretKey.put_witness sk w a
    ⦃ r => r.val.length = w.val.length ∧
      num r.val = num w.val ^^^ numb (fun i : Lifted long => i.val) ((keys long).fill k.2 k.1) * 2 ^ a.val ⦄ := by
  have hk := keyBits_eq long
  have ⟨_, _⟩ := keyBits_range long
  unfold keys.SecretKey.put_witness
  unfold stringBits at hw
  refine spec_bind (put_lifted_spec h.isKey w a (by omega) (by omega)) fun w1 ⟨l1, x, h1, hx⟩ => ?_
  rw [h.pub.size]
  step as ⟨n, hn⟩
  step as ⟨m, hm⟩
  refine spec_bind (seed_point_spec hX _) fun y hy => ?_
  refine spec_mono (put_midpoint_spec h.isKey w1 m y (by omega) (by omega)) fun r hr => ⟨hr.1.trans l1, ?_⟩
  rw [hr.2, h1, Nat.xor_assoc, hy, ← h.pub.point, hm, hn]
  refine congrArg (_ ^^^ ·) (eq_of_bit fun i => ?_)
  rw [bit_xor, VrfRefine.Rotatable.bit_mul_pow, VrfRefine.Rotatable.bit_mul_pow, VrfRefine.Rotatable.bit_mul_pow]
  by_cases c : a.val ≤ i
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le c
    rw [if_pos c, if_pos c, Nat.add_sub_cancel_left, hx, bit_key, Nat.add_sub_add_left]
    refine Eq.trans ?_ (bit_key (n := keyBits long + 64 + 320) _ j).symm
    by_cases c1 : j < keyBits long + 64
    · rw [if_neg (c := _ ≤ _) (by omega), add_zero]
      refine Eq.trans ?_ (read_lt _ (by omega)).symm
      simp only [keys, c1, if_true]
    · rw [if_neg (by omega), if_neg (by omega), if_neg c1, if_pos (by omega), zero_add]
      by_cases c2 : j < keyBits long + 64 + 320
      · rw [read_lt _ (by omega)]
        refine Eq.trans ?_ (read_lt _ c2).symm
        simp only [keys, c1, show ¬ j < 128 by omega, show ¬ j < 192 by omega, if_false]
      · rw [read_ge _ (by omega)]; exact (read_ge _ c2).symm
  · rw [if_neg c, if_neg c, if_neg (by omega), add_zero]
end VrfRefine.Rotatable
