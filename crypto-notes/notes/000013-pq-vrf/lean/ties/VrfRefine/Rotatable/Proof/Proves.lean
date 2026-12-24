import VrfRefine.Rotatable.Proof.Verifies
/-! # The provers of direct proofs -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats index_loop)
open Common (Bytes)
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
variable {cap : ℕ} {g : Table cap} {long : Bool} {n : ℕ}

theorem numb_part {ι : Type} [Fintype ι] {pos : ι → ℕ} (h : pos.Injective) (v : Bits ι) {a m : ℕ} (e : Fin m → ι)
    (he : ∀ j, pos (e j) = a + j) : numb Fin.val (fun j => v (e j)) = field (numb pos v) a m % 2 ^ m := eq_of_bit fun i => by
  rw [bit_key, bit_mod, bit_field]
  by_cases c : i < m
  · rw [if_pos c, if_pos c, read_lt _ c, ← bit_numb h v, he]
  · rw [if_neg c, read_ge _ c]
section
variable {T R' J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R' J W z} (F : Form cap L)
omit [Fintype W] in
theorem at_injective : F.at'.Injective := Fin.val_injective.comp F.wit.injective
omit [Fintype W] in
theorem numb_at_mod (v : Bits T) : numb F.at' v % 2 ^ F.ℓ = numb F.at' v := eq_of_bit fun i => by
  rw [bit_mod]; split
  · rfl
  · exact (bit_numb_of_not (at_injective F) v fun k e => by have := (F.wit k).2; unfold Form.at' at e; omega).symm
theorem prove_length {co s v b} (h : val g (F.prove co s v) = some b) : b.length = F.length := by
  rw [Form.prove, val_map, Option.map_eq_some_iff] at h
  obtain ⟨π, _, rfl⟩ := h
  simp [Form.encode, le]
end
theorem of_bind_ok {α β : Type} {m : Result α} {f : α → Result β} {b} (e : (m >>= f) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases m using Result.cases with
  | ret a => exact ⟨a, rfl, by rwa [bind_tc_ok] at e⟩
  | vis => rw [bind_tc_vis] at e; exact absurd e vis_not_ok
  | div => rw [bind_tc_div] at e; exact absurd e div_not_ok
theorem written_elim {α : Type} {m : Result (core.result.Result α error.Error)} {w : α → Result (alloc.vec.Vec U8)} {b : Option Bytes}
    (h : (do let r ← m; written w r) ⦃ r => r = b ⦄) :
    m ⦃ r => (opt r).elim (b = none) fun π => ∃ v, w π = ok v ∧ b = some (bytes v.val) ⦄ := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists h
  obtain ⟨r, rfl, e'⟩ := of_bind_ok e
  refine (spec_ok _).2 ?_
  rcases r with π | _
  · simp only [written, opt, Option.elim_some, map_eq_pure_bind] at e' ⊢
    obtain ⟨v, hv, e⟩ := of_bind_ok e'
    exact ⟨v, hv, (Result.ok_injective e).symm⟩
  · exact (Result.ok_injective e').symm
theorem labels_bytes (π : direct.DirectProof) {v} (e : vole.proof.Proof.to_bytes π.proof = ok v)
    (h : 40 * π.labels.val.length + v.val.length ≤ 2 ^ 30) : direct.DirectProof.to_bytes π
    ⦃ r => bytes r.val = (π.labels.val.flatMap fun y => bytes y.val) ++ bytes v.val ⦄ := by
  have := Rust.usize_big
  unfold direct.DirectProof.to_bytes direct.DirectProof.to_bytes_loop
  refine spec_bind (index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length = 40 * k ∧
    bytes r.val = (π.labels.val.take k).flatMap fun y => bytes y.val) (fun r => r.val.length = 40 * π.labels.val.length ∧
    bytes r.val = π.labels.val.flatMap fun y => bytes y.val) _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_) fun r hr => ?_
  · intro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < π.labels.val.length := by simpa using hi
    simp only [direct.DirectProof.to_bytes_loop.body, e, bind_tc_ok, lift]
    step as ⟨y, hy⟩
    refine spec_bind (Rust.extend_spec r _ (by simp; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, by simp [ho]; omega, ?_⟩
    rw [ho, Rust.bytes_append, h2, List.take_succ_eq_append_getElem hi, List.flatMap_append, hy]; simp
  · intro it it' r e h
    simp only [direct.DirectProof.to_bytes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  · rw [e, bind_tc_ok]
    exact spec_mono (Rust.extend_spec r _ (by rw [deref_val]; omega)) fun o ho => by rw [ho, Rust.bytes_append, hr.2, deref_val]
variable [X : Ext] (hX : Computes X g) (hc : 2 ^ 25 ≤ cap)
include hX hc
theorem key_witness_spec {sk k} (h : IsSecret g long sk k) (b : Bool) (s : Fin n → F320 × F320) (w : alloc.vec.Vec U64)
    (hw : Sized (1 * stringBits long + n * 320) w.val ∧ num w.val = 0) : keys.SecretKey.put_witness sk w.slice 0#usize
    ⦃ r => Sized (1 * stringBits long + n * 320) r.val ∧ num r.val = numb (lookup (cap := cap) long n b).at'
      ((direct ..).fill (keys long) (k.2, s) fun _ => k.1) % 2 ^ stringBits long ⦄ := by
  have l : w.slice.val.length = _ := hw.1
  refine spec_mono (put_witness_spec hX hc h w.slice 0#usize (by simp only [l]; simp; omega) (by simp)) fun r hr =>
    ⟨hr.1.trans hw.1, ?_⟩
  have := numb_part (at_injective (lookup (cap := cap) long n b)) ((direct ..).fill (keys long) (k.2, s) fun _ => k.1) (a := 0)
    (fun j : Lifted long => .inl ((), j)) fun j => (lookup_key b j).trans (zero_add _).symm
  rw [hr.2, show num w.slice.val = 0 from hw.2, Nat.zero_xor]
  exact (mul_one _).trans (this.trans (by simp [Bytes.field, stringBits]))
theorem witness_spec {sk k} (h : IsSecret g long sk k) {x} {s : Fin n → F320 × F320} (hx : IsLookup g long x k.2 s) (hn : n ≤ 65536) :
    direct.Lookup.witness x sk ⦃ r => Sized (1 * stringBits long + n * 320) r.val ∧
      num r.val = numb (lookup (cap := cap) long n false).at' ((direct ..).fill (keys long) (k.2, s) fun _ => k.1) ⦄ := by
  have ⟨_, _, _⟩ := stringBits_le long
  have lx := hx.length
  simp only [direct.Lookup.witness, keys.PublicKey.key_size, bind_tc_ok, hx.key.size, lift, alloc.vec.Vec.deref_mut]
  refine spec_bind (direct_shape_spec _ (by simp; omega)) fun sh ⟨e1, _⟩ => spec_bind (zeros_spec _) fun w hw => ?_
  rw [e1, Rust.vec_len_val, lx] at hw
  refine spec_bind (key_witness_spec hX hc h false s w hw) fun w1 h1 => ?_
  have part := fun i : Fin n => numb_part (at_injective (lookup (cap := cap) long n false))
    ((direct ..).fill (keys long) (k.2, s) fun _ => k.1) (fun j : Fin 320 => .inr (i, j)) (lookup_mid false i)
  have last := numb_at_mod (lookup (cap := cap) long n false) ((direct ..).fill (keys long) (k.2, s) fun _ => k.1)
  generalize numb (lookup (cap := cap) long n false).at' _ = y at h1 part last ⊢
  unfold direct.Lookup.witness_loop
  refine index_loop _ (fun i (r : alloc.vec.Vec U64) => Sized (1 * stringBits long + n * 320) r.val ∧
    num r.val = y % 2 ^ (stringBits long + 320 * i)) _ _ _ _ (by simp) h1 ?_ ?_
  · intro i it it' r hi e ⟨l, hr⟩
    have hi : i.val < n := by simpa [lx] using hi
    simp only [direct.Lookup.witness_loop.body, e, bind_tc_ok, ascon.constraints.MIDPOINT_BITS, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (call_spec hx i hi) fun ⟨a, _⟩ ⟨ha, _⟩ => ?_
    step as ⟨i1, d1⟩
    step as ⟨i2, d2⟩
    step as ⟨i3, d3⟩
    have l' : r.slice.val.length = _ := l
    refine spec_bind (put_midpoint_spec h.isKey r.slice i3 a (by omega) (by omega)) fun t ht => (spec_ok _).2 ⟨_, rfl, ht.1.trans l, ?_⟩
    refine ht.2.trans ?_
    rw [show num r.slice.val = _ from hr, show i3.val = stringBits long + 320 * i.val by omega, ha, mul_add, mul_one, ← add_assoc,
      ← mod_xor_field y (stringBits long + 320 * i.val) 320, ← part ⟨_, hi⟩]
    rfl
  · intro it it' r e ⟨l, hr⟩
    simp only [direct.Lookup.witness_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l, hr.trans (Eq.trans ?_ last)⟩
    rw [Rust.vec_len_val, lx, mul_comm, ← one_mul (stringBits long)]; rfl
omit hc in
theorem labels_spec {T : Type} {J : core.convert.AsRef T (Slice U8)} {f} (hJ : Reads J f) {sk k} (h : IsSecret g long sk k) (xs : Slice T) :
    direct.SecretKey.prove_loop J ⟨0#usize, xs.len⟩ sk xs sk.public (alloc.vec.Vec.with_capacity keys.Label xs.len)
    ⦃ r => r.val.map lab = List.ofFn fun i : Fin xs.val.length => (keys long).label k.1 k.2 (val g (input (f xs.val[i]))) ⦄ := by
  unfold direct.SecretKey.prove_loop
  refine spec_mono (push_loop _ lab (fun i => if hi : i < xs.val.length then (keys long).label k.1 k.2 (val g (input (f xs.val[i]))) else 0)
    (fun _ => True) _ _ rfl ?_ ?_) fun r ⟨hr, _⟩ => ?_
  · intro i it it' x hi e hx
    have hi : i.val < xs.val.length := by simpa using hi
    have := xs.property
    simp only [direct.SecretKey.prove_loop.body, e, bind_tc_ok]
    step as ⟨t, ht⟩
    refine spec_bind (hJ t) fun s hs => spec_bind (point_spec hX h.pub s) fun a ha => spec_bind (label_of_point_spec h a) fun y hy => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun o ho => (spec_ok _).2 ⟨_, _, rfl, ho, ?_⟩
    rw [dif_pos hi, hy, ha, hs, ht]; rfl
  · intro it it' x e
    simp only [direct.SecretKey.prove_loop.body, e, bind_tc_ok]; rfl
  · rw [hr]
    exact List.ext_getElem (by simp) fun i a b => by
      have : i < xs.val.length := by simpa using a
      simp [this]
theorem proves_all : Proves g long where
  key G I s s' b sk k h hb d := by
    simp only [direct.SecretKey.prove_knowledge, keys.SecretKey.public_key, keys.PublicKey.key_size, bind_tc_ok, h.pub.size, lift,
      alloc.vec.Vec.deref_mut, bind_assoc]
    refine spec_bind (direct_shape_spec 0#usize (by simp)) fun sh ⟨e1, e2⟩ => spec_bind (coin_count_spec sh (by omega)) fun c hc' => ?_
    refine spec_bind (numbers_spec I s c (by omega) (by omega) d) ?_
    rintro ⟨_, _⟩ ⟨rfl, co, rfl, hco⟩
    simp only [try_run, bind_tc_ok, Std.uncurry, bind_assoc]
    refine spec_bind (zeros_spec _) fun w hw => spec_bind (key_witness_spec hX hc h true (n := 0) nofun w (e1 ▸ hw)) fun w1 h1 => ?_
    refine spec_bind (written_elim (prove_spec hX hc (numbered true (Nat.zero_le _))
      (fun t => implements_key hX hc (graded_poly t) h.pub) rfl _ ((direct ..).fill (keys long) (k.2, nofun) fun _ => k.1) ?_ _ (coins b)
      (by rw [deref_val, hco, hc', e2]))) ?_
    · rw [deref_val]
      refine ⟨h1.1, h1.2.trans (Eq.trans ?_ (numb_at_mod _ _))⟩
      rw [← one_mul (stringBits long)]; rfl
    · rintro (π | e) hr <;> simp only [try_run, bind_tc_ok, Std.uncurry]
      · obtain ⟨v, e, hv⟩ := hr
        simp only [written, opt, Option.elim_some, direct.KeyProof.to_bytes, e, map_eq_pure_bind, bind_tc_ok, pure]
        exact (spec_ok _).2 ⟨hv.symm, rfl⟩
      · simp only [written, opt, Option.elim_none, bind_tc_ok]
        exact (spec_ok _).2 ⟨Eq.symm hr, rfl⟩
  labels T G J f xs I s s' b sk k hJ h hb d := by
    have ⟨_, _, _⟩ := stringBits_le long
    simp only [direct.SecretKey.prove, direct.DirectProof.MAX_LABELS, proveLabels, val_bind, val_map, val_each]
    split
    · simp only [bind_tc_ok, written, opt, Option.elim_none, Std.uncurry]
      exact (spec_ok _).2 ⟨(if_neg (by scalar_tac)).symm, fun c => absurd rfl c⟩
    have hn : xs.val.length ≤ 65536 := by scalar_tac
    simp only [keys.SecretKey.public_key, keys.PublicKey.key_size, bind_tc_ok, h.pub.size, bind_assoc, if_pos hn]
    refine spec_bind (direct_shape_spec _ (by simpa)) fun sh ⟨e1, e2⟩ => spec_bind (coin_count_spec sh (by omega)) fun c hc' => ?_
    refine spec_bind (numbers_spec I s c (by omega) (by omega) d) ?_
    rintro ⟨_, _⟩ ⟨rfl, co, rfl, hco⟩
    simp only [try_run, bind_tc_ok, Std.uncurry, bind_assoc]
    refine spec_bind (labels_spec hX hJ h xs) fun ys hy => ?_
    have ly : xs.val.length = ys.val.length := by simpa using (congrArg List.length hy).symm
    refine spec_bind (lookup_new_spec hX hJ h.pub xs _ (by rw [deref_val, ly])) fun x hx => ?_
    have get (i : Fin xs.val.length) : lab (ys.val[i.val]'(ly ▸ i.2)) = (keys long).label k.1 k.2 (val g (input (f xs.val[i]))) := by
      have := List.getElem_of_eq hy (i := i.val) (by simpa using ly ▸ i.2)
      rwa [List.getElem_map, List.getElem_ofFn] at this
    simp only [deref_val, get] at hx
    refine spec_bind (witness_spec hX hc h hx hn) fun w hw => ?_
    refine spec_bind (written_elim (prove_spec hX hc (numbered false hn) (fun t => implements_lookup hX hc (graded_poly t) hx hn) rfl _ _
      (by rw [deref_val]; exact hw) _ (coins b) (by rw [deref_val, hco, hc', e2]))) ?_
    rintro (π | e) hr <;> simp only [try_run, bind_tc_ok, Std.uncurry]
    · obtain ⟨v, e, hv⟩ := hr
      have lv := prove_length _ hv
      rw [lookup_length g _ hn, Rust.bytes_length] at lv
      simp only [written, opt, Option.elim_some, map_eq_pure_bind, bind_assoc]
      refine spec_bind (labels_bytes ⟨ys, π⟩ e (by dsimp only; omega)) fun o ho => ?_
      simp only [pure, bind_tc_ok]
      refine (spec_ok _).2 ⟨?_, fun _ => rfl⟩
      rw [ho, hv, Option.map_some]
      congr 2
      rw [← List.flatMap_map (f := Prod.snd) (g := fun y => le 40 (num320 y)), List.map_ofFn]
      refine Eq.trans ?_ (congrArg (List.flatMap _) hy)
      rw [List.flatMap_map]
      refine List.flatMap_congr fun y _ => ?_
      have := number_lt (bytes y.val)
      have := le_number (bytes y.val)
      simp only [Rust.bytes_length, y.property] at *
      rw [lab, num320_el, Nat.mod_eq_of_lt (by assumption)]; exact this.symm
    · simp only [written, opt, Option.elim_none, bind_tc_ok]
      exact (spec_ok _).2 ⟨by rw [show val g _ = none from hr]; rfl, fun c => absurd rfl c⟩
end VrfRefine.Rotatable
