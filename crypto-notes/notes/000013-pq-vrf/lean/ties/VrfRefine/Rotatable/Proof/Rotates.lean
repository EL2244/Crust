import VrfRefine.Rotatable.Statement.Total
import VrfRefine.Rotatable.Proof.TotalList
import VrfRefine.Rotatable.Proof.Audits
/-! # The rotator -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust hiding le
set_option exponentiation.threshold 400
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

variable {cap : ℕ} {g : Table cap} {long : Bool}
theorem bind_inv {α β : Type} {x : Result α} {f : α → Result β} {Q : β → Prop} (h : (x >>= f) ⦃ Q ⦄) : x ⦃ a => f a ⦃ Q ⦄ ⦄ := by
  cases x <;> simp_all
theorem bit_numb_read {n : ℕ} (f : Bits (Fin n)) (i : ℕ) : Vrf.Math.bit (numb Fin.val f) i = Bytes.read f i := by
  unfold Bytes.read; split_ifs with c
  exacts [bit_numb Fin.val_injective f ⟨i, c⟩, bit_numb_of_not Fin.val_injective f fun k => by omega]
theorem read_eq {n i : ℕ} (f : Bits (Fin n)) (j : Fin n) (h : j.val = i) : f j = Bytes.read f i := by simp [Bytes.read, ← h]
theorem bit_pair {n : ℕ} (a b : Bits (Fin n)) (i : ℕ) : Vrf.Math.bit ((0 ^^^ numb Fin.val a * 2 ^ 0) ^^^ numb Fin.val b * 2 ^ n) i =
    if i < n then Bytes.read a i else Bytes.read b (i - n) := by
  rw [Nat.zero_xor, pow_zero, mul_one, bit_xor, bit_numb_read, ← bit_numb_read b, Vrf.Math.bit, Nat.testBit_mul_two_pow]
  split_ifs with c d d <;> simp_all [Vrf.Math.bit, Bytes.read]
  omega
/-- The string of two keys, the odd one first. -/
def both (p : Bool → Pub) (k : Bool → Key long) : Bits (Task.Tail (keys long) Bool Empty)
  | .inl (b, a) => (keys long).fill (p b) (k b) a
  | .inr (a, _) => nomatch a
theorem numb_both (p : Bool → Pub) (k : Bool → Key long) : (0 ^^^ numb Fin.val ((keys long).fill (p false) (k false)) * 2 ^ 0) ^^^
    numb Fin.val ((keys long).fill (p true) (k true)) * 2 ^ stringBits long = numb (fun a => (pairNo a).val) (both p k) := by
  have inj : Injective fun a => (pairNo (long := long) a).val := Fin.val_injective.comp pairNo.injective
  refine eq_of_bit fun i => (bit_pair (n := stringBits long) _ _ i).trans ?_
  unfold Bytes.read
  split_ifs with a b
  · refine (bit_numb inj (both p k) (.inl (false, ⟨i, a⟩))).symm.trans ?_
    rw [pairNo_val]; rfl
  · refine (bit_numb inj (both p k) (.inl (true, ⟨_, b⟩))).symm.trans ?_
    rw [pairNo_val]; congr 1; simp; omega
  · exact (bit_numb_of_not inj _ fun k => by have := (pairNo k).2; omega).symm
theorem keyBit_fill (p : Pub) (k : Key long) (j : Nets.KeyBit long) :
    (keys long).keyBit j (fun a => algebraMap F2 K ((keys long).fill p k a)) = algebraMap F2 K (k j) := by
  have := j.2; have := keyBits_le long
  have : keyBits long = 128 + 8 * long.toNat := rfl
  simp only [keys, Bytes.read]
  rw [dif_pos (by split_ifs <;> omega)]
  split_ifs <;> first | omega | rfl
theorem relabel_row {k k' : Key long × Pub} (ne : k.2.odd ≠ k'.2.odd) (y : F320) :
    if k.2.odd then relabel k k' y = Nets.E k'.1 ((remask k.2 k'.2).1 * Nets.E k.1 y + (remask k.2 k'.2).2)
    else y = Nets.E k.1 ((remask k'.2 k.2).1 * Nets.E k'.1 (relabel k k' y) + (remask k'.2 k.2).2) := by
  have two : (2 : F320) = 0 := CharTwo.two_eq_zero
  cases e : k.2.odd <;> cases e' : k'.2.odd <;> simp only [e, e', ne_eq, not_true] at ne <;>
    simp only [relabel, keys, label, remask, e, e', if_true, if_false, Bool.false_eq_true, Equiv.apply_symm_apply, Units.val_div_eq_div_val]
  · rw [← Equiv.symm_apply_eq]; field_simp; linear_combination (-k.2.α * k'.2.β : F320) * two
  · congr 1; field_simp; linear_combination (-k'.2.α * k.2.β : F320) * two
theorem sized_pos {β : Type 1} {p p' y y'} (ne : p.odd ≠ p'.odd) (fit : Fit y y') (no : β) (yes) : sized p p' y y' no yes =
    yes (y.length.log2 - 15) (rotate p p' (fun i => y[i.val]!) fun i => y'[i.val]!) := if_pos ⟨ne, fit⟩
variable [X : Ext] (hX : Computes X g)
include hX in
theorem rotator_plan_spec {old new k k'} (h : IsSecret g long old k) (h' : IsSecret g long new k') : rotation.Rotator.impl.new old new
    ⦃ r => ∀ x, r = .Ok x → k.2.odd ≠ k'.2.odd ∧ x.old = old ∧ x.new = new ∧ x.rotation.old_parity = parity k.2.odd ∧
      IsRotation g long x.rotation (if k.2.odd then k.2 else k'.2) (if k.2.odd then k'.2 else k.2) ∧
      Planned x.trace (rotation long (remask (if k.2.odd then k.2 else k'.2) (if k.2.odd then k'.2 else k.2))) ⦄ := by
  simp only [rotation.Rotator.impl.new, keys.SecretKey.public_key, bind_tc_ok]
  refine spec_bind (rotation_new_spec hX h.pub h'.pub) fun r hr => ?_
  cases r <;> question_mark
  · obtain ⟨a, b, c⟩ := hr
    refine spec_bind (between_spec h.pub h'.pub) fun _ _ => spec_bind (trace_new_spec c.circuit) fun t ht => (spec_ok _).2 ?_
    rintro _ ⟨⟩; exact ⟨a, rfl, rfl, b, c, ht⟩
  · exact (spec_ok _).2 nofun
include hX in
/-- The part of the prover after the shard and the coins, for the keys in their order. -/
theorem prove_shard (hc : 2 ^ 25 ≤ cap) (h : Builds long) {e} {x : rotation.Shard} {s : Shard e} {tab} (hx : IsShard g long x s tab)
    {sk : Bool → keys.SecretKey} {k : Bool → Key long} (hk : ∀ b, IsSecret g long (sk b) (k b, cond b s.even s.odd))
    {A : Prop} (rel : A → ∀ i, (s.rows i).2 = Nets.E (k true) ((remask s.odd s.even).1 * Nets.E (k false) (s.rows i).1 + (remask s.odd s.even).2))
    {t} (ht : Planned t (rotation long (remask s.odd s.even))) (sh : vole.proof.Shape)
    (hsh : sh.witness_bits.val = 2 * stringBits long ∧ sh.pads.val = pads (sz h e)) (c : alloc.vec.Vec U128) (co : ℕ → Word 128)
    (hco : nats c.val = (List.range (14 + pads (sz h e))).map fun i => (co i).val) {β : Type}
    (f : list.trace.Trace → core.result.Result vole.proof.Proof error.Error → Result β) (Q : β → Prop)
    (hf : ∀ t' r, t' = { t with values := t'.values } → Spelt (shard (cap := cap) h e) r → written vole.proof.Proof.to_bytes r
      ⦃ π => ∀ w w', both (cond · s.even s.odd) k = w → both (cond · s.even s.odd) k = w' → (∃ say : Rule h, π = val g
        (Option.map (shard h e).encode <$> ((shard h e).ops co).prove (s, say e s (Sum.elim 0 w)) (Sum.elim 0 w))) ∧
        (A → π = val g ((shard h e).prove co s w')) ⦄ → f t' r ⦃ Q ⦄) :
    (do let witness ← bits.zeros sh.witness_bits
        let s2 ← keys.SecretKey.put_witness (sk false) witness.slice 0#usize
        let i2 ← keys.key_witness_bits (size long)
        let s4 ← keys.SecretKey.put_witness (sk true) s2 i2
        let i3 ← ascon.KeySize.bits (size long)
        let i4 ← 2#usize * i3
        let key ← bits.zeros i4
        let i5 ← ascon.KeySize.bits (size long)
        let s7 ← bits.put_all key.slice 0#usize (sk false).key.words.to_slice i5
        let i6 ← ascon.KeySize.bits (size long)
        let i7 ← ascon.KeySize.bits (size long)
        let s10 ← bits.put_all s7 i6 (sk true).key.words.to_slice i7
        let prover ← vole.Prover.new (rotation.Shard.Insts.Rotatable_vrfVoleRelation PolyRing) x (alloc.vec.Vec.deref ⟨s4⟩) c.deref
        let sender ← vole.Prover.sender prover sh
        let (t, sender1) ← list.prover.prove x.rotation.circuit t x.rows (alloc.vec.Vec.deref ⟨s10⟩) sender
        let r2 ← vole.Prover.finish (rotation.Shard.Insts.Rotatable_vrfVoleRelation PolyRing) prover x sender1.sent
        f t r2) ⦃ Q ⦄ := by
  have := keyBits_le long; have := usize_big
  have sb : stringBits long = keyBits long + 64 + 320 := rfl
  have hF := shard_numbered h g hx.rows.small
  have hI (τ) := shard_implements hX hc h (graded_poly τ) hx
  step as ⟨w0, l0, z0⟩
  rw [Sized, hsh.1] at l0
  refine spec_bind (put_witness_spec hX hc (hk false) _ _ (by simp; omega) (by simp)) fun w1 ⟨l1, z1⟩ => ?_
  step with VrfRefine.Rotatable.witness_bits_spec as ⟨n, hn⟩
  refine spec_bind (put_witness_spec hX hc (hk true) _ _ (by simp at l1; omega) (by omega)) fun w2 ⟨l2, z2⟩ => ?_
  step with VrfRefine.Rotatable.key_bits_spec as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨k0, m0, y0⟩; step with VrfRefine.Rotatable.key_bits_spec as ⟨a1, ha1⟩
  rw [Sized] at m0
  refine spec_bind (put_all_spec _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega)) fun k1 ⟨m1, y1⟩ => ?_
  step with VrfRefine.Rotatable.key_bits_spec as ⟨a2, ha2⟩; step with VrfRefine.Rotatable.key_bits_spec as ⟨a3, ha3⟩
  refine spec_bind (put_all_spec _ _ _ _ (by simp at m1; omega) (by omega) (by simp; omega)) fun k2 ⟨m2, y2⟩ => ?_
  simp only [slice_val, to_slice_val, z0, y0, (hk _).key, ha1, ha2, ha3, hn, show (0#usize).val = 0 from rfl] at l1 z1 m1 y1 y2 z2
  rw [z1] at z2; rw [y1, Nat.mod_eq_of_lt (b := 2 ^ keyBits long) (numb_lt Fin.val_injective Fin.isLt (k false)),
    Nat.mod_eq_of_lt (b := 2 ^ keyBits long) (numb_lt Fin.val_injective Fin.isLt (k true))] at y2
  refine spec_bind (prover_new_spec hX hc hF hI _ (both (cond · s.even s.odd) k) ⟨by rw [deref_val, vec_mk_val, Sized, l2, l1, l0]; rfl,
    by rw [deref_val, vec_mk_val, z2]; exact numb_both (cond · s.even s.odd) k⟩ _ co (by rwa [deref_val])) fun P hP =>
    spec_bind (sender_spec hF hP sh hsh) fun S ⟨s1, s2, s3, s4⟩ => ?_
  have kv : (fun j => algebraMap F2 K (k j.1 j.2)) = fun j => (shards h e).key j fun i => algebraMap F2 K
      (Sum.elim 0 (both (cond · s.even s.odd) k) i) := funext fun j => (keyBit_fill _ _ _).symm
  refine spec_bind (list_prove_any (L := shards h e) (s := s) hX hx.rot.circuit (good hx.rot.circuit) rfl hx.rows rfl ht
    (fun r j => algebraMap F2 K (tab r j.val)) (fun r i hi => by rw [rowName, Fin.val_ofNat, Nat.mod_eq_of_lt hi]) (fun p hp => funext fun j => ?_)
    _ (by rw [deref_val, vec_mk_val]; omega) _ kv (fun i hi => ?_) s2 s3 (fun i => fe P.values.val[_ + 8 + i]!)
    fun i hi => congrArg fe (s4 i hi)) fun ⟨t', S'⟩ ⟨et, a, hS, ha⟩ => spec_bind (finish_spec hX hc hF hI hP _ (s1 ▸ hS))
      fun r hr => hf t' r et hr.1 (spec_mono hr.2 ?_)
  · rw [← order_val e hp, hx.table _ _ j.2]; exact congrArg (fun j => algebraMap F2 K (rowBits _ j)) (Fin.ext (Nat.mod_eq_of_lt j.2))
  · obtain ⟨e1, e2⟩ := keyName_val hi
    rw [deref_val, vec_mk_val, y2, ← bt_eq, e1]
    refine congrArg _ (Eq.trans ?_ (bit_pair (n := keyBits long) (k false) (k true) i).symm)
    split_ifs with c
    · rw [decide_eq_false (by omega)]; exact read_eq _ _ (e2.trans (Nat.mod_eq_of_lt c))
    · rw [decide_eq_true (by omega)]
      exact read_eq _ _ (e2.trans (by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]))
  · rintro _ rfl _ _ rfl rfl
    obtain ⟨say, hs⟩ : ∃ say : Rule h, say e = fun _ _ => a := ⟨update (fun e s => (shards h e).say s) e _, update_self ..⟩
    exact ⟨⟨say, by rw [hs]⟩, fun c => by
      rw [ha fun i => (Circuit.accepts_map _ _ _ (algebraMap F2 K) (algebraMap F2 K).injective).2 ((h.spec _ k _).2 (rel c i))]; rfl⟩
include hX in
theorem rotator_full (hc : 2 ^ 25 ≤ cap) (h : Builds long) {G : Type} {I} {s s' : G} {b old new k k' r₀ r} (y y')
    (ho : IsSecret g long old k) (hn : IsSecret g long new k') (e₀ : rotation.Rotator.impl.new old new = ok (.Ok r₀)) (keep : Keeps r₀ r)
    (hb : b.length = 16 * (14 + 24 * (2 * y.val.length.log2 + 21))) (draw : Draws I s b s') :
    rotation.Rotator.prove I r y y' s ⦃ x => (∃ e ≤ 5, Spelt (shard (cap := cap) h e) x.1) ∧ written vole.proof.Proof.to_bytes x.1 ⦃ π =>
      (∃ say, π = val g (proveBy h say k k' (y.val.map lab) (y'.val.map lab) (coins b))) ∧ (y'.val.map lab = (y.val.map lab).map (relabel k k') →
      π = val g (proveRotation h k k' (y.val.map lab) (y'.val.map lab) (coins b))) ∧ Keeps r₀ x.2.1 ∧ (π ≠ none → x.2.2 = s') ⦄ ⦄ := by
  have := rotator_plan_spec hX ho hn
  rw [e₀, spec_ok] at this
  obtain ⟨ne, e1, e2, par, rot, plan⟩ := this _ rfl
  have er : r.old = old ∧ r.new = new ∧ r.rotation = r₀.rotation := by rw [keep]; exact ⟨e1, e2, rfl⟩
  replace plan := (congrArg (fun r : rotation.Rotator => Planned r.trace _) keep).mpr (plan.values _)
  simp only [rotation.Rotator.prove, er.1, er.2.1, er.2.2]
  refine spec_bind (shard_new_spec hX par rot y y') fun x hx => ?_
  cases x with
  | Err _ =>
    question_mark
    refine (spec_ok _).2 ⟨⟨0, by omega, nofun⟩, (spec_ok _).2 (and_assoc.1 ⟨?_, keep, fun n => absurd rfl n⟩)⟩
    unfold proveRotation proveBy sized; dsimp only; split_ifs with c
    exacts [absurd c.2 hx, ⟨⟨fun e s => (shards h e).say s, rfl⟩, fun _ => rfl⟩]
  | Ok x =>
  obtain ⟨fit, ex, hx⟩ := hx
  obtain ⟨t, hx⟩ := hx _ rfl
  simp only [proveRotation, proveBy, sized_pos ne fit]
  obtain ⟨he, ly, -⟩ := fit
  generalize (y.val.map lab).length.log2 - 15 = e at hx he ly ⊢
  rw [List.length_map] at ly
  question_mark
  simp only [rotation.Rotation.key_size, keys.PublicKey.key_size, rot.odd.size, list.rows.Rows.impl.log_len, bind_tc_ok]
  have := hx.rows.log
  step with shape_spec as ⟨sh, h1, h2⟩
  rw [this, ← pads_sz h] at h2
  have := pads_sz h e
  step as ⟨n, hn'⟩
  refine spec_bind (numbers_spec I s n (by omega) (by rw [hb, ly, Nat.log2_two_pow]; omega) draw) fun ⟨_, _⟩ ⟨et, c, ec, hc'⟩ => ?_
  cases et; cases ec
  simp only [Std.uncurry]
  question_mark
  have row (rel : y'.val.map lab = (y.val.map lab).map (relabel k k')) (i : Fin (2 ^ (15 + e))) :
      (y'.val.map lab)[i.val]! = relabel k k' (y.val.map lab)[i.val]! := by
    rw [rel, map_at _ (by simp [ly])]
  have fin (q) (hq : q = r₀.rotation.old_parity) (t' : list.trace.Trace) (et : t' = { r.trace with values := t'.values }) :
      Keeps r₀ { old, new, remask := r.remask, rotation := { r₀.rotation with old_parity := q }, trace := t' } := by
    rw [Keeps, et, hq, keep, ← e1, ← e2]
  have := relabel_row ne
  rw [hn', h2] at hc'
  rw [← ex] at par fin ⊢
  cases e' : k.2.odd <;> simp only [par, e', parity, if_true, if_false, Bool.false_eq_true, bind_tc_ok, rotate, Std.uncurry, lift,
    alloc.vec.Vec.deref_mut] at hx plan this ⊢
  · refine prove_shard hX hc h hx (sk := (cond · old new)) (k := (cond · k.1 k'.1)) (fun b => by cases b <;> assumption)
      (A := y'.val.map lab = (y.val.map lab).map (relabel k k')) (fun c i => by simp only [row c]; exact this _)
      plan sh ⟨h1, h2⟩ c _ hc' _ _ fun t' π et sp hπ => ?_
    cases π <;> simp only [bind_tc_ok] <;> refine (spec_ok _).2 ⟨⟨e, he, by first | exact sp | nofun⟩, spec_mono hπ fun _ e =>
      and_assoc.1 ⟨e _ _ (funext ?_) (funext ?_), fin .Even (by simp [par, e', parity]) t' et, fun _ => rfl⟩⟩ <;> rintro (⟨_ | _, a⟩ | ⟨a, _⟩) <;> rfl
  · refine prove_shard hX hc h hx (sk := (cond · new old)) (k := (cond · k'.1 k.1)) (fun b => by cases b <;> assumption)
      (A := y'.val.map lab = (y.val.map lab).map (relabel k k')) (fun c i => by simp only [row c]; exact this _)
      plan sh ⟨h1, h2⟩ c _ hc' _ _ fun t' π et sp hπ => ?_
    cases π <;> simp only [bind_tc_ok] <;> refine (spec_ok _).2 ⟨⟨e, he, by first | exact sp | nofun⟩, spec_mono hπ fun _ e =>
      and_assoc.1 ⟨e _ _ (funext ?_) (funext ?_), fin .Odd (by simp [par, e', parity]) t' et, fun _ => rfl⟩⟩ <;> rintro (⟨_ | _, a⟩ | ⟨a, _⟩) <;> rfl
include hX in
theorem rotator_prove_spec (hc : 2 ^ 25 ≤ cap) (h : Builds long) {G : Type} {I} {s s' : G} {b old new k k' r₀ r} (y y')
    (ho : IsSecret g long old k) (hn : IsSecret g long new k') (e₀ : rotation.Rotator.impl.new old new = ok (.Ok r₀)) (keep : Keeps r₀ r)
    (hb : b.length = 16 * (14 + 24 * (2 * y.val.length.log2 + 21))) (draw : Draws I s b s') :
    (do let (π, r', t) ← rotation.Rotator.prove I r y y' s; let π ← written rotation.RotationProof.to_bytes π; ok (π, r', t))
      ⦃ π r' t => (∃ say, π = val g (proveBy h say k k' (y.val.map lab) (y'.val.map lab) (coins b))) ∧
        (y'.val.map lab = (y.val.map lab).map (relabel k k') → π = val g (proveRotation h k k' (y.val.map lab) (y'.val.map lab) (coins b))) ∧
        Keeps r₀ r' ∧ (π ≠ none → t = s') ⦄ :=
  spec_bind (rotator_full hX hc h y y' ho hn e₀ keep hb draw) fun ⟨_, _, _⟩ h => spec_bind h.2 fun _ h => (spec_ok _).2 h
omit X in
theorem rotates_hold : ForAll Rotates := fun _ _ _ _ hc hX h _ _ _ _ _ _ _ _ _ _ _ y y' ho hn e₀ keep rel hb draw =>
  spec_mono (rotator_prove_spec hX hc h y y' ho hn e₀ keep hb draw) fun _ k => ⟨k.2.1 rel, k.2.2⟩
end VrfRefine.Rotatable
