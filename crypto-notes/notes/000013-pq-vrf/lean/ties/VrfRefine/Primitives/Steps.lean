import VrfRefine.Primitives.Main
/-! # The claims as rules for the tactic step, for the crates that use vrf-primitives -/
namespace VrfRefine.Primitives
open Aeneas Aeneas.Std Result Rust Fips204 Fips204.Keccak vrf_primitives
open Refine.Mldsa (st read)

@[step] theorem keccak_f_spec (a) : keccak.keccak_f a ⦃ b => st b = keccakF (st a) ⦄ := shake_refines.permute a
@[step] theorem shake128_spec : keccak.Xof.shake128 ⦃ x => Took x 168 [] ⦄ := shake_refines.new128
@[step] theorem shake256_spec : keccak.Xof.shake256 ⦃ x => Took x 136 [] ⦄ := shake_refines.new256
@[step] theorem absorb_spec {r M} (x data) (h : Took x r M) :
    keccak.Xof.absorb x data ⦃ y => Took y r (M ++ bytes data.val) ⦄ := shake_refines.absorb x r M data h
@[step] theorem with_spec {r M} (x data) (h : Took x r M) :
    keccak.Xof.with x data ⦃ y => Took y r (M ++ bytes data.val) ⦄ := shake_refines.chain x r M data h
@[step] theorem xof_clone_spec (x) : keccak.Xof.Insts.CoreCloneClone.clone x ⦃ y => y = x ⦄ := shake_refines.clone x
@[simp] theorem xof_168 : xof 168 = shake128 := rfl
@[simp] theorem xof_136 : xof 136 = shake256 := rfl
@[step] theorem finish_spec {r M} (x) (h : Took x r M) : keccak.Xof.finish x ⦃ s => Gives s (xof r M) 0 ⦄ :=
  shake_refines.finish x r M h
@[step] theorem byte_spec {f i} (s) (h : Gives s f i) : keccak.Stream.byte s ⦃ b t => byte b = f i ∧ Gives t f (i + 1) ⦄ :=
  shake_refines.byte s f i h
@[step] theorem squeeze_spec {f i} (s out) (h : Gives s f i) : keccak.Stream.squeeze s out ⦃ t y =>
    y.val.length = out.val.length ∧ bytes y.val = read f i out.val.length ∧ Gives t f (i + out.val.length) ⦄ :=
  shake_refines.squeeze s f i out h
@[step] theorem read_spec {f i} (N : Usize) (s) (h : Gives s f i) :
    keccak.Stream.read N s ⦃ y t => bytes y.val = read f i N.val ∧ Gives t f (i + N.val) ⦄ := shake_refines.read s f i N h

@[step] theorem permute8_spec (s) : keccak8.permute s ⦃ t => ∀ i, state t i = keccakF (state s i) ⦄ := shake8_refines.permute s
theorem streams_val : keccak8.STREAMS.val = 8 := by rw [constants_fixed.streams]; rfl
theorem portable_permutes : Permutes keccak8.Portable.Insts.Vrf_primitivesKeccak8Permute := shake8_refines.portable
@[step] theorem shake128x8_spec : keccak8.Xof8.shake128 ⦃ x => Took8 x fun _ => [] ⦄ := shake8_refines.new
@[step] theorem xof8_clone_spec (x) : keccak8.Xof8.Insts.CoreCloneClone.clone x ⦃ y => y = x ⦄ := shake8_refines.clone x
section
variable {T : Type} (P : keccak8.Permute T)
@[step] theorem absorb8_spec {M} (x w) (hP : Permutes P) (h : Took8 x M) :
    keccak8.Xof8.absorb P x w ⦃ y => Took8 y fun i => M i ++ le 8 (word w i).val ⦄ := shake8_refines.absorb T P x M w hP h
@[step] theorem absorb_stripe_spec {M} (x b) (hP : Permutes P) (h : Took8 x M) :
    keccak8.Xof8.absorb_stripe P x b ⦃ y => Took8 y fun i => M i ++ part (bytes b.val) (8 * i) 8 ⦄ :=
  shake8_refines.absorbStripe T P x M b hP h
@[step] theorem squeeze8_spec {f n} (s) (hP : Permutes P) (h : Gives8 s f n) : keccak8.Stream8.squeeze P s ⦃ w t =>
    (∀ i, le 8 (word w i).val = read (f i) (8 * n) 8) ∧ Gives8 t f (n + 1) ⦄ := shake8_refines.squeeze T P s f n hP h
@[step] theorem squeeze_stripe_spec {f n} (s) (hP : Permutes P) (h : Gives8 s f n) :
    keccak8.Stream8.squeeze_stripe P s ⦃ b t =>
      (∀ i : Fin 8, part (bytes b.val) (8 * i) 8 = read (f i) (8 * n) 8) ∧ Gives8 t f (n + 1) ⦄ :=
  shake8_refines.squeezeStripe T P s f n hP h
end
@[step] theorem finish_with_spec {M} (x w) (n : Usize) (hn : n.val < 8) (h : Took8 x M) : keccak8.Xof8.finish_with x w n
    ⦃ s => Gives8 s (fun i => shake128 (M i ++ le n.val (word w i).val)) 0 ⦄ := shake8_refines.finishWith x M w n hn h
@[step] theorem finish8_spec {M} (x) (h : Took8 x M) : keccak8.Xof8.finish x ⦃ s => Gives8 s (fun i => shake128 (M i)) 0 ⦄ :=
  shake8_refines.finish x M h

theorem parallel_blocks_val : aes.PARALLEL_BLOCKS.val = 8 := by rw [constants_fixed.blocks]; rfl
theorem portable_rounds : Rounds U128.Insts.Vrf_primitivesAesBlock U128.bv := aes_refines.portable
section
variable {B : Type} (I : aes.Block B) {bits : B → BitVec 128} {n : Usize} {E : BitVec 128 → BitVec 128}
@[step] theorem aes128_spec (k) (hI : Rounds I bits) : aes.aes128 I k ⦃ c => Keyed bits c (Faest.aes 128 (bits k)) ⦄ :=
  aes_refines.key128 B I bits k hI
@[step] theorem aes256_spec (low high) (hI : Rounds I bits) :
    aes.aes256 I low high ⦃ c => Keyed bits c (Faest.aes 256 (bits high ++ bits low)) ⦄ := aes_refines.key256 B I bits low high hI
@[step] theorem encrypt_parallel_spec (c : aes.Aes B n) {N : Usize} (x : Array B N) (hI : Rounds I bits) (h : Keyed bits c E)
    (hN : N.val ≤ 8) : aes.Aes.encrypt_parallel I c x ⦃ y => y.val.map bits = x.val.map fun b => E (bits b) ⦄ :=
  aes_refines.parallel B I bits n c E N x hI h hN
@[step] theorem encrypt_spec (c : aes.Aes B n) (x) (hI : Rounds I bits) (h : Keyed bits c E) :
    aes.Aes.encrypt I c x ⦃ y => bits y = E (bits x) ⦄ := aes_refines.encrypt B I bits n c E x hI h
@[step] theorem encrypt_counters_spec (c : aes.Aes B n) (x) (hI : Rounds I bits) (h : Keyed bits c E) :
    aes.Aes.encrypt_counters I c x ⦃ y => y.val.map bits = (List.range 8).map fun i => E (bits x ^^^ .ofNat 128 i) ⦄ :=
  aes_refines.counters B I bits n c E x hI h
@[step] theorem fill_spec (c : aes.Aes B n) (x out) (hI : Rounds I bits) (h : Keyed bits c E) :
    aes.Aes.fill I c x out ⦃ y => y.val.map bits = (List.range out.val.length).map fun i => E (x.bv ^^^ .ofNat 128 i) ⦄ :=
  aes_refines.fill B I bits n c E x out hI h
end

@[step] theorem clmul_spec (a b) : field.clmul a b ⦃ c => c.val = Faest.clmul a.val b.val ⦄ := field_refines.clmul a b
@[step] theorem mul_spec (a b) : field.mul a b ⦃ c => el c = el a * el b ⦄ := field_refines.mul a b
@[step] theorem zero_spec : field.Unreduced.zero ⦃ u => Sums u 0 ⦄ := field_refines.zero
@[step] theorem add_product_spec {s} (u a b) (h : Sums u s) :
    field.Unreduced.add_product u a b ⦃ v => Sums v (s + el a * el b) ⦄ := field_refines.add u s a b h
@[step] theorem reduce_spec {s} (u) (h : Sums u s) : field.Unreduced.reduce u ⦃ c => el c = s ⦄ := field_refines.reduce u s h

open Vrf.Ascon
theorem rounds_val : ascon.ROUNDS.val = 12 := by rw [constants_fixed.rounds]; rfl
theorem rotations_val (i : Fin 5) : (ascon.ROTATIONS.val[i.val]'(by simp)).val.map (·.val) = [(turns i).1.val, (turns i).2.val] := by
  simpa [-List.ofFn_succ] using congrArg (·[i.val]?) constants_fixed.rotations
theorem words_lawful : Lawful Words bitsOf := ascon_refines.words
@[step] theorem round_constant_spec (r : Usize) (h : r.val < 12) : ascon.round_constant r ⦃ c => c.val = (Vrf.Ascon.rc r.val).toNat ⦄ :=
  WP.spec_mono (ascon_refines.constant r h) fun _ e => congrArg BitVec.toNat e
variable {L K : Type} [CommRing K] (I : ascon.Lane L) {val : L → Vrf.Ascon.Lane K}
@[step] theorem state_xor_spec (s t) (h : Lawful I val) :
    ascon.State.xor I s t ⦃ u => lanes val u = lanes val s + lanes val t ⦄ := (ascon_refines.generic L K I val h).xor s t
@[step] theorem add_constant_spec (s) (r : Usize) (h : Lawful I val) (hr : r.val < 12) :
    ascon.State.add_constant I s r ⦃ t => lanes val t = lanes val s + const r.val ⦄ := (ascon_refines.generic L K I val h).constant s r hr
@[step] theorem sbox_spec (s) (h : Lawful I val) : ascon.State.sbox I s ⦃ t => lanes val t = layer chiBox (lanes val s) ⦄ :=
  (ascon_refines.generic L K I val h).sbox s
@[step] theorem inverse_sbox_spec (s) (h : Lawful I val) :
    ascon.State.inverse_sbox I s ⦃ t => lanes val t = layer chiUnbox (lanes val s) ⦄ := (ascon_refines.generic L K I val h).unbox s
@[step] theorem linear_spec (s) (h : Lawful I val) : ascon.State.linear I s ⦃ t => lanes val t = lin (lanes val s) ⦄ :=
  (ascon_refines.generic L K I val h).lin s
@[step] theorem inverse_linear_spec (s) (h : Lawful I val) :
    ascon.State.inverse_linear I s ⦃ t => lanes val t = unlin (lanes val s) ⦄ := (ascon_refines.generic L K I val h).unlin s
@[step] theorem forwards_spec (s) (a b : Usize) (h : Lawful I val) (hb : b.val ≤ 12) : ascon.State.forwards I s a b
    ⦃ t => lanes val t = chiFwd a.val (b.val - a.val) (lanes val s) ⦄ := (ascon_refines.generic L K I val h).fwd s a b hb
@[step] theorem backwards_spec (s) (a b : Usize) (h : Lawful I val) (hb : b.val ≤ 12) : ascon.State.backwards I s a b
    ⦃ t => lanes val t = chiBack a.val (b.val - a.val) (lanes val s) ⦄ := (ascon_refines.generic L K I val h).back s a b hb
end VrfRefine.Primitives
