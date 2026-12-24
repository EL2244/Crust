import VrfRefine.AsconRingHash.Proof.Batch
/-! # The expansion of seeds -/
noncomputable section
namespace VrfRefine.AsconRingHash
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math VrfRefine.AsconRing
open Common (Bytes)
open Refine.Mldsa (read)
open ascon_ring_hash vrf_primitives Fips204.Keccak
open VrfRefine.Primitives (Took Gives Took8 Gives8 Permutes)
theorem At.congr {ty f o o'} {x y : UScalar ty} (h : At f o x) (e : x = y) (e' : o = o') : At f o' y := e ▸ e' ▸ h
theorem At.low {f o} {x : U128} (h : At f o x) : At f o (UScalar.cast .U64 x) := fun b hb => by
  have hb : b < 64 := hb
  rw [UScalar.cast_val_eq, Nat.testBit_mod_two_pow, h b (show _ < 128 by omega)]; simp [hb]
theorem At.high {f o} {x y : U128} (h : At f o x) (e : y.val = x.val >>> 64) : At f (o + 64) (UScalar.cast .U64 y) := fun b hb => by
  have hb : b < 64 := hb
  rw [UScalar.cast_val_eq, Nat.testBit_mod_two_pow, e, Nat.testBit_shiftRight, h _ (show _ < 128 by omega), add_assoc]; simp [hb]
theorem at_counter {E x k} {y : U128} (h : y.bv = E (x ^^^ .ofNat 128 k)) : At (counter E x) (128 * k) y := fun b hb => by
  have hb : b < 128 := hb
  rw [sb, counter, show (128 * k + b) / 8 / 16 = k by omega, ← h, Fin.val_ofNat, show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, show 8 * ((128 * k + b) / 8 % 16) + (128 * k + b) % 8 = b by omega, decide_eq_true (by omega)]
  rfl
theorem at_fill {E x n} {l : List U128} (h : l.map U128.bv = (List.range n).map fun i => E (x ^^^ .ofNat 128 i)) :
    l.length = n ∧ ∀ k < n, At (counter E x) (128 * k) l[k]! := by
  have e : l.length = n := by simpa using congrArg List.length h
  exact ⟨e, fun k hk => at_counter (by simpa [e, hk] using congrArg (·[k]?) h)⟩
/-- Row i of o holds the start of the stream f i. -/
def Rows {N : Usize} (f : Fin 8 → Stream) (o : Array (Array U128 N) 8#usize) : Prop :=
  ∀ i : Fin 8, ∀ k < N.val, At (f i) (128 * k) o.val[i.val]!.val[k]!
theorem aes128_ctr_spec (N s x) :
    backend.aes128_ctr N s x ⦃ o => Rows (fun i => counter (Faest.aes 128 s.val[i.val]!.bv) x.val[i.val]!.bv) o ⦄ := by
  unfold backend.aes128_ctr backend.portable.aes128_ctr backend.portable.aes128_ctr_loop
  refine spec_mono (fill_loop _ (fun i (v : Array U128 N) => ∀ k < N.val,
    At (counter (Faest.aes 128 s.val[i]!.bv) x.val[i]!.bv) (128 * k) v.val[k]!) _ _ _ (by simp) (by simp) ?_ ?_)
    fun o ho i => ho.1 i (by simp) (by simp)
  · intro i it it' o _ hi e _ _
    have hi : i.val < 8 := by simpa using hi
    simp only [backend.portable.aes128_ctr_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    step with VrfRefine.Primitives.aes128_spec _ k VrfRefine.Primitives.portable_rounds as ⟨c, hc⟩
    step as ⟨n, hn⟩
    step as ⟨a, back, ha, hback⟩
    step as ⟨t, back', ht, hback'⟩
    step with VrfRefine.Primitives.fill_spec _ c n t VrfRefine.Primitives.portable_rounds hc as ⟨y, hy⟩
    have := at_fill hy
    rw [show t.val.length = N.val by simp [ht]] at this
    refine ⟨back' y, ?_, by rw [hback]⟩
    rw [bang (by simpa), bang (l := x.val) (by simpa), ← hk, ← hn, hback', Array.from_slice_val _ _ this.1]
    exact this.2
  · intro it it' x e
    simp [backend.portable.aes128_ctr_loop.body, e]
theorem hash_seeds_spec (N h p s) : oracle.hash_seeds N h p s
    ⦃ o => Rows (fun i => shake128 (head 9 p.val[i.val]!.val (digest h) ++ enc s.val[i.val]!.bv)) o ⦄ := by
  unfold oracle.hash_seeds oracle.hash_seeds_loop0 oracle.hash_seeds_loop1
  let Q := fun (i : ℕ) (y : Array U64 8#usize × Array U64 8#usize) =>
    le 8 y.1.val[i]!.val ++ le 8 y.2.val[i]!.val = enc s.val[i]!.bv
  refine spec_bind (index_loop _ (fun k y => ∀ i < k, Q i y) (fun y => ∀ i < 8, Q i y) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨a, b⟩ hi e h
    have hi : i.val < 8 := by simpa using hi
    simp only [oracle.hash_seeds_loop0.body, e, bind_tc_ok, lift]
    step as ⟨v, hv⟩
    step as ⟨a', ha⟩
    step as ⟨w, hw⟩
    step as ⟨z, hz, _⟩
    step as ⟨b', hb⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    by_cases c : j = i.val
    · have : le 8 (UScalar.cast .U64 v).val ++ le 8 (UScalar.cast .U64 z).val = enc v.bv := by
        rw [enc, le_add 8 8]; rw [hw, ← hv] at hz; congr 1 <;> refine le_ext fun b hb => ?_
        all_goals simp [-Nat.reducePow, UScalar.cast_val_eq, Nat.testBit_mod_two_pow, show b < 64 from hb, hz]
      simpa [Q, ha, hb, c, hi, hv] using this
    · simpa [Q, ha, hb, Ne.symm c] using h j (by omega)
  · rintro it it' ⟨a, b⟩ e h
    simp only [oracle.hash_seeds_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  rintro ⟨a, b⟩ hab
  step as ⟨x, hx⟩
  step with absorb8 x a hx as ⟨x, hx⟩
  step with absorb8 x b hx as ⟨x, hx⟩
  step as ⟨t, ht⟩
  have hab : ∀ i : Fin 8, le 8 a.val[i.val]!.val ++ le 8 b.val[i.val]!.val = enc s.val[i.val]!.bv := fun i => hab i i.2
  simp only [List.append_assoc, hab, oracle.NODE, byte_domains] at ht
  generalize (fun i : Fin 8 => shake128 _) = f at ht ⊢
  refine index_loop _ (fun n (y : keccak8.Stream8 × Array (Array U128 N) 8#usize) => Gives8 y.1 f (2 * n) ∧
    ∀ i : Fin 8, ∀ k < n, At (f i) (128 * k) y.2.val[i.val]!.val[k]!) _ _ _ _ (by simp) ⟨ht, by simp⟩ ?_ ?_
  · rintro n it it' ⟨t, o⟩ hn e ⟨h1, h2⟩
    simp only [oracle.hash_seeds_loop1.body, e, bind_tc_ok, oracle.hash_seeds_loop1_loop0]
    step with squeeze_blocks_spec t h1 as ⟨b, t, hb, ht⟩
    refine spec_bind (fill_loop _ (fun i (v : Array U128 N) => v.val = (o.val[i]!.set n b.val[i]!).val) _ _ _ (by simp) (by simp) ?_ ?_)
      fun r hr => (spec_ok _).2 ⟨_, rfl, ht, fun i k hk => ?_⟩
    · intro i it it' x _ hi e _ hx
      have hi : i.val < 8 := by simpa using hi
      simp only [oracle.hash_seeds_loop1_loop0.body, e, bind_tc_ok]
      step as ⟨v, hv⟩
      step as ⟨a, back, ha, hback⟩
      step as ⟨a', ha'⟩
      exact ⟨a', by rw [ha', ← hx i (.inr le_rfl), bang (by simpa), bang (l := b.val) (by simpa), ← hv, ← ha], by rw [hback]⟩
    · intro it it' x e
      simp [oracle.hash_seeds_loop1_loop0.body, e]
    · rw [hr.1 i (by simp) (by simp)]
      by_cases c : k = n.val
      · exact (hb i).congr (by simp [c, hn]) (by omega)
      · exact (h2 i k (by omega)).congr (by simp [Ne.symm c]) rfl
  · rintro it it' ⟨t, o⟩ e ⟨-, h⟩
    simp only [oracle.hash_seeds_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem digest_bit (h : Array U64 4#usize) {b} (hb : b < 256) : (digest h).getLsbD b = h.val[b / 64]!.val.testBit (b % 64) := by
  rw [← testBit_words, digest, Code.word, BitVec.getLsbD_ofNat, decide_eq_true hb]; rfl
theorem expand_seeds_spec (N u h p s) (q : Fin 8 → Fin 45056) (hq : ∀ i, p.val[i.val]!.val = (q i).val) :
    oracle.expand_seeds N (suite u) h p s ⦃ o => Rows (fun i => expand shake128 u (digest h) (q i) s.val[i.val]!.bv) o ⦄ := by
  cases u
  case Shake => exact spec_mono (hash_seeds_spec N h p s) fun o ho => by simp only [hq] at ho; exact ho
  simp only [oracle.expand_seeds, suite, oracle.expand_seeds_loop]
  refine spec_bind (fill_loop _ (fun i (v : U128) => v.bv = (digest h).setWidth 128 ^^^ .ofNat 128 (p.val[i]!.val <<< 64))
    _ _ _ (by simp) (by simp) ?_ ?_) fun x hx => spec_mono (aes128_ctr_spec N s x) fun o ho i => ?_
  · intro i it it' x _ hi e _ _
    have hi : i.val < 8 := by simpa using hi
    simp only [oracle.expand_seeds_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨z, hz, _⟩
    step as ⟨r, hr⟩
    refine ⟨_, BitVec.eq_of_getLsbD_eq fun t ht => ?_, by rw [hr]⟩
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, digest_bit _ (by omega), BitVec.getLsbD_ofNat, bang (l := p.val) (by simpa), ← hc]
    refine (congrArg (·.testBit t) (pair_val a _ hz)).trans ?_
    simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, UScalar.val_xor, Nat.testBit_xor]
    by_cases k : t < 64
    · simp [ht, Nat.div_eq_of_lt k, Nat.mod_eq_of_lt k, ha, show ¬ t ≥ 64 by omega]
    · rw [high_bit (k := 64) (by scalar_tac) (by omega), show t / 64 = 1 by omega, show t % 64 = t - 64 by omega]
      simp [ht, hb, show t ≥ 64 by omega]
  · intro it it' x e
    simp [oracle.expand_seeds_loop.body, e]
  · have := ho i
    dsimp only at this
    rwa [hx.1 i (by simp) (by simp), hq] at this
theorem words_spec {f} (N : Usize) (b : Slice U128) (a : Usize) (h : ∀ k < b.val.length, At f (128 * k) b.val[k]!)
    (hN : N.val % 2 = 0) (ha : a.val + N.val / 2 ≤ b.val.length) (hb : b.val.length < 100) :
    oracle.words N b a ⦃ w => ∀ j < N.val, At f (128 * a.val + 64 * j) w.val[j]! ⦄ := by
  unfold oracle.words oracle.words_loop
  step as ⟨n, hn⟩
  refine index_loop _ (fun k (w : Array U64 N) => ∀ j < 2 * k, At f (128 * a.val + 64 * j) w.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' w hi e hw
    simp only [oracle.words_loop.body, e, bind_tc_ok, lift]
    step as ⟨j, hj⟩
    step as ⟨v, hv⟩
    step as ⟨c, hc⟩
    step as ⟨w1, h1⟩
    step as ⟨j', hj'⟩
    step as ⟨v', hv'⟩
    step as ⟨z, hz, _⟩
    step as ⟨c', hc'⟩
    step as ⟨d, hd⟩
    step as ⟨w2, h2⟩
    obtain rfl : j' = j := by scalar_tac
    have hv : At f (128 * j'.val) v := (h _ (by omega)).congr (by rw [bang, hv]) rfl
    refine ⟨_, rfl, fun t ht => ?_⟩
    have : c.val < N.val ∧ d.val < N.val := by omega
    by_cases e1 : t = d.val
    · exact (hv.high (y := z) (by simp [*])).congr (by simp [h2, e1, this]) (by omega)
    by_cases e2 : t = c.val
    · exact hv.low.congr (by simp [h2, h1, e2, this, show d.val ≠ c.val by omega]) (by omega)
    · exact (hw t (by omega)).congr (by simp [h2, h1, Ne.symm e1, Ne.symm e2]) rfl
  · intro it it' w e hw
    simp only [oracle.words_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj => hw j (by omega)⟩
instance : Inhabited voleith.tree.Leaf := ⟨⟨default, default⟩⟩
theorem leaves_spec (u h p s) (q : Fin 8 → Fin 45056) (hq : ∀ i, p.val[i.val]!.val = (q i).val) : oracle.leaves (suite u) h p s ⦃ o =>
    ∀ i : Fin 8, let f := expand shake128 u (digest h) (q i) s.val[i.val]!.bv
      Starts f o.val[i.val]!.commitment ∧ ∀ j < 22, At f (256 + 64 * j) o.val[i.val]!.tape.val[j]! ⦄ := by
  unfold oracle.leaves oracle.leaves_loop
  step with expand_seeds_spec 13#usize u h p s q hq as ⟨b, hb⟩
  generalize hf : (fun i : Fin 8 => expand _ _ _ _ _) = f at hb
  simp only [fun i => congrFun hf i]
  refine spec_mono (fill_loop _ (fun i (v : voleith.tree.Leaf) => ∀ hi : i < 8,
    Starts (f ⟨i, hi⟩) v.commitment ∧ ∀ j < 22, At (f ⟨i, hi⟩) (256 + 64 * j) v.tape.val[j]!) _ _ _ (by simp) (by simp) ?_ ?_)
    fun o ho i => ho.1 i (by simp) (by simp) i.2
  · intro i it it' x _ hi e _ _
    have hi : i.val < 8 := by simpa using hi
    have := hb ⟨i, hi⟩
    simp only [oracle.leaves_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    rw [bang (by simpa), ← ha] at this
    step with words_spec 4#usize a.to_slice 0#usize (by simpa using this) rfl (by simp) (by simp) as ⟨c, hc⟩
    step as ⟨a', ha'⟩
    rw [ha', ← ha]
    step with words_spec 22#usize a.to_slice 2#usize (by simpa using this) rfl (by simp) (by simp) as ⟨t, ht⟩
    step as ⟨r, hr⟩
    exact ⟨⟨c, t⟩, fun _ => ⟨fun j hj => (hc j hj).congr rfl (Nat.zero_add _), ht⟩, by rw [hr]⟩
  · intro it it' x e
    simp [oracle.leaves_loop.body, e]
end VrfRefine.AsconRingHash
