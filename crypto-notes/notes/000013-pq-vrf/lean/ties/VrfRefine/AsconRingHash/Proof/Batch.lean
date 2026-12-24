import VrfRefine.AsconRingHash.Proof.Single
/-! # Batches of eight hashes -/
noncomputable section
namespace VrfRefine.AsconRingHash
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math VrfRefine.AsconRing
open Common (Bytes)
open Refine.Mldsa (read)
open ascon_ring_hash vrf_primitives Fips204.Keccak
open VrfRefine.Primitives (Took Gives Took8 Gives8 Permutes)
abbrev P := backend.Keccak.Insts.Vrf_primitivesKeccak8Permute
theorem permutes : Permutes P := fun s => VrfRefine.Primitives.permute8_spec s
theorem absorb8 {M} (x w) (h : Took8 x M) : keccak8.Xof8.absorb P x w ⦃ y => Took8 y fun i => M i ++ le 8 w.val[i.val]!.val ⦄ :=
  VrfRefine.Primitives.absorb8_spec P x w permutes h
theorem squeeze8 {f n} (s) (h : Gives8 s f n) :
    keccak8.Stream8.squeeze P s ⦃ w t => (∀ i : Fin 8, At (f i) (64 * n) w.val[i.val]!) ∧ Gives8 t f (n + 1) ⦄ :=
  spec_mono (VrfRefine.Primitives.squeeze8_spec P s permutes h) fun _ h => ⟨fun i => At.of_le (h.1 i), h.2⟩
theorem range_flatMap {α β : Type} [Inhabited α] (g : α → List β) {l : List α} {n} (h : l.length = n) :
    (List.range n).flatMap (fun k => g l[k]!) = l.flatMap g := by
  conv_rhs => rw [← ofFn_getElem h, List.ofFn_eq_map, List.flatMap_map]
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
/-- A loop that absorbs the word g i k into stream i at turn k. -/
theorem absorb8_loop {M} (g : Fin 8 → ℕ → ℕ) (n : Usize) (x) (h : Took8 x M)
    (body : Span × keccak8.Xof8 → Result (ControlFlow (Span × keccak8.Xof8) keccak8.Xof8))
    (hs : ∀ (k : Usize) it it' y M, k.val < n.val → nextOf it = ok (some k, it') → Took8 y M →
      body (it, y) ⦃ r => ∃ z, r = .cont (it', z) ∧ Took8 z fun i => M i ++ le 8 (g i k.val) ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) = ok (.done y)) :
    loop body (⟨0#usize, n⟩, x) ⦃ y => Took8 y fun i => M i ++ (List.range n.val).flatMap fun k => le 8 (g i k) ⦄ := by
  refine index_loop _ (fun k y => Took8 y fun i => M i ++ (List.range k).flatMap fun k => le 8 (g i k)) _ _ _ _ (by simp)
    (by simpa) ?_ ?_
  · intro i it it' y hi e h
    simpa only [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc] using hs i it it' y _ hi e h
  · intro it it' y e h
    rw [hd it it' y e]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
@[step] theorem consecutive_spec (f : U64) (h : f.val < 2 ^ 32) : oracle.consecutive f ⦃ a => ∀ i < 8, a.val[i]!.val = f.val + i ⦄ := by
  unfold oracle.consecutive oracle.consecutive_loop
  refine spec_mono (fill_loop _ (fun i (v : U64) => v.val = f.val + i) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r h i hi => h.1 i (by simp) (by simpa)
  · intro i it it' x _ hi e _ _
    have hi : i.val < 8 := by simpa using hi
    simp only [oracle.consecutive_loop.body, e, bind_tc_ok, lift]
    have := usize_cast_u64 i
    step as ⟨v, hv⟩
    step as ⟨a, ha⟩
    exact ⟨v, by omega, by rw [ha]⟩
  · intro it it' x e
    simp [oracle.consecutive_loop.body, e]
theorem le_head (d : U8) (i : ℕ) : le 8 (i <<< 8 % 2 ^ 64 ||| d.val) = byte d :: le 7 i := by
  rw [le_add 1 7, ← List.singleton_append, ← le_one]
  congr 1 <;> refine le_ext fun b hb => ?_
  · simp [-Nat.reducePow, Nat.testBit_mod_two_pow, show ¬ 8 ≤ b by omega]
  · simp [-Nat.reducePow, Nat.testBit_mod_two_pow, show 8 + b < 64 by omega, high_bit (n := d.val) (k := 8) (b := 8 + b) (byte d).2 (by omega)]
@[step] theorem start_batch_spec (d p h) :
    oracle.start_batch d p h ⦃ x => Took8 x fun i => head (byte d) p.val[i.val]!.val (digest h) ⦄ := by
  unfold oracle.start_batch oracle.start_batch_loop0 oracle.start_batch_loop1
  refine spec_bind (fill_loop _ (fun i (v : U64) => le 8 v.val = byte d :: le 7 p.val[i]!.val) _ _ _ (by simp) (by simp) ?_ ?_)
    fun a ha => ?_
  · intro i it it' x _ hi e _ _
    have hi : i.val < 8 := by simpa using hi
    simp only [oracle.start_batch_loop0.body, e, bind_tc_ok, lift]
    step as ⟨v, hv⟩
    step as ⟨w, hw, _⟩
    step as ⟨a, ha⟩
    refine ⟨_, ?_, by rw [ha]⟩
    rw [← le_head, UScalar.val_or, hw, hv]; simp [hi, U64.size, U64.numBits]
  · intro it it' x e
    simp [oracle.start_batch_loop0.body, e]
  step as ⟨x, hx⟩
  step with absorb8 x a hx as ⟨y, hy⟩
  refine spec_mono (absorb8_loop (fun _ k => h.val[k]!.val) _ _ hy _ (fun k it it' y M hk e h => ?_) fun it it' y e => ?_) fun z hz => ?_
  · have hk : k.val < 4 := hk
    simp only [oracle.start_batch_loop1.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    step with absorb8 y _ h as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    convert hz using 4 with i
    rw [hv]; simp [hk, -List.reduceReplicate]
  · simp only [oracle.start_batch_loop1.body, e, bind_tc_ok]; rfl
  · convert hz using 2 with i
    rw [ha.1 i (by simp) (by simp), head, enc_digest, range_flatMap (fun x : U64 => le 8 x.val) h.property]; rfl
theorem pair_val (x y : U64) {z : U128} (h : z.val = (UScalar.cast .U128 y).val <<< 64 % U128.size) :
    (UScalar.cast .U128 x ||| z).val = x.val ||| y.val <<< 64 % 2 ^ 128 := by
  rw [UScalar.val_or, h]; simp [U128.size, U128.numBits]
theorem squeeze_blocks_spec {f n} (s) (h : Gives8 s f n) :
    oracle.squeeze_blocks s ⦃ b t => (∀ i : Fin 8, At (f i) (64 * n) b.val[i.val]!) ∧ Gives8 t f (n + 2) ⦄ := by
  unfold oracle.squeeze_blocks oracle.squeeze_blocks_loop
  step with squeeze8 s h as ⟨x, t, hx, ht⟩
  step with squeeze8 t ht as ⟨y, t, hy, ht⟩
  refine spec_bind (fill_loop _ (fun i (v : U128) => ∀ h : i < 8, At (f ⟨i, h⟩) (64 * n) v) _ _ _ (by simp) (by simp) ?_ ?_)
    fun a ha => (spec_ok _).2 ⟨fun i => ha.1 i (by simp) (by simp) i.2, ht⟩
  · intro i it it' x _ hi e _ _
    have hi : i.val < 8 := by simpa using hi
    simp only [oracle.squeeze_blocks_loop.body, e, bind_tc_ok, lift]
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨z, hz, _⟩
    step as ⟨a, ha⟩
    refine ⟨_, fun _ => At.pair (x := v) (y := w) ?_ ?_ (pair_val v w hz), by rw [ha]⟩
    · simpa [hv, hi] using hx ⟨i, hi⟩
    · simpa [hw, hi, mul_add] using hy ⟨i, hi⟩
  · intro it it' x e
    simp [oracle.squeeze_blocks_loop.body, e]
theorem grinding_spec (h) (c : U64) (hc : c.val < 2 ^ 32) : oracle.grinding h c ⦃ b w => ∀ i < 8,
    At (shake128 (head 4 (c.val + i) (digest h))) 0 b.val[i]! ∧ At (shake128 (head 4 (c.val + i) (digest h))) 128 w.val[i]! ⦄ := by
  unfold oracle.grinding
  step as ⟨a, ha⟩
  step as ⟨x, hx⟩
  step as ⟨s, hs⟩
  step with squeeze_blocks_spec s hs as ⟨b, t, hb, ht⟩
  step with squeeze8 t ht as ⟨w, t, hw, _⟩
  intro i hi
  simp only [oracle.GRINDING, byte_domains] at hb hw
  exact ha i hi ▸ ⟨hb ⟨i, hi⟩, hw ⟨i, hi⟩⟩
theorem label_batch_spec (h l) (f : Usize) (hf : f.val + 8 ≤ l.val.length) (hf' : f.val < 2 ^ 16) : oracle.label_batch h l f ⦃ w =>
    ∀ i < 8, At (shake128 (head 11 (f.val + i) (digest h) ++ ws l.val[f.val + i]!.val)) 0 w.val[i]! ⦄ := by
  unfold oracle.label_batch oracle.label_batch_loop0
  have := usize_cast_u64 f
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨x, hx⟩
  refine spec_bind (absorb8_loop (fun i k => l.val[f.val + i]!.val[k]!.val) _ _ hx _ (fun k it it' y M hk e h => ?_)
    fun it it' y e => ?_) fun z hz => ?_
  · have hk : k.val < 19 := by simpa using hk
    simp only [oracle.label_batch_loop0.body, e, bind_tc_ok, oracle.label_batch_loop0_loop0]
    refine spec_bind (fill_loop _ (fun i (v : U64) => v.val = l.val[f.val + i]!.val[k.val]!.val) _ _ _ (by simp) (by simp) ?_ ?_) fun w hw => ?_
    · intro i it it' x _ hi e _ _
      have hi : i.val < 8 := by simpa using hi
      simp only [oracle.label_batch_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨j, hj⟩
      step as ⟨b, hb⟩
      step as ⟨v, hv⟩
      step as ⟨a, ha⟩
      refine ⟨v, ?_, by rw [ha]⟩
      rw [hv, hb, ← hj, getElem!_pos l.val j.val (by omega), getElem!_pos _ k.val (by simpa)]
    · intro it it' x e
      simp [oracle.label_batch_loop0_loop0.body, e]
    step with absorb8 y _ h as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    convert hz using 4 with i
    rw [hw.1 i (by simp) (by simp)]
  · simp only [oracle.label_batch_loop0.body, e, bind_tc_ok]; rfl
  step as ⟨s, hs⟩
  step with squeeze8 s hs as ⟨w, t, hw, _⟩
  intro i hi
  have := hw ⟨i, hi⟩
  rw [range_flatMap (fun x : U64 => le 8 x.val) (by simp), ha i hi, ‹(UScalar.cast _ f).val = _›] at this
  simpa [ws] using this
theorem const_eq {r : Result Usize} {n : Usize} (h : r ⦃ c => c.val = n.val ⦄) : r = ok n := by
  obtain ⟨c, e, h⟩ := spec_imp_exists h
  rw [e, UScalar.eq_of_val_eq h]
theorem masks_eq : params.MASKS = ok 12#usize := const_eq <| by
  simp only [params.MASKS, params.POLYNOMIAL_MASKS, params.DEGREE, params.LINE_CHECKS]; step*
theorem labels_spec (h l) (hl : l.val.length = 312) : oracle.labels h l ⦃ o => ∀ e < 312, o.val[e]!.val < 2 ^ 12 ∧
    ∀ b < 12, o.val[e]!.val.testBit b = sb (shake128 (head 11 e (digest h) ++ ws l.val[e]!.val)) b ⦄ := by
  unfold oracle.labels oracle.labels_loop0
  refine spec_bind (show _ ⦃ n => n.val = 39 ⦄ by simp only [params.PRODUCTS, backend.BATCH]; step*) fun n hn => ?_
  have hB : backend.BATCH.val = 8 := by simp
  let Q := fun e (v : U64) => v.val < 2 ^ 12 ∧ ∀ b < 12, v.val.testBit b = sb (shake128 (head 11 e (digest h) ++ ws l.val[e]!.val)) b
  refine index_loop _ (fun k (o : Array U64 312#usize) => ∀ e < 8 * k, Q e o.val[e]!) _ _ _ _ (by simp) nofun ?_ ?_
  · intro k it it' o hk e ho
    simp only [oracle.labels_loop0.body, e, bind_tc_ok, oracle.labels_loop0_loop0]
    step as ⟨f, hf⟩
    have hf : f.val = 8 * k.val := by simpa using hf
    step with label_batch_spec h l f (by omega) (by omega) as ⟨w, hw⟩
    refine spec_bind (index_loop _ (fun j (o : Array U64 312#usize) => ∀ e < 8 * k.val + j, Q e o.val[e]!)
      (fun o => ∀ e < 8 * (k.val + 1), Q e o.val[e]!) _ _ _ (by simp) (by simpa using ho) ?_ ?_) fun o ho => (spec_ok _).2 ⟨_, rfl, ho⟩
    · intro i it it' o hi e ho
      have hi : i.val < 8 := by simpa using hi
      have hm := masks_eq
      simp only [oracle.labels_loop0_loop0.body, e, bind_tc_ok, hm]
      step as ⟨v, hv⟩
      step as ⟨m, hm, _⟩
      have hm : m.val = 2 ^ 12 := by rw [hm]; simp [U64.size, U64.numBits]
      step as ⟨a, ha⟩
      have ha : a.val = 8 * k.val := by simpa using ha
      step as ⟨j, hj⟩
      step as ⟨r, hr⟩
      step as ⟨p, hp⟩
      refine ⟨_, rfl, fun e he => ?_⟩
      by_cases c : e = j.val
      · have : Q e r := ⟨by rw [hr, hm]; omega, fun b hb => by
          have := hw i hi b (show _ < 64 by omega)
          rw [hr, hm, Nat.testBit_mod_two_pow, hv, c, hj, ha, ← hf, ← Nat.zero_add b, ← this]; simp [hb, hi]⟩
        simpa [hp, c, show j.val < 312 by omega] using this
      · simpa [hp, Ne.symm c] using ho e (by omega)
    · intro it it' o e ho
      simp only [oracle.labels_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [hB] at ho⟩
  · intro it it' o e ho
    simp only [oracle.labels_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hn] at ho⟩
end VrfRefine.AsconRingHash
