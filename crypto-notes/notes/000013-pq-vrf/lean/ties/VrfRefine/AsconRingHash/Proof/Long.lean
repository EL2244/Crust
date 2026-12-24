import VrfRefine.AsconRingHash.Proof.Seeds
/-! # The first digest and the expansion of challenges -/
noncomputable section
namespace VrfRefine.AsconRingHash
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math VrfRefine.AsconRing
open Common (Bytes)
open Refine.Mldsa (read)
open ascon_ring_hash vrf_primitives Fips204.Keccak
open VrfRefine.Primitives (Took Gives Took8 Gives8 Permutes)
theorem first_message_spec (h c b) (hc : c.val.length = 22528) : oracle.first_message h c b ⦃ o => Starts (shake128 (1 :: ws h.val ++
    (List.range 4).flatMap (fun k => (List.finRange 8).flatMap fun j : Fin 8 => read (shake128 (head 10 j (digest h) ++
      (List.range 11264).flatMap fun i => le 8 c.val[2 * i + j.val / 4]!.val[j.val % 4]!.val)) (8 * k) 8) ++ bytes b.val)) o ⦄ := by
  unfold oracle.first_message oracle.first_message_loop0 oracle.first_message_loop1
  step as ⟨a, ha⟩
  step as ⟨x, hx⟩
  step as ⟨n, hn⟩
  have hn : n.val = 11264 := by simp [hn, hc]
  refine spec_bind (absorb8_loop (fun j i => c.val[2 * i + j.val / 4]!.val[j.val % 4]!.val) _ _ hx _ (fun k it it' y M hk e h => ?_)
    fun it it' y e => ?_) fun z hz => ?_
  · simp only [oracle.first_message_loop0.body, e, bind_tc_ok]
    iterate 13 step
    step with absorb8 y _ h as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    convert hz using 4 with j
    rw [bang (l := c.val) (by omega)]
    fin_cases j <;> simp [*]
  · simp only [oracle.first_message_loop0.body, e, bind_tc_ok]; rfl
  step as ⟨s, hs⟩
  have e : ∀ i : Fin 8, a.val[i.val]!.val = i := fun i => (ha i i.2).trans (Nat.zero_add _)
  simp only [hn, e, oracle.COMMITMENTS, byte_domains] at hs
  generalize List.range 11264 = r at hs ⊢
  step as ⟨y, hy⟩
  simp only [lift, bind_tc_ok]
  step as ⟨t, ht⟩
  generalize hf : (fun i : Fin 8 => shake128 _) = f at hs
  simp only [fun i => congrFun hf i]
  refine spec_bind (index_loop _ (fun k (p : keccak8.Stream8 × keccak.Xof) => Gives8 p.1 f k ∧ Took p.2 168 (1 :: ws h.val ++
    (List.range k).flatMap fun k => (List.finRange 8).flatMap fun j => read (f j) (8 * k) 8)) (fun x => Took x 168 (1 :: ws h.val ++
    (List.range 4).flatMap fun k => (List.finRange 8).flatMap fun j => read (f j) (8 * k) 8)) _ _ _ (by simp)
    ⟨hs, by simpa using ht⟩ ?_ ?_) fun x hx => by step*
  · rintro k it it' ⟨s, x⟩ hk e ⟨h1, h2⟩
    simp only [oracle.first_message_loop1.body, e, bind_tc_ok, lift]
    step with VrfRefine.Primitives.squeeze8_spec P s permutes h1 as ⟨w, s, hw, hs⟩
    step as ⟨x, hx⟩
    refine ⟨_, rfl, hs, ?_⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
    convert hx using 2
    rw [to_slice_val, ← ofFn_getElem w.property, List.ofFn_eq_map, ws, List.flatMap_map]
    exact congrArg (List.flatMap · _) (funext fun j => (hw j).symm)
  · rintro it it' ⟨s, x⟩ e ⟨-, h⟩
    simp only [oracle.first_message_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- Eight streams give their words in turn. -/
def dealt (f : Fin 8 → Stream) : Stream := fun i => f (.ofNat 8 (i / 8)) (8 * (i / 64) + i % 8)
theorem sb_dealt (f : Fin 8 → Stream) (t) : sb (dealt f) t = sb (f (.ofNat 8 (t / 64))) (64 * (t / 512) + t % 64) := by
  simp only [sb, dealt]
  rw [show t / 8 / 8 = t / 64 by omega, show 8 * (t / 8 / 64) + t / 8 % 8 = (64 * (t / 512) + t % 64) / 8 by omega,
    show t % 8 = (64 * (t / 512) + t % 64) % 8 by omega]
theorem At.dealt {f : Fin 8 → Stream} {i} {j : Fin 8} {x : U64} (h : At (f j) (64 * i) x) : At (dealt f) (64 * (8 * i + j)) x :=
  fun b hb => by
    have hb : b < 64 := hb
    rw [sb_dealt, h b hb]
    congr 2
    · ext; simp only [Fin.val_ofNat]; omega
    all_goals omega
theorem hash_challenge_spec (d h b) (hb : b.val.length % 4 = 0) : oracle.hash_challenge d h b ⦃ o => o.val.length = b.val.length ∧
    ∀ k < b.val.length, At (dealt fun j => shake128 (head (byte d) j (digest h))) (128 * k) o.val[k]! ⦄ := by
  unfold oracle.hash_challenge oracle.hash_challenge_loop0
  step as ⟨a, ha⟩
  step as ⟨x, hx⟩
  step as ⟨s, hs⟩
  have e : ∀ i : Fin 8, a.val[i.val]!.val = i := fun i => (ha i i.2).trans (Nat.zero_add _)
  simp only [e] at hs
  generalize (fun i : Fin 8 => shake128 _) = f at hs ⊢
  step as ⟨n, hn⟩
  have hn : 4 * n.val = b.val.length := by simp only [hn, Slice.len_val, Slice.length]; omega
  let I := fun k (o : Slice U128) => o.val.length = b.val.length ∧ ∀ t < k, At (dealt f) (128 * t) o.val[t]!
  refine index_loop _ (fun k (p : Slice U128 × keccak8.Stream8) => Gives8 p.2 f k ∧ I (4 * k) p.1) _ _ _ _ (by simp)
    ⟨hs, rfl, nofun⟩ ?_ ?_
  · rintro k it it' ⟨o, s⟩ hk e ⟨h1, h2⟩
    simp only [oracle.hash_challenge_loop0.body, e, bind_tc_ok, oracle.hash_challenge_loop0_loop0]
    step with squeeze8 s h1 as ⟨w, s, hw, hs⟩
    refine spec_bind (index_loop _ (fun j => I (4 * k.val + j)) (I (4 * (k.val + 1))) _ _ _ (by simp) h2 ?_ ?_)
      fun o ho => (spec_ok _).2 ⟨_, rfl, hs, ho⟩
    · rintro j it it' o hj e ⟨h3, h4⟩
      have hj : j.val < 4 := hj
      have := b.property
      simp only [oracle.hash_challenge_loop0_loop0.body, e, bind_tc_ok, lift]
      step as ⟨p, hp⟩
      step as ⟨x, hx⟩
      step as ⟨q, hq⟩
      step as ⟨r, hr⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz, _⟩
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨o', ho⟩
      refine ⟨_, rfl, by simp [ho, h3], fun t ht => ?_⟩
      by_cases c : t = v.val
      · refine (At.pair (o := 128 * t) (x := x) (y := y) ?_ ?_ (pair_val x y hz)).congr (by simp [ho, c, show v.val < o.val.length by omega]) rfl
        · exact (hw ⟨p, by omega⟩).dealt.congr (by rw [hx, bang]) (by simp only; omega)
        · exact (hw ⟨r, by omega⟩).dealt.congr (by rw [hy, bang]) (by simp only; omega)
      · exact (h4 t (by omega)).congr (by simp [ho, Ne.symm c]) rfl
    · intro it it' o e ho
      simp only [oracle.hash_challenge_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ho⟩
  · rintro it it' ⟨o, s⟩ e ⟨-, h⟩
    simp only [oracle.hash_challenge_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hn] at h⟩
theorem half_digest (h : Array U64 4#usize) {a b c d : U64} {x y : U128} (ha : a = h.val[0]) (hb : b = h.val[1]) (hc : c = h.val[2])
    (hd : d = h.val[3]) (hx : x.val = a.val ||| b.val <<< 64 % 2 ^ 128) (hy : y.val = c.val ||| d.val <<< 64 % 2 ^ 128) :
    y.bv ++ x.bv = digest h := by
  let f : Stream := fun i => .ofNat 256 (AsconRing.words h.val >>> (8 * i))
  have e : ∀ t, sb f t = h.val[t / 64]!.val.testBit (t % 64) := fun t => by
    rw [← testBit_words, sb, Fin.val_ofNat, show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.div_add_mod, decide_eq_true (by omega), Bool.true_and]
  have w : ∀ i (hi : i < 4), At f (64 * i) (h.val[i]'(by simpa)) := fun i hi t ht => by
    have ht : t < 64 := ht
    rw [e, show (64 * i + t) / 64 = i by omega, show (64 * i + t) % 64 = t by omega, bang]
  refine BitVec.eq_of_getLsbD_eq fun t ht => ?_
  rw [digest_bit _ ht, ← e, BitVec.getLsbD_append]
  split
  · exact (At.pair (ha ▸ w 0 (by omega)) (hb ▸ w 1 (by omega)) hx t ‹_›).trans (by rw [Nat.mul_zero, Nat.zero_add])
  · exact (At.pair (hc ▸ w 2 (by omega)) (hd ▸ w 3 (by omega)) hy (t - 128) (show _ < 128 by omega)).trans
      (congrArg (sb f) (by omega))
theorem expand_challenge_spec (u) (χ : Bool) (d : U8) (hd : byte d = if χ then 13 else 12) (h) (n : Usize) (hn : n.val % 4 = 0) :
    oracle.expand_challenge (suite u) d h n ⦃ v => v.val.length = n.val ∧
      ∀ k < n.val, At (spread shake128 u χ (digest h)) (128 * k) v.val[k]! ⦄ := by
  unfold oracle.expand_challenge oracle.expand_challenge_loop
  step as ⟨b, hb⟩
  have hl : b.val.length = n.val := by simp [hb]
  refine spec_bind (show _ ⦃ (o : alloc.vec.Vec U128) => o.val.length = n.val ∧
    ∀ k < n.val, At (spread shake128 u χ (digest h)) (128 * k) o.val[k]! ⦄ from ?_) fun o ho => ?_
  · cases u <;> simp only [suite, lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    · step as ⟨a, ha⟩
      step as ⟨c, hc⟩
      step as ⟨x, hx, _⟩
      step as ⟨a', ha'⟩
      step as ⟨c', hc'⟩
      step as ⟨x', hx', _⟩
      step as ⟨z, hz, _⟩
      simp only [backend.aes256_ctr, backend.portable.aes256_ctr]
      step as ⟨k, hk⟩
      step as ⟨k', hk'⟩
      step with VrfRefine.Primitives.aes256_spec _ k k' VrfRefine.Primitives.portable_rounds as ⟨e, he⟩
      step with VrfRefine.Primitives.fill_spec _ e z _ VrfRefine.Primitives.portable_rounds he as ⟨y, hy⟩
      have : z.bv = .ofNat 128 ((if χ then 13 else 12) <<< 56) := BitVec.eq_of_toNat_eq <| by
        have : d.val = if χ then 13 else 12 := by rw [← byte_val, hd]; split <;> rfl
        refine hz.trans ?_
        simp [this, U128.size, U128.numBits]
      rw [this, half_digest h ha hc ha' hc' (hk ▸ pair_val _ _ hx) (hk' ▸ pair_val _ _ hx')] at hy
      exact hl ▸ at_fill hy
    · step with hash_challenge_spec d h b.slice (by exact hl ▸ hn) as ⟨y, hy, hy'⟩
      rw [hd] at hy'
      exact hl ▸ ⟨hy, hy'⟩
  refine index_loop _ (fun k (v : alloc.vec.Vec U128) => v.val = o.val.take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e hv
    have := n.hBounds
    simp only [oracle.expand_challenge_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [hw, hv, hx, List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl⟩
  · intro it it' v e hv
    simp only [oracle.expand_challenge_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hv, List.take_of_length_le ho.1.le]⟩
end VrfRefine.AsconRingHash
