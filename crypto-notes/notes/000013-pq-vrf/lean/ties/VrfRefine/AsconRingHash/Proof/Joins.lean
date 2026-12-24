import VrfRefine.AsconRingHash.Proof.Long
import VrfRefine.AsconRingHash.Proof.Orders
import Vrf.Nizk.Proof.Along
import Vrf.Vole.Proof.Val
/-! # The crate's hashes compute the tables -/
noncomputable section
namespace VrfRefine.AsconRingHash
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math VrfRefine.AsconRing
open Common (Bytes)
open Refine.Mldsa (read)
open ascon_ring_hash vrf_primitives Fips204.Keccak
open VrfRefine.Primitives (Took Gives Took8 Gives8 Permutes)
section
variable {Z : Type} {V : Z → Type} (d : Vrf.Nizk.Digests V) (g : (y : d.Pt) → d.Ans y)
theorem val_mark (τ) : val g (d.run (d.ι.e τ)) = (d.ι.m τ).symm (g (.outer τ.1 fun j => g (.inner (d.parts τ.1 τ.2 j)))) := by
  rw [Vrf.Nizk.Digests.run, Vrf.Nizk.Into.hash_e, val_map, Vrf.Nizk.Digests.twice, val_bind, val_each]; rfl
theorem val_rest (y : d.ι.Rest) : val g (d.run y.1) = g (.rest y) := by rw [Vrf.Nizk.Digests.run, Vrf.Nizk.Into.hash_rest]; rfl
end
theorem unfolds : Unfolds := fun F u fill =>
  ⟨fun R x m v p r => val_mark δ (table F u fill) ⟨.inl (x, m, v, r), (R, p)⟩,
   fun σ l c γ => val_mark δ (table F u fill) ⟨.inr (σ, c, γ), l⟩,
   fun z h => val_rest δ (table F u fill) ⟨z, by rintro ⟨_ | _, _⟩ rfl <;> exact h⟩⟩

theorem Starts.digest {M x} {a : Array U64 4#usize} (h : Starts (shake128 M) a) (e : M = Use.string x) :
    digest a = x.digest shake128 := by subst e; exact digest_of h le_rfl
theorem ring_digest {l : Slice keys.PublicKey} (h : l.val.length = 1024) :
    oracle.ring l ⦃ a => digest a = (Use.ring fun i => state l.val[i.val]!).digest shake128 ⦄ :=
  spec_mono (ring_spec l h) fun _ ha => ha.digest <| by
    conv_lhs => rw [← ofFn_getElem h]
    simp only [Use.string, List.ofFn_eq_map, List.flatMap_map, ofBlock_state]
theorem loaded {r R} (h : Loaded crate r R) : digest r.hash = (Use.ring R).digest shake128 := by
  have := ring_digest (l := r.keys.slice) h.size
  rw [show oracle.ring _ = _ from h.hash, spec_ok] at this
  rw [this, ← funext h.keys]; rfl
theorem bit_eq {a b i j : ℕ} (h : a.testBit i = b.testBit j) : bit a i = bit b j := by rw [bit, bit, h]
theorem el_at {f o n} {x : U128} (h : At f o x) (hn : o + 128 ≤ 8 * n) : VrfRefine.Primitives.el x = element (lead f n) o :=
  congrArg Faest.GF.mk (h.word hn)
theorem lane_string (l : List (Array U64 4#usize)) (j : Fin 8) : (List.ofFn (lanes.lane j (commitments l))).flatMap enc =
    (List.range 11264).flatMap fun i => le 8 l[2 * i + j.val / 4]!.val[j.val % 4]!.val := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine (congrArg _ List.ofFn_eq_map).trans ((List.flatMap_map ..).trans (congrArg (List.flatMap · _) (funext fun k => le_ext fun b hb => ?_)))
  have := k.2; have := j.2
  have e : listed (commitments l) ((8 * k.val + j) / 4) = digest l[2 * k.val + j.val / 4]! := by
    simp only [listed, commitments, num_idx, Fin.val_ofNat]; congr 2; omega
  refine (BitVec.getLsbD_extractLsb' ..).trans ?_
  rw [e, digest_bit _ (by omega), decide_eq_true (show b < 64 from hb), Bool.true_and]
  congr 3 <;> omega
theorem digest_word (f : Stream) {k} (hk : k < 4) : read f (8 * k) 8 = le 8 ((word (lead f 32) 0 256).toNat >>> (64 * k)) :=
  VrfRefine.Primitives.bytes_ext (by simp [Refine.Mldsa.read]) fun b hb => by
    have hb : b < 8 * 8 := by simpa [Refine.Mldsa.read] using hb
    rw [read_bit _ _ _ _ hb, VrfRefine.Primitives.le_bit, Nat.testBit_shiftRight, Code.word, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow,
      Nat.shiftRight_zero, lead_bit _ (by omega), decide_eq_true hb, decide_eq_true (by omega), show 8 * (8 * k) = 64 * k by omega]
    rfl
theorem message_string (b : Array U8 2112#usize) (h : word (bnum b.val) (11 * 1195) 7 = 0) : bytes b.val =
    pack 1644 (fun p : {i // G.lead i} × Wire c10 => 1195 * p.1.1 + wire p.2) (fun p => (Code.fix (bnum b.val) 0).1 p.1 p.2) ++
    pack 468 (fun p : G.E × W.S.Mask => 12 * Crt.index p.1 + Code.mask p.2) fun p => garbled (bnum b.val) (8 * 1644) p.1 p.2 := by
  have e := le_number (bytes b.val)
  rw [bytes_length, b.property, show (2112#usize : Usize).val = 1644 + 468 from rfl, le_add] at e
  rw [← e, pack_eq (m := bnum b.val) (a := 0) (fun p => by rw [← add_assoc]; rfl) fun t ht o => ?_,
    pack_eq (m := bnum b.val) (a := 8 * 1644) (fun p => by rw [← add_assoc]; rfl) fun t ht _ => ?_]
  · rfl
  · obtain ⟨x, hx⟩ := index_onto (show t / 12 < 312 by omega)
    obtain ⟨m, hm⟩ := mask_onto (show t % 12 < 12 by omega)
    exact ⟨(x, m), by simp only [hx, hm]; omega⟩
  · by_cases c : t < 11 * 1195
    · obtain ⟨w, hw⟩ := wire_onto (show t % 1195 < 1195 by omega)
      exact ⟨(⟨⟨t / 1195, show _ < 11 by omega⟩, trivial⟩, w), by simp only [hw]; omega⟩
    · have := congrArg (·.getLsbD (t - 11 * 1195)) h
      simp only [Code.word, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, show 11 * 1195 + (t - 11 * 1195) = 0 + t by omega, o,
        show t - 11 * 1195 < 7 by omega] at this
      simp at this
theorem label_string (a : Array U64 19#usize) (h : AsconRing.words a.val < 2 ^ 1195) : ws a.val = pack 152 wire (label a) := by
  rw [ws_eq, a.property, pack_eq (m := AsconRing.words a.val) (a := 0) (fun _ => by rw [Nat.zero_add]; rfl) fun t _ o => wire_onto ?_]
  · rfl
  · by_contra c
    rw [high_bit h (by omega)] at o; cases o

theorem computes (u fill) : Computes crate u (tables shake128 u fill) := by
  obtain ⟨hs, hf, hr⟩ := unfolds shake128 u fill
  refine ⟨spec_mono key_point_spec fun _ => state_of, fun x => spec_mono (input_point_spec x) fun _ => state_of, fun x v => ?_,
    fun l h => spec_mono (ring_spec l h) fun _ _ => trivial, ?_, fun h p s hp => ?_, fun h p s x hp => ?_, fun h l hl hb => ?_,
    fun h c b hc hb => ?_, fun h => ?_, fun h α β => ?_, fun h => ?_, fun h a c => ?_, fun h f hf => ?_⟩
  · refine spec_mono (output_spec x v) fun y hy => funext fun i => ?_
    rw [out, fixed, hy, Refine.Mldsa.read, fix_ofFn, Nat.zero_add, ← ofBlock_state]; rfl
  · rintro s R v r rfl hR
    refine spec_mono (statement_spec s.suite _ _ _ v r) fun a ha => (ha.digest ?_).trans (hs ..).symm
    rw [← loaded hR, Use.string, enc_digest, ofBlock_state, ← bytes_length]; rfl
  · refine spec_mono (expand_seeds_spec 2#usize u h p s (fun i => ⟨_, (hp i i.2).trans (by decide)⟩) fun _ => rfl) fun o ho i hi => ?_
    rw [hr _ (by exact hp i hi), plain, dif_pos (hp i hi)]
    exact Prod.ext ((ho ⟨i, hi⟩ 0 (by decide)).word (by decide)) ((ho ⟨i, hi⟩ 1 (by decide)).word (by decide))
  · refine spec_bind (leaves_spec u h p s (fun i => ⟨_, (spotOf_bounds (x i)).2⟩) hp) fun o ho => (spec_ok _).2 fun i => ?_
    obtain ⟨a, b⟩ := ho i
    have b := fun t (ht : t < 1408) => bit_eq ((words_bit (l := o.val[i.val]!.tape.val) (fun j hj => b j (by simpa using hj)) (by simpa using ht)).trans
      (lead_bit (n := 208) _ (by omega)).symm)
    rw [hr _ (by exact trivial), show (Array.from (o.val.map leaf) _).val[i.val]! = leaf o.val[i.val]! by simp]
    exact Prod.ext (digest_of a (by decide)) (Prod.ext (funext fun w => b _ ((wire_lt w).trans (by decide)))
      (funext₂ fun m t => b _ (by have := mask_lt m; have : t.val < 11 := t.2; omega)))
  · refine spec_mono (labels_spec h l hl) fun o ho => ⟨fun a ha => ?_, fun e m => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact bang hi ▸ (ho i (by simpa using hi)).1
    · have := index_lt e; have := mask_lt m
      rw [hr _ (by exact rfl)]
      refine bit_eq (((ho _ (index_lt e)).2 _ (mask_lt m)).trans ?_)
      rw [lead_bit _ (by omega), label_string _ (hb _ (by rw [bang (by omega)]; exact List.getElem_mem _))]; rfl
  · refine spec_mono (first_message_spec h c b hc) fun a ha => (ha.digest ?_).trans (hf ..).symm
    rw [Use.string, enc_digest, List.append_assoc (_ ++ _), ← message_string b hb]
    refine congrArg (1 :: ws h.val ++ · ++ bytes b.val) (List.flatMap_congr fun k hk => ?_)
    rw [List.ofFn_eq_map, List.flatMap_map]
    refine List.flatMap_congr fun j _ => ?_
    rw [digest_word _ (List.mem_range.1 hk), ← lane_string]; rfl
  · have : voleith.MATRIX_LEN = ok 4812#usize := const_eq <| by
      simp only [voleith.MATRIX_LEN, voleith.COLUMNS, voleith.LINES, params.WITNESS_BITS, masks_eq, params.SELECTOR_BITS, params.LINE_CHECKS]
      step*
    change spec (oracle.line_matrix (suite u) h) _
    simp only [oracle.line_matrix, this, bind_tc_ok]
    refine spec_mono (expand_challenge_spec u false _ (by simp) h _ rfl) fun v hv => ⟨hv.1, fun r k => ?_⟩
    have := column_lt k; have := r.2
    rw [hr _ (by exact trivial)]
    exact el_at (hv.2 _ (show _ < 4812 by omega)) (by omega)
  · change spec (oracle.second_message h α β) _
    simp only [oracle.second_message, lift, bind_tc_ok]
    refine spec_mono (hash_message_spec ..) fun a ha => (ha.digest (x := .second _ _ _) ?_).trans (hr (.second ..) trivial).symm
    simp [Use.string, enc_digest, ofField_elements]
  · refine spec_mono (expand_challenge_spec u true _ (by simp) h _ (by simp)) fun v hv => ⟨by simpa using hv.1, fun k => ?_⟩
    have := check_lt k
    rw [hr _ (by exact trivial)]
    exact el_at (hv.2 _ (by simpa)) (by omega)
  · change spec (oracle.third_message h a c) _
    simp only [oracle.third_message, lift, bind_tc_ok]
    refine spec_mono (hash_message_spec ..) fun o ho => (ho.digest (x := .third _ _ _) ?_).trans (hr (.third ..) trivial).symm
    simp only [Use.string, Fin.rev_rev, enc_digest, to_slice_val, oracle.THIRD_MESSAGE, byte_domains]
    rw [← ofField_elements a.property]; simp; rfl
  · refine spec_mono (grinding_spec h f hf) fun (b, w) ho i hi c hc => ?_
    obtain ⟨hb, hw⟩ := ho i hi
    rw [hr _ (by exact trivial), hr _ (by exact trivial)]; rw [← hc] at hb hw
    obtain ⟨F, hF⟩ : ∃ F, F = shake128 := ⟨_, rfl⟩
    rw [← hF] at hb hw ⊢
    refine ⟨funext fun p => bit_eq ?_, Nat.eq_of_testBit_eq fun t => ?_⟩
    · have : p.1.1.val < 11 := p.1.1.2; have : p.1.2.val < 11 := p.1.2.2
      exact (hb _ (show _ < 128 by omega)).trans ((lead_bit _ (by omega)).trans (congrArg (sb _) (Nat.zero_add _).symm)).symm
    · have : b.val[i]!.val / 2 ^ 121 < 2 ^ 7 := Nat.div_lt_of_lt_mul b.val[i]!.hBounds
      rw [add_comm, show 128 = 2 ^ 7 from rfl, Nat.testBit_two_pow_mul_add _ this, show 512 = 2 ^ 9 from rfl, Nat.testBit_mod_two_pow,
        Nat.testBit_div_two_pow]
      refine .trans ?_ (BitVec.getLsbD_ofNat ..).symm
      rw [Nat.testBit_shiftRight]
      by_cases c : t < 16
      · rw [lead_bit _ (by omega), decide_eq_true c, Bool.true_and]
        split
        · exact (hb _ (show _ < 128 by omega)).trans (by congr 1; omega)
        · rw [decide_eq_true (by omega), Bool.true_and]; exact (hw _ (show _ < 64 by omega)).trans (by congr 1; omega)
      · simp [c, show ¬ t < 7 by omega, show ¬ t - 7 < 9 by omega]
theorem joins : Joins := ⟨computes, fun _ _ => loaded⟩
end VrfRefine.AsconRingHash
