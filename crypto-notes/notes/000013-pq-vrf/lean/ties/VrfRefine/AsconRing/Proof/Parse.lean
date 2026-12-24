import VrfRefine.AsconRing.Proof.ParseWrite
/-! # Reading and writing proofs -/
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)

theorem to_bytes_spec {p v π e} (h : Shows p v π e) : proof.Proof.to_bytes p ⦃ b => decode (bytes b.val) = some (v, π, e) ⦄ := by
  obtain ⟨n, l, hn⟩ := h.lay
  refine spec_mono hn.write fun b hb => ?_
  rw [Nat.mod_eq_of_lt l] at hb
  obtain ⟨v', π', e', d, h'⟩ := Lays.decode (b := bytes b.val) (hb ▸ hn) (by simp) (h.opening.chal ▸ h.opening.allowed)
    (h.opening.chal ▸ h.opening.size)
  rw [d, h.eq h']
theorem first_bytes_spec {f x y} (h : Sends f x y) : proof.FirstMessage.to_bytes f ⦃ b =>
    word (bnum b.val) (11 * 1195) 7 = 0 ∧ fix (bnum b.val) 0 = x ∧ garbled (bnum b.val) (8 * 1644) = y ⦄ := by
  obtain ⟨n, l, -, hn⟩ := h.lay 0 0
  refine spec_mono hn.write fun b hb => ?_
  rw [hb, Nat.mod_eq_of_lt l]
  exact ⟨word_zero.2 hn.pad.symm, hn.sends.eq h⟩
theorem eq_of_bits {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) (h : ∀ i < k, bit a i = bit b i) : a = b :=
  Nat.eq_of_testBit_eq fun i => by
    by_cases c : i < k
    · exact bit_inj.1 (h i c)
    · have := Nat.pow_le_pow_right two_pos (not_lt.1 c)
      rw [Nat.testBit_lt_two_pow (ha.trans_le this), Nat.testBit_lt_two_pow (hb.trans_le this)]
theorem list_ext {α} [Inhabited α] {l m : List α} (h : l.length = m.length) (e : ∀ i < l.length, l[i]! = m[i]!) : l = m :=
  List.ext_getElem h fun i h1 h2 => by rw [← getElem!_pos, ← getElem!_pos, e i h1]
theorem array_ext {α N} [Inhabited α] {a b : Array α N} (e : ∀ i < N.val, a.val[i]! = b.val[i]!) : a = b :=
  Aeneas.Std.Array.ext _ _ (list_ext (by simp) (by simpa using e))
theorem at_mem {α N} [Inhabited α] (a : Array α N) {i : ℕ} (h : i < N.val) : a.val[i]! ∈ a.val := by
  rw [getElem!_pos _ _ (by simpa using h)]; exact List.getElem_mem _
theorem Sends.inj {f f' x y} (h : Sends f x y) (h' : Sends f' x y) : f = f' := by
  have a : f.corrections = f'.corrections := array_ext fun g hg => Aeneas.Std.Array.ext _ _ <| words_inj (by simp) <|
    eq_of_bits (h.short _ (at_mem _ hg)) (h'.short _ (at_mem _ hg)) fun i hi => by
      obtain ⟨w, rfl⟩ := wire_onto hi
      exact congrFun ((h.fix ⟨⟨g, hg⟩, trivial⟩).symm.trans (h'.fix ⟨⟨g, hg⟩, trivial⟩)) w
  have b : f.garbled = f'.garbled := array_ext fun g hg => (UScalar.eq_equiv ..).2 <|
    eq_of_bits (h.narrow _ (at_mem _ hg)) (h'.narrow _ (at_mem _ hg)) fun i hi => by
      obtain ⟨m, rfl⟩ := mask_onto hi
      obtain ⟨e, rfl⟩ := index_onto hg
      exact (h.garbled e m).symm.trans (h'.garbled e m)
  cases f; cases f'; simp_all
theorem rank_onto {l : List ℕ} (h : l.Pairwise (· < ·)) {i : ℕ} (hi : i < l.length) : ∃ p ∈ l, l.countP (· < p) = i := by
  induction l generalizing i with
  | nil => cases hi
  | cons a l ih =>
    obtain ⟨ha, h⟩ := List.pairwise_cons.1 h
    rcases i with _ | i
    · exact ⟨a, by simp, List.countP_eq_zero.2 fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · simpa using (ha x hx).le⟩
    · obtain ⟨p, hp, e⟩ := ih h (i := i) (by simpa using hi)
      exact ⟨p, by simp [hp], by rw [List.countP_cons_of_pos (by simpa using ha p hp), e]⟩
theorem elements_inj {N : Usize} {a b : Array U128 N} (h : elements (n := N.val) a.val = elements b.val) : a = b :=
  array_ext fun i hi => el_inj (congrFun h ⟨i, hi⟩)
theorem Shows.inj {p p' v π e} (h : Shows p v π e) (h' : Shows p' v π e) : p = p' := by
  have c : p.opening.challenge = p'.opening.challenge := (UScalar.eq_equiv ..).2 <| by
    rw [← Nat.div_add_mod p.opening.challenge.val (2 ^ 121), ← Nat.div_add_mod p'.opening.challenge.val (2 ^ 121), ← h.spare,
      ← h'.spare]
    refine congrArg _ (eq_of_bits (k := 121) (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) fun i hi => ?_)
    have := congrFun (h.opening.chal.symm.trans h'.opening.chal)
      ⟨⟨⟨i / 11, show i / 11 < 11 by omega⟩, ⟨i % 11, show i % 11 < 11 by omega⟩⟩, trivial⟩
    simp only [chal, Nat.zero_add, Nat.div_add_mod, bit_inj] at this
    simp only [bit_inj, Nat.testBit_mod_two_pow, this]
  have s : p.opening.seeds = p'.opening.seeds := by
    obtain ⟨r, -, r1, r2⟩ := spec_imp_exists (opened_nodes_spec p.opening.challenge)
    rw [← h.opening.chal] at r2
    refine alloc.vec.Vec.ext _ _ (list_ext (h.opening.size.trans h'.opening.size.symm) fun i hi => ?_)
    obtain ⟨q, hq, rfl⟩ := rank_onto r1 (i := i) (by rwa [r2.length_eq, ← h.opening.size])
    rw [r2.countP_eq]
    exact ueq (List.map_inj_left.1 (h.opening.seeds.symm.trans h'.opening.seeds) q (r2.mem_iff.1 hq))
  have d : p.opening.hidden_commitments = p'.opening.hidden_commitments := array_ext fun i hi =>
    digest_inj ((h.opening.hidden ⟨i, hi⟩).symm.trans (h'.opening.hidden ⟨i, hi⟩))
  have e1 := state_inj (h.value.symm.trans h'.value)
  have e2 := ueq (h.sent.symm.trans h'.sent)
  have e3 := h.first.inj h'.first
  have e4 : p.alpha = p'.alpha := elements_inj (h.α.symm.trans h'.α)
  have e5 : p.polynomial = p'.polynomial := elements_inj (funext fun k => by
    rw [← Fin.rev_rev k]; exact congrFun (h.a.symm.trans h'.a) (Fin.rev k))
  have e6 := (UScalar.eq_equiv ..).2 (h.ctr.symm.trans h'.ctr)
  clear h h'
  obtain ⟨_, _, _, _, _, ⟨_, _, _⟩, _⟩ := p; obtain ⟨_, _, _, _, _, ⟨_, _, _⟩, _⟩ := p'
  simp_all
/-- What is read is written back. -/
theorem round_trip {b : Slice U8} {p} (l : b.val.length = 4428) (h : Lays (bnum b.val) p) :
    proof.Proof.to_bytes p ⦃ c => c.val = b.val ⦄ :=
  spec_mono h.write fun c hc => bnum_inj (by simp [l]) (hc.trans (Nat.mod_eq_of_lt (l ▸ bnum_lt _)))
theorem decode_inj {b b' d} (h : decode b = some d) (h' : decode b' = some d) : b = b' := by
  have key : ∀ {b}, decode b = some d → ∃ p, Shows p d.1 d.2.1 d.2.2 ∧ proof.Proof.to_bytes p ⦃ c => bytes c.val = b ⦄ := fun {b} h => by
    have l : b.length = 4428 := by
      by_contra c
      rw [decode, if_neg fun w => c w.1] at h; cases h
    have := @usize_big
    obtain ⟨s, rfl⟩ : ∃ s : Slice U8, bytes s.val = b := ⟨.from (unbytes b) (by simp; omega), by simp⟩
    obtain ⟨p | x, -, hr⟩ := spec_imp_exists (from_bytes_lays s)
    · obtain ⟨v, π, e, hd, hs⟩ := hr.2.1.decode l hr.2.2.1 hr.2.2.2
      obtain rfl : (v, π, e) = d := Option.some.inj (hd.symm.trans h)
      exact ⟨p, hs, spec_mono (round_trip hr.1 hr.2.1) fun c hc => by rw [hc]⟩
    · rw [hr.1] at h; cases h
  obtain ⟨p, s, t⟩ := key h
  obtain ⟨p', s', t'⟩ := key h'
  obtain rfl := s.inj s'
  obtain ⟨c, e, rfl⟩ := spec_imp_exists t
  rwa [e, spec_ok] at t'
theorem eq_ok' {α} {r : Result α} {c : α} (h : r ⦃ x => x = c ⦄) : r = ok c := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists h; exact e
theorem public_write {n} {k : keys.PublicKey} (h : words k.val = cut n 0 320) :
    keys.PublicKey.to_bytes k ⦃ b => bnum b.val = n % 2 ^ 320 ⦄ := by
  unfold keys.PublicKey.to_bytes
  simp only [bind_tc_ok, lift, Array.to_slice_mut]
  have h0 : Upto n 40 0 (Array.repeat 40#usize 0#u8).val := Upto.zero ..
  refine spec_bind (h0.slice.words _ _ rfl h (by simp) (by simp)) fun _ h1 => ?_
  exact (spec_ok _).2 (Upto.back (N := 40#usize) h1 _).eq
theorem public_read (b) : keys.PublicKey.from_bytes b ⦃ k => words k.val = cut (bnum b.val) 0 320 ⦄ := by
  unfold keys.PublicKey.from_bytes
  simp only [bind_tc_ok, lift]
  step as ⟨a, ha⟩
  rwa [to_slice_val] at ha
theorem secret_read (b) : keys.SecretKey.from_bytes b ⦃ k => key k = keyAt (bnum b.val) 0 ∧ k.k3.val < 2 ^ 32 ∧
    keys.SecretKey.to_bytes k = ok b ⦄ := by
  unfold keys.SecretKey.from_bytes
  simp only [bind_tc_ok, lift]
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  rw [to_slice_val] at hx hy hz
  replace hx : x.val = cut (bnum b.val) 0 64 := hx
  replace hy : y.val = cut (bnum b.val) 64 64 := hy
  replace hz : z.val = cut (bnum b.val) 128 32 := hz
  refine ⟨?_, hz ▸ cut_lt .., eq_ok' ?_⟩
  · have w : ∀ q < 3, ∀ j < 64, bit (words [x, y, z]) (64 * q + j) = bit [x, y, z][q]!.val j := fun q _ j _ => by
      rw [bit_inj, testBit_words, show (64 * q + j) / 64 = q by omega, show (64 * q + j) % 64 = j by omega]
    refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
    · exact (w 0 (by omega) _ (ZMod.val_lt j)).trans ((congrArg (bit · _) hx).trans (bit_cut (ZMod.val_lt j)))
    · exact (w 1 (by omega) _ (ZMod.val_lt j)).trans ((congrArg (bit · _) hy).trans (bit_cut (ZMod.val_lt j)))
    · exact (w 2 (by omega) _ (j.2.trans (by omega))).trans ((congrArg (bit · _) hz).trans (bit_cut j.2))
  · unfold keys.SecretKey.to_bytes
    simp only [bind_tc_ok, lift, Array.to_slice_mut]
    have h0 : Upto (bnum b.val) 20 0 (Array.repeat 20#usize 0#u8).val := Upto.zero ..
    refine spec_bind (h0.slice.write _ _ _ rfl hx (by simp) (by simp) (by simp)) fun _ h1 => ?_
    refine spec_bind ((Upto.back (N := 20#usize) h1 _).slice.write _ _ _ rfl hy (by simp) (by simp) (by simp)) fun _ h2 => ?_
    refine spec_bind ((Upto.back (N := 20#usize) h2 _).slice.write _ _ _ rfl hz (by simp) (by simp) (by simp)) fun _ h3 => ?_
    refine (spec_ok _).2 (Aeneas.Std.Array.ext _ _ (bnum_inj (by simp) ((Upto.back (N := 20#usize) h3 _).eq.trans ?_)))
    exact Nat.mod_eq_of_lt (by have := bnum_lt b.val; rwa [b.property] at this)
theorem parses : Parses := by
  refine ⟨secret_read, fun b => spec_mono (public_read b) fun k hk => ⟨(state_of hk).symm, eq_ok' (spec_mono (public_write hk) fun c hc => ?_)⟩,
    fun k => ?_, fun _ => rfl, fun b => spec_mono (from_bytes_lays b) fun r h => ?_, fun _ _ _ => decode_inj⟩
  · refine Aeneas.Std.Array.ext _ _ (bnum_inj (by simp) (hc.trans (Nat.mod_eq_of_lt ?_)))
    have := bnum_lt b.val; rwa [b.property] at this
  · have l : words k.val < 2 ^ 320 := by have := words_lt k.val; rwa [k.property] at this
    refine spec_mono (public_write (n := words k.val) (Nat.mod_eq_of_lt l).symm) fun b hb => eq_ok' (spec_mono (public_read b) fun k' hk => ?_)
    refine Aeneas.Std.Array.ext _ _ (words_inj (by simp) ?_)
    rw [hk, hb, cut, Nat.shiftRight_zero, Nat.mod_mod, Nat.mod_eq_of_lt l]
  · rcases r with p | x
    · obtain ⟨v, π, e, hd, -⟩ := h.2.1.decode (by simpa using h.1) h.2.2.1 h.2.2.2
      exact ⟨⟨fun _ => by simp [hd], fun _ => ⟨p, rfl⟩⟩, fun q e => by cases e; exact round_trip h.1 h.2.1⟩
    · exact ⟨⟨fun ⟨_, e⟩ => (nomatch e), fun c => absurd h.1 c⟩, fun _ e => nomatch e⟩
end VrfRefine.AsconRing
