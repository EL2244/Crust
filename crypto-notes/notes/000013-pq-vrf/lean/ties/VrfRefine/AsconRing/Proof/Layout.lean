import VrfRefine.AsconRing.Proof.Challenge
import VrfRefine.AsconRing.Proof.Sums
import VrfRefine.AsconRing.Proof.Tables
/-! # Where the fields of a proof lie in its number -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)

/-- The l bits of n from bit a on. -/
def cut (n a l : ℕ) : ℕ := n >>> a % 2 ^ l
theorem cut_lt (n a l : ℕ) : cut n a l < 2 ^ l := Nat.mod_lt _ (by positivity)
theorem word_toNat (n a l : ℕ) : (word n a l).toNat = cut n a l := BitVec.toNat_ofNat ..
theorem word_zero {n a l : ℕ} : word n a l = 0 ↔ cut n a l = 0 := by rw [← word_toNat, ← BitVec.toNat_inj]; simp
theorem testBit_cut (n a l j : ℕ) : (cut n a l).testBit j = (decide (j < l) && n.testBit (a + j)) := by
  rw [cut, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
theorem bit_cut {n a l j : ℕ} (h : j < l) : bit (cut n a l) j = bit n (a + j) := by rw [bit_inj, testBit_cut]; simp [h]
theorem grow (n k l : ℕ) : n % 2 ^ k ||| cut n k l <<< k = n % 2 ^ (k + l) := (mod_add ..).symm
theorem skip {n k l : ℕ} (h : cut n k l = 0) : n % 2 ^ k = n % 2 ^ (k + l) := by rw [← grow, h]; simp
theorem cut_cut {n a l b k : ℕ} (h : b + k ≤ l) : cut (cut n a l) b k = cut n (a + b) k := Nat.eq_of_testBit_eq fun j => by
  simp only [testBit_cut, Nat.add_assoc]
  by_cases c : j < k <;> simp [c]
  omega
/-- Fields are added one after another. -/
theorem pushes (n k l m : ℕ) (f : ℕ → ℕ) (h : ∀ i < m, f i < 2 ^ l) : ∃ n', n' < 2 ^ (k + l * m) ∧
    (∀ a b, a + b ≤ k → cut n' a b = cut n a b) ∧ ∀ i < m, f i = cut n' (k + l * i) l := by
  have keep : ∀ n x k a b, a + b ≤ k → cut (n % 2 ^ k ||| x <<< k) a b = cut n a b := fun n x k a b hab =>
    Nat.eq_of_testBit_eq fun j => by
      simp only [testBit_cut, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
      by_cases c : j < b <;> simp [c]
      simp [show a + j < k by omega, show ¬ k ≤ a + j by omega]
  induction m with
  | zero => exact ⟨n % 2 ^ k, Nat.mod_lt _ (by positivity), fun a b hab => by simpa using keep n 0 k a b hab, by simp⟩
  | succ m ih =>
    obtain ⟨x, -, h1, h2⟩ := ih fun i hi => h i (by omega)
    have hm := h m (by omega)
    refine ⟨x % 2 ^ (k + l * m) ||| f m <<< (k + l * m), ?_, fun a b hab => by rw [keep _ _ _ _ _ (by omega), h1 _ _ hab], fun i hi => ?_⟩
    · refine Nat.or_lt_two_pow ((Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right two_pos (by nlinarith))) ?_
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.shiftLeft_eq, pow_add _ _ l, Nat.mul_comm]
      exact Nat.mul_lt_mul_of_pos_left hm (by positivity)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
      · rw [keep _ _ _ _ _ (by nlinarith), h2 i c]
      · refine Nat.eq_of_testBit_eq fun j => ?_
        simp only [testBit_cut, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
        by_cases c : j < l <;> simp [c]
        exact Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
theorem push (n k l w : ℕ) (h : w < 2 ^ l) : ∃ n', n' < 2 ^ (k + l) ∧
    (∀ a b, a + b ≤ k → cut n' a b = cut n a b) ∧ w = cut n' k l := by
  simpa using pushes n k l 1 (fun _ => w) fun _ _ => h

structure First (n a : ℕ) (f : proof.FirstMessage) : Prop where
  fix : ∀ g < 11, words f.corrections.val[g]!.val = cut n (a + 1195 * g) 1195
  pad : 0 = cut n (a + 11 * 1195) 7
  garbled : ∀ e < 312, f.garbled.val[e]!.val = cut n (a + 8 * 1644 + 12 * e) 12
structure Last (n : ℕ) (o : voleith.tree.Opening) : Prop where
  size : o.seeds.val.length ≤ 106
  seeds : ∀ i < 106, o.seeds.val[i]!.val = cut n (8 * 2360 + 128 * i) 128
  hidden : ∀ g < 11, words o.hidden_commitments.val[g]!.val = cut n (8 * 4056 + 256 * g) 256
  chal : o.challenge.val = cut n (8 * 4408) 128
/-- The number n holds the fields of p, with zeros between them. -/
structure Lays (n : ℕ) (p : proof.Proof) : Prop where
  value : words p.value.val = cut n 0 320
  salt : p.salt.val = cut n (8 * 40) 128
  first : First n (8 * 56) p.first_message
  α : ∀ i < 4, p.alpha.val[i]!.val = cut n (8 * 2168 + 128 * i) 128
  a : ∀ i < 8, p.polynomial.val[i]!.val = cut n (8 * 2232 + 128 * i) 128
  last : Last n p.opening
  ctr : p.counter.val = cut n (8 * 4424) 32

theorem First.keep {n n' a f} (h : First n a f) (k : ∀ x y, x + y ≤ a + 8 * 2112 → cut n' x y = cut n x y) : First n' a f :=
  ⟨fun g hg => by rw [k _ _ (by omega), h.fix g hg], by rw [k _ _ (by omega), ← h.pad], fun g hg => by rw [k _ _ (by omega), h.garbled g hg]⟩
theorem Sends.lay {f x y} (h : Sends f x y) (n a : ℕ) : ∃ n', n' < 2 ^ (a + 8 * 2112) ∧
    (∀ x y, x + y ≤ a → cut n' x y = cut n x y) ∧ First n' a f := by
  obtain ⟨n1, -, k1, e1⟩ := pushes n a 1195 11 (fun g => words f.corrections.val[g]!.val) fun g hg =>
    h.short _ (by rw [getElem!_pos _ _ (by simpa using hg)]; exact List.getElem_mem _)
  obtain ⟨n2, -, k2, e2⟩ := push n1 (a + 11 * 1195) 7 0 (by omega)
  obtain ⟨n3, l, k3, e3⟩ := pushes n2 (a + 8 * 1644) 12 312 (fun g => f.garbled.val[g]!.val) fun g hg =>
    h.narrow _ (by rw [getElem!_pos _ _ (by simpa using hg)]; exact List.getElem_mem _)
  refine ⟨n3, l, fun x y c => ?_, fun g hg => ?_, ?_, e3⟩
  · rw [k3 _ _ (by omega), k2 _ _ (by omega), k1 _ _ c]
  · rw [k3 _ _ (by omega), k2 _ _ (by omega), ← e1 g hg]
  · rw [k3 _ _ (by omega), ← e2]
theorem Shows.lay {p v π e} (h : Shows p v π e) : ∃ n < 2 ^ (8 * 4428), Lays n p := by
  obtain ⟨n1, -, -, e1⟩ := push 0 0 320 _ (p.value.property ▸ words_lt p.value.val : _ < 2 ^ (64 * (5#usize).val))
  obtain ⟨n2, -, k2, e2⟩ := push n1 (8 * 40) 128 _ p.salt.hBounds
  obtain ⟨n3, -, k3, e3⟩ := h.first.lay n2 (8 * 56)
  obtain ⟨n4, -, k4, e4⟩ := pushes n3 (8 * 2168) 128 4 (fun i => p.alpha.val[i]!.val) fun _ _ => UScalar.hBounds _
  obtain ⟨n5, -, k5, e5⟩ := pushes n4 (8 * 2232) 128 8 (fun i => p.polynomial.val[i]!.val) fun _ _ => UScalar.hBounds _
  obtain ⟨n6, -, k6, e6⟩ := pushes n5 (8 * 2360) 128 106 (fun i => p.opening.seeds.val[i]!.val) fun _ _ => UScalar.hBounds _
  obtain ⟨n7, -, k7, e7⟩ := pushes n6 (8 * 4056) 256 11 (fun i => words p.opening.hidden_commitments.val[i]!.val)
    fun i _ => by simpa using words_lt p.opening.hidden_commitments.val[i]!.val
  obtain ⟨n8, -, k8, e8⟩ := push n7 (8 * 4408) 128 _ p.opening.challenge.hBounds
  obtain ⟨n9, l, k9, e9⟩ := push n8 (8 * 4424) 32 _ p.counter.hBounds
  refine ⟨n9, l, ?_, ?_, e3.keep fun x y c => ?_, fun i hi => ?_, fun i hi => ?_,
    ⟨h.opening.size ▸ h.opening.allowed.2, fun i hi => ?_, fun i hi => ?_, ?_⟩, e9⟩
  · simp (disch := omega) only [k9, k8, k7, k6, k5, k4, k3, k2]; exact e1
  · simp (disch := omega) only [k9, k8, k7, k6, k5, k4, k3]; exact e2
  · simp (disch := omega) only [k9, k8, k7, k6, k5, k4]
  · simp (disch := omega) only [k9, k8, k7, k6, k5]; exact e4 i hi
  · simp (disch := omega) only [k9, k8, k7, k6]; exact e5 i hi
  · simp (disch := omega) only [k9, k8, k7]; exact e6 i hi
  · simp (disch := omega) only [k9, k8]; exact e7 i hi
  · simp (disch := omega) only [k9]; exact e8

/-! ## Wires and masks are numbered without gaps -/
theorem mask_lt (m : W.S.Mask) : mask m < 12 := by
  rcases m with (k | r) | a
  · exact (show k.val < 8 from k.2).trans (by omega)
  · have : r.val < 4 := r.2
    simp only [mask]; omega
  · exact a.elim
theorem mask_onto {n : ℕ} (h : n < 12) : ∃ m, mask m = n := by
  by_cases c : n < 8
  · exact ⟨.inl (.inl ⟨n, c⟩), rfl⟩
  · exact ⟨.inl (.inr ⟨n - 8, show n - 8 < 4 by omega⟩), by simp only [mask]; omega⟩
theorem First.sends {n a f} (h : First n a f) : Sends f (Code.fix n a) (Code.garbled n (a + 8 * 1644)) where
  short x hx := by
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hx
    rw [← getElem!_pos, h.fix g (by simpa using hg)]; exact cut_lt ..
  narrow x hx := by
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hx
    rw [← getElem!_pos, h.garbled g (by simpa using hg)]; exact cut_lt ..
  fix i := funext fun w => by rw [label, h.fix _ i.1.2, bit_cut (wire_lt w)]; rfl
  garbled e m := by rw [h.garbled _ (index_lt e), bit_cut (mask_lt m)]; rfl
theorem Sends.eq {f x y x' y'} (h : Sends f x y) (h' : Sends f x' y') : x = x' ∧ y = y' :=
  ⟨Prod.ext (funext fun i => (h.fix i).trans (h'.fix i).symm) (funext₂ fun _ p => (p.2 trivial).elim),
    funext₂ fun e m => (h.garbled e m).trans (h'.garbled e m).symm⟩
theorem chal_cut (n a : ℕ) : chal (cut n a 128) 0 = chal n a := funext fun p => by
  have : p.1.1.val < 11 := p.1.1.2
  have : p.1.2.val < 11 := p.1.2.2
  rw [chal, chal, bit_cut (by omega)]; congr 1; omega
theorem bv_eq {x : U128} {n a : ℕ} (h : x.val = cut n a 128) : word n a 128 = x.bv := BitVec.eq_of_toNat_eq (word_toNat .. |>.trans h.symm)
theorem digest_eq {x n a} (h : words x.val = cut n a 256) : word n a 256 = digest x :=
  BitVec.eq_of_toNat_eq (by rw [word_toNat, digest_toNat, h])
theorem state_of {x n} (h : words x.val = cut n 0 320) : block n 0 = state x := funext₂ fun i j => by
  have := ZMod.val_lt j
  rw [state, block, block, h, bit_cut (by omega), Nat.zero_add (_ + _)]
theorem rank_lt {l : List ℕ} {p : ℕ} (h : p ∈ l) : l.countP (· < p) < l.length :=
  List.countP_lt_length_iff.2 ⟨p, h, by simp⟩
theorem Lays.decode {b p} (h : Lays (Code.number b) p) (l : b.length = 4428) (c : Allowed (chal p.opening.challenge.val 0))
    (s : p.opening.seeds.val.length = (opened (chal p.opening.challenge.val 0)).length) :
    ∃ v π e, decode b = some (v, π, e) ∧ Shows p v π e := by
  have hc : chal (Code.number b) (8 * 4408) = chal p.opening.challenge.val 0 := by rw [h.last.chal, chal_cut]
  rw [← hc] at c s
  refine ⟨_, _, _, if_pos ⟨l, word_zero.2 h.first.pad.symm, c.1, c.2, fun k h1 h2 => word_zero.2 ?_⟩, state_of h.value, bv_eq h.salt,
    h.first.sends, ⟨hc, c, s, List.map_congr_left fun q hq => bv_eq (h.last.seeds _ ((rank_lt hq).trans_le c.2)),
      fun i => digest_eq (h.last.hidden _ i.2)⟩, ?_, funext fun i => congrArg Faest.GF.mk (bv_eq (h.α _ i.2)),
    funext fun k => congrArg Faest.GF.mk (bv_eq ?_), (word_toNat ..).trans h.ctr.symm⟩
  · rw [word_toNat, h.last.chal, ← cut_cut (l := 128) le_rfl, cut, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (cut_lt ..))
  · have : k.val < 8 := k.2
    rw [show 7 - k.val = (Fin.rev (n := 8) k).val by simp]
    exact h.a _ (Fin.isLt _)
  · rw [← h.last.seeds k h2, getElem!_neg _ _ (by omega), default_val]
theorem Shows.eq {p v π e v' π' e'} (h : Shows p v π e) (h' : Shows p v' π' e') : (v, π, e) = (v', π', e') := by
  obtain ⟨sent, fix, garbled, opening, hidden, m0, α, m1, msgs, a, c, ctr⟩ := π
  obtain ⟨sent', fix', garbled', opening', hidden', m0', α', m1', msgs', a', c', ctr'⟩ := π'
  obtain rfl : v = v' := h.value.trans h'.value.symm
  obtain rfl : e = e' := BitVec.eq_of_toNat_eq (h.spare.trans h'.spare.symm)
  obtain rfl : sent = sent' := h.sent.trans h'.sent.symm
  obtain ⟨rfl, rfl⟩ : fix = fix' ∧ garbled = garbled' := h.first.eq h'.first
  obtain rfl : c = c' := h.opening.chal.trans h'.opening.chal.symm
  obtain rfl : opening = opening' := h.opening.seeds.trans h'.opening.seeds.symm
  obtain rfl : hidden = hidden' := funext fun i => (h.opening.hidden i).trans (h'.opening.hidden i).symm
  obtain rfl : α = α' := h.α.trans h'.α.symm
  obtain rfl : a = a' := h.a.trans h'.a.symm
  obtain rfl : ctr = ctr' := Fin.ext (h.ctr.trans h'.ctr.symm)
  obtain rfl : msgs = msgs' := funext fun _ => rfl
  rfl
end VrfRefine.AsconRing
