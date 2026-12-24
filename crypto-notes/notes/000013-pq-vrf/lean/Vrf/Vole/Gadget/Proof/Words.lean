import Vrf.Vole.Gadget.Proof.Check
/-! # Lists that pass the check hold the tables -/
namespace Vrf.Vole.Crt
open Polynomial Vrf.Math Faest Finset

theorem land_one (a t : ℕ) : a >>> t &&& 1 = (a.testBit t).toNat := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]
theorem rem_eq {m : ℕ} (h : m ≠ 0) {k a : ℕ} (l : a < 2 ^ (m.log2 + k)) : rem m m.log2 k a = pmod a m := by
  induction k generalizing a with
  | zero => exact (pmod_of_lt h l).symm
  | succ k ih =>
    have lo := Nat.log2_self_le h
    have hi := @Nat.lt_log2_self m
    change rem m m.log2 k (a ^^^ (m * (a >>> (m.log2 + k) &&& 1)) <<< k) = _
    rw [land_one]
    cases c : a.testBit (m.log2 + k)
    · rw [Bool.toNat_false, mul_zero, Nat.zero_shiftLeft, Nat.xor_zero]
      exact ih (Nat.lt_pow_two_of_testBit _ fun i hi => by
        rcases hi.eq_or_lt with rfl | hi
        · exact c
        · exact Nat.testBit_lt_two_pow (l.trans_le (Nat.pow_le_pow_right two_pos hi)))
    · rw [Bool.toNat_true, mul_one, ih (xor_lt_of_same_log (Nat.ge_two_pow_of_testBit c) l
        (by rw [Nat.shiftLeft_eq, pow_add]; exact Nat.mul_le_mul_right _ lo)
        (by rw [Nat.shiftLeft_eq, Nat.add_right_comm, pow_add]; exact Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos k)))]
      exact (pmod_eq_iff_cong h).2 ⟨2 ^ k, by rw [Nat.xor_comm a, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, two_pow_clmul]⟩
theorem bit_rem {m : ℕ} (h : m ≠ 0) {k a n : ℕ} (l : a < 2 ^ k) (t : Fin n) :
    bit (rem m m.log2 k a) t = residue (poly m) n (poly a) t := by
  rw [rem_eq h (l.trans_le (Nat.pow_le_pow_right two_pos (by omega))), residue_apply, ← poly_pmod h, coeff_poly]
theorem bit_xorSum {n : ℕ} (f : Fin n → ℕ) (j : ℕ) : bit (xorSum f) j = ∑ i, bit (f i) j := by
  induction n with
  | zero => simp [xorSum, bit]
  | succ n ih => rw [xorSum, Fin.foldl_succ_last, bit_xor, Fin.sum_univ_castSucc, ← ih]; rfl
theorem bit_slice (l : List ℕ) (t i : ℕ) : bit (slice l t) i = bit (l.getD i 0) t := by
  induction l generalizing i with
  | nil => simp [slice, bit]
  | cons a l ih =>
    change bit (2 * slice l t + (a >>> t &&& 1)) i = _
    rw [land_one, ← Nat.bit_val]
    cases i with
    | zero => simp [bit]
    | succ i => rw [bit, Nat.testBit_bit_succ]; exact ih i
theorem bit_pull (n form : ℕ) (l : List ℕ) (i : ℕ) : bit (pull n form l) i = ∑ t : Fin n, bit (l.getD i 0) t * bit form t := by
  refine (bit_xorSum _ i).trans (sum_congr rfl fun t _ => ?_)
  rw [← bit_slice, bit.eq_1 form]; split <;> simp [bit]
theorem Place.bit_word {P : Place} (h : P.Good) {len w : ℕ} (l : w < 2 ^ len) (t : Fin P.deg) :
    bit (P.word len w) t = P.residue len (poly w) t := by
  unfold Place.word Place.residue; split
  · rw [bit_ofBits]; exact (coeff_poly w _).symm
  · exact bit_rem h.monic l t
theorem Place.dot_word {P : Place} (h : P.Good) {len w : ℕ} (l : w < 2 ^ len) (e : P.Form) :
    ∑ t : Fin P.deg, bit (P.word len w) t * bit P.forms[e] t = P.form e (P.residue len (poly w)) := by
  simp only [form_apply, bit_word h l]
theorem uses_spec : ∀ k, ∀ t : Fin (places k).deg,
    (xorSum fun e => if ((places k).uses t).testBit e.val then (places k).square e else 0) = (places k).goal t := by
  decide +kernel
theorem bit_givesWord (k) (e : (places k).Form) (t) : bit ((places k).givesWord e) t.val = (places k).gives e t := by
  have : (places k).squares (fun e => bit ((places k).uses t) e) = (places k).target t := funext fun x => by
    have := congrArg (bit · (finProdFinEquiv x)) (uses_spec k t)
    simp only [bit_xorSum, Place.goal, Place.bit_pack] at this
    rw [Place.target, residue_apply, ← poly_two_pow, ← poly_pmod (places_good k).monic, coeff_poly, bit, ← this, Place.squares,
      Fintype.linearCombination_apply, Finset.sum_apply]
    refine sum_congr rfl fun e _ => ?_
    rw [Pi.smul_apply, bit, bit_mul, ← Place.bit_pack (f := fun i j => (places k).forms[e].testBit i && (places k).forms[e].testBit j)]
    split <;> simp [Place.square, bit]
  rw [Place.gives, ← this, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 (places_good k).once), Place.givesWord,
    bit_ofBits, bit]
theorem poly_foldr (l : List ℕ) : poly (l.foldr (fun m a => clmul a m) 1) = (l.map poly).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [poly_clmul, ih, mul_comm]
theorem dvd_others {w : List ℕ} {u m : ℕ} (h : m ∈ w ∨ ∃ k, ¬ (places k).inf ∧ (places k).modulus = m) (d : m ≠ u) :
    poly m ∣ poly (others w u) := by
  rw [others, poly_foldr]
  refine List.dvd_prod (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_append.2 (h.imp id fun ⟨k, i, e⟩ => ?_), by simpa⟩))
  exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨List.mem_ofFn.2 ⟨k, rfl⟩, by simpa using i⟩, e⟩
theorem ne_of_coprime {a c : ℕ} (h : IsCoprime (poly a) (poly c)) (z : a ≠ 0) (l : 0 < a.log2) : a ≠ c := by
  rintro rfl
  have := natDegree_eq_zero_of_isUnit (isCoprime_self.1 h)
  rw [(poly_isMonicOfDegree z).natDegree_eq] at this; omega
theorem inf_iff : ∀ k, (places k).inf ↔ k = 2 := by decide +kernel
theorem pos_eq {τ : ℕ} {n : Fin τ → ℕ} (x : Σ i, Fin (n i + 1)) : pos x = finSigmaFinEquiv x := (finSigmaFinEquiv_apply x).symm
theorem index_eq (e) : index e = finSigmaFinEquiv e := (finSigmaFinEquiv_apply e).symm

variable {τ : ℕ} {d w : Fin τ → ℕ} (h : fits d w)
include h
/-- A multiple of all moduli but u has its residues at u and at infinity alone. -/
theorem recombine_good {u a r top v : ℕ} (g : good (127 + ∑ i, d i) u (clmul (others (List.ofFn w) u) a) r top v) (y) (z)
    (hy : ∀ x, y x = if w x.1 = u then bit r x.2 else 0)
    (hz : ∀ k t, z k t = if k = 2 then bit top t.val else if (places k).modulus = u then bit r t.val else 0) :
    recombine (∑ i, d i) (fun i => d i - 1) (fun i => poly (w i)) places (y, z) = Gf.ofWord v := by
  obtain ⟨l, g1, g2, g3⟩ := g
  have F := fit_of_fits h
  have dv : ∀ m, poly m ∣ poly (others (List.ofFn w) u) → poly m ∣ poly (clmul (others (List.ofFn w) u) a) :=
    fun m e => by rw [poly_clmul]; exact e.mul_right _
  generalize clmul _ a = q at *
  have e : (Gf.ofWord v : Gf 128) = Gf.ev (poly q) := by
    have := rem_eq (modulus_ne_zero 128) (k := 127 + ∑ i, d i) (l.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    rw [log2_modulus, g3] at this
    rw [Gf.ev_poly, this]; exact Gf.word_injective (by rw [← Gf.word_ofWord, Gf.ofWord_word])
  rw [e, ← F.recombine_apply (degree_poly_lt l)]
  congr 2
  · funext x; rw [hy, atTrees_apply]; split
    · next c => subst c; rw [← g1 (h.1 _).1, bit_rem (h.1 _).1 l]
    · next c => rw [(residue_eq_zero (F.monic _)).2 (dv _ (dvd_others (.inl (List.mem_ofFn.2 ⟨_, rfl⟩)) c))]; rfl
  · funext k t; rw [hz]; change _ = (places k).residue _ _ t
    split
    · next c => subst c; rw [← g2, Place.bit_word (places_good 2) l]
    next c =>
    rw [Place.residue, if_neg (mt (inf_iff k).1 c)]; split
    · next c => subst c; rw [← g1 (places_good k).monic, bit_rem (places_good k).monic l]
    · next c' => rw [(residue_eq_zero (places_good k).isMonic).2 (dv _ (dvd_others (.inr ⟨k, mt (inf_iff k).1 c, rfl⟩) c'))]; rfl
theorem Words.hold_of_check {W : Words} (c : W.check d w) : W.Hold d w := by
  obtain ⟨⟨c0, c2, c1⟩, c3, c4, c5, c6⟩ := c
  have F := fit_of_fits h
  have pw : ∀ i, 0 < (w i).log2 := fun i => (h.1 i).2.1 ▸ (h.1 i).2.2
  have δ : ∀ x, delta (∑ i, d i) (fun i => d i - 1) (fun _ => True) (fun i => poly (w i)) (Pi.single x 1) =
      poly (W.lift.getD (pos x.1) 0) := fun ⟨⟨i, t⟩, _⟩ => by
    obtain ⟨l, e⟩ := c1 i t
    rw [← solve_apply F.inj_lead (degree_poly_lt l), delta]
    congr 1; funext ⟨⟨j, s⟩, _⟩
    change _ = residue (poly (w j)) _ _ s
    rw [← bit_rem (h.1 j).1 l, e j]
    by_cases k : j = i
    · subst k; simp [Pi.single_apply, bit, Nat.testBit_two_pow, Fin.val_inj, eq_comm]
    · simp [bit, k]
  refine ⟨fun c => ?_, fun y => ?_, fun i j l => ?_, fun i => (c3 i).1, fun _ _ => Fintype.linearCombination_apply .., fun e u => ?_, fun e x => ?_, fun e => ?_⟩
  · conv_lhs => rw [← univ_sum_single c, map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_one (c x), ← smul_eq_mul (c x), Pi.single_smul, map_smul, smul_eq_mul, mul_one, ← Gf.ev_poly, ← δ]; rfl
  · change Gf.ev (_ * ofBits _ y) = _
    simp only [map_mul, ofBits_apply, map_sum, map_smul, ← Gf.ev_poly, poly_two_pow, c2, poly_foldr, List.map_ofFn,
      List.prod_ofFn, filter_true, Function.comp_apply]
    rfl
  · refine recombine_good h ((c3 i).2 j l) _ _ (fun x => ?_) fun k t => ?_
    · by_cases k : x.1 = i
      · subst k; rw [if_pos rfl, if_pos rfl, atTrees_apply, residue_apply, ← poly_two_pow, ← poly_pmod (h.1 _).1, coeff_poly]
      · rw [if_neg k, if_neg (ne_of_coprime (F.trees k) (h.1 _).1 (pw _))]
    · rw [if_neg (ne_of_coprime (isCoprime_of_coprime (h.2.2.1 i k)) (h.1 _).1 (pw _)).symm]; simp [bit]
  · change (places e.1).form e.2 ((places e.1).residue 128 (Gf.rep u)) = _
    have : Gf.rep u = ofBits 128 fun j => bit u.word j :=
      eq_of_coeff (Gf.degree_rep u) (degree_ofBits _) fun t => by rw [coeff_ofBits, Gf.rep_apply, coeff_poly]
    rw [this, ofBits_apply, map_sum, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [c4 e.1 e.2, bit_pull, map_smul, map_smul, smul_eq_mul, mul_comm, ← poly_two_pow,
      ← Place.dot_word (places_good _) (Nat.pow_lt_pow_right one_lt_two j.2)]
    simp
  · have l : pos x.1 < W.lift.length := by
      rw [pos_eq, c0]; exact (finSigmaFinEquiv x.1).2.trans_eq (sum_congr rfl fun i _ => Nat.sub_add_cancel (h.1 i).2.2)
    change (places e.1).form e.2 ((places e.1).residue _ (delta _ _ _ _ (Pi.single x 1))) = _
    rw [δ, c5 e.1 e.2, bit_pull, ← Place.dot_word (places_good _) (c1 x.1.1 x.1.2).1]
    simp [l]
  · obtain ⟨k, e⟩ := e
    have := c6 k e
    have pk : ∀ k, (places k).modulus ≠ 0 ∧ 0 < (places k).modulus.log2 := by decide +kernel
    by_cases c : k = 2
    · simp only [if_pos c] at this
      refine recombine_good h this _ _ (fun x => by rw [if_neg (h.1 _).1]; rfl) fun l t => ?_
      rw [if_neg (pk l).1]; subst c; split
      · next c => subst c; rw [Pi.single_eq_same, bit_givesWord]
      · next c => rw [Pi.single_eq_of_ne c]; rfl
    · simp only [if_neg c] at this
      refine recombine_good h this _ _ (fun x => ?_) fun l t => ?_
      · rw [if_neg (ne_of_coprime (isCoprime_of_coprime (h.2.2.1 _ k)) (h.1 _).1 (pw _))]; rfl
      by_cases c' : l = k
      · subst c'; rw [if_neg c, if_pos rfl, Pi.single_eq_same, bit_givesWord]
      rw [Pi.single_eq_of_ne c']; split
      · simp [bit]
      · next c'' => rw [if_neg (ne_of_coprime (F.places c' (mt (inf_iff l).1 c'') (mt (inf_iff k).1 c)) (pk l).1 (pk l).2)]; rfl
/-- The weight of X^j follows from the weights of the residue's bits. -/
theorem unit_eq (i : Fin τ) (j : ℕ) : unit d w i j = ∑ t : Fin (d i - 1 + 1), bit (pmod (2 ^ j) (w i)) t • unit d w i t := by
  have F := fit_of_fits h
  simp only [unit, ← map_smul, ← map_sum]
  congr 1
  refine Prod.ext (funext fun y => ?_) (by simp [Prod.snd_sum])
  simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply]
  split
  · next c =>
    subst c
    have : ∀ t : Fin (d y.1 - 1 + 1), residue (poly (w y.1)) _ (X ^ t.val) y.2 = if y.2 = t then 1 else 0 := fun t => by
      rw [residue_of_lt (F.monic _) (by rw [degree_X_pow]; exact_mod_cast t.2), coeff_X_pow]; simp [Fin.val_inj]
    simp only [atTrees_apply, this, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    rw [residue_apply, ← poly_two_pow, ← poly_pmod (h.1 _).1, coeff_poly]
  · simp
omit h in
theorem treeWeight_eq (x) (ρ) : (ofWords d w).treeWeight x ρ = ∑ s, ρ s • unit d w x.1 (s.val + x.2.val) :=
  Fintype.linearCombination_apply ..
end Vrf.Vole.Crt
