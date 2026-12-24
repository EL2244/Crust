import Shared.Complexity.PolyTime.Binary.Digits

/-! Natural numbers in binary: products, binary search, quotients, powers and Euclid's algorithm. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {e : α → Tree} {ι : α → Type} [∀ a, Coded (ι a)] {m n k q : α → ℕ}

@[ptime] theorem BTime.mulNat (hm : BTime e m) (hn : BTime e n) : BTime e fun a => m a * n a := by
  obtain ⟨k, hk, lt⟩ := hm.exists_length₂ hn
  refine (BTime.recurrence (σ := fun a i => m a * (n a % 2 ^ i))
    (fun a i x => if (n a).testBit i = true then x + m a <<< i else x) (fun a i _ => ?_) (hk.addNat hk).pbound
    (fun a i _ => ?_) hk ((BTime.const 0).congr fun _ => by simp [Nat.mod_one]) (by polytime)).congr fun a => by
      rw [Nat.mod_eq_of_lt (lt a).2]
  · rw [Nat.mod_pow_succ, ← Nat.toNat_testBit, Nat.shiftLeft_eq]
    cases (n a).testBit i <;> simp [Nat.mul_add]
  · rw [Nat.pow_add]
    exact Nat.mul_lt_mul'' (lt a).1 ((Nat.mod_le ..).trans_lt (lt a).2)

/-- **Binary search.** A short number is computed if it can be compared with any given number. -/
theorem BTime.of_pdec_le (h : PDec (ext e fun _ => Binary ℕ) fun x => x.2.val ≤ n x.1) (hm : BTime e m)
    (le : ∀ a, n a ≤ m a) : BTime e n := by
  obtain ⟨k, hk, lt⟩ := hm.exists_length
  have test : PDec (ext (ext e fun _ => ℕ) fun _ => Binary ℕ) fun p =>
      (2 * p.2.val + 1) <<< (k p.1.1 - (p.1.2 + 1)) ≤ n p.1.1 :=
    h.substAlong (p := fun a (x : Binary ℕ) => x.val ≤ n a) (fun p : Σ _ : Σ _, ℕ, Binary ℕ => p.1.1) PTree.self.fst.fst
      (i := fun p => ⟨(2 * p.2.val + 1) <<< (k p.1.1 - (p.1.2 + 1))⟩) (by polytime)
  refine (BTime.recurrence (σ := fun a i => n a / 2 ^ (k a - i))
    (fun a i x => if (2 * x + 1) <<< (k a - (i + 1)) ≤ n a then 2 * x + 1 else 2 * x) (fun a i hi => ?_) hk.pbound
    (fun a i _ => ((Nat.div_le_self ..).trans (le a)).trans_lt (lt a)) hk
    ((BTime.const 0).congr fun a => Nat.div_eq_of_lt ((le a).trans_lt (lt a)))
    (.ite test (by polytime) (by polytime))).congr fun a => by simp
  simp only [Nat.shiftLeft_eq, ← Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
  rw [show k a - i = k a - (i + 1) + 1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  split_ifs <;> omega

@[ptime] theorem BTime.divNat (hm : BTime e m) (hn : BTime e n) : BTime e fun a => m a / n a := by
  refine .of_pdec_le (PDec.congr (p := fun x => if n x.1 = 0 then x.2.val = 0 else x.2.val * n x.1 ≤ m x.1) (by polytime)
    fun x => ?_) hm fun _ => Nat.div_le_self ..
  split_ifs with h
  · simp [h]
  · exact Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)
@[ptime] theorem BTime.modNat (hm : BTime e m) (hn : BTime e n) : BTime e fun a => m a % n a :=
  (hm.subNat (hn.mulNat (hm.divNat hn))).congr fun _ => Nat.mod_def ..
@[polytime] theorem PDec.dvdBinary (hm : BTime e m) (hn : BTime e n) : PDec e fun a => m a ∣ n a :=
  (PDec.eqBinary (hn.modNat hm) (.const 0)).congr fun _ => Nat.dvd_iff_mod_eq_zero
/-- The remainder modulo a small number, in unary. -/
theorem PTime.modBinary (hm : BTime e m) (hn : PTime e n) (pos : ∀ a, 0 < n a) : PTime e fun a => m a % n a :=
  (hm.modNat hn.btime).ptime (hn.pbound.of_le fun a => (Nat.mod_lt _ (pos a)).le)
@[ptime] protected theorem BTime.sqrt (hn : BTime e n) : BTime e fun a => (n a).sqrt :=
  .of_pdec_le (PDec.congr (p := fun x => x.2.val * x.2.val ≤ n x.1) (by polytime) fun _ => Nat.le_sqrt) hn
    fun _ => Nat.sqrt_le_self _

/-! ## Sums and products of many numbers -/
section Lists
variable {l : ∀ a, List (ι a)} {s : ∀ a, Finset (ι a)} {f : ∀ a, ι a → ℕ}

/-- One length serves for the values on all members of a list. -/
theorem BTime.exists_length_of_mem (hl : PTime e l) (hf : BTime (ext e ι) fun p => f p.1 p.2) :
    ∃ k, PBound e k ∧ ∀ a, ∀ i ∈ l a, f a i < 2 ^ k a :=
  let ⟨k, hk, lt⟩ := hf.exists_length
  let ⟨b, hb, le⟩ := PBound.uniform (m := fun a i => k ⟨a, i⟩) hk.pbound hl.size
  ⟨b, hb, fun a i hi => (lt ⟨a, i⟩).trans_le (Nat.pow_le_pow_right Nat.two_pos (le a i (size_enc_le_of_mem hi)))⟩

/-- A fold by an operation that at most adds the lengths of its arguments. -/
private theorem BTime.fold (op : ℕ → ℕ → ℕ) (z : ℕ) (hz : z < 2) (short : ∀ x y X Y, x < X → y < Y → op x y < X * Y)
    (hop : BTime (ext e fun _ => Binary ℕ × Binary ℕ) fun p => op p.2.1.val p.2.2.val) (hl : PTime e l)
    (hf : BTime (ext e ι) fun p => f p.1 p.2) : BTime e fun a => ((l a).map (f a)).foldr op z := by
  obtain ⟨k, hk, lt⟩ := hf.exists_length_of_mem hl
  refine PTime.listRecursion (σ := fun a s => Binary.mk ((s.map (f a)).foldr op z)) (fun a i _ y => ⟨op (f a i) y.val⟩)
    (fun _ _ _ => rfl) (.lt_two_pow ((hl.length.pbound.mul hk).add (.const 1))) (fun a s hs => ?_) hl
    (PTime.const (Binary.mk z))
    (hop.pull (fun p : Σ a, ι a × List (ι a) × Binary ℕ => ⟨p.1, ⟨f p.1 p.2.1⟩, p.2.2.2⟩)
      (ptree_ext.node (PTime.pair (by polytime) (by polytime))))
  refine lt_of_lt_of_le (b := 2 ^ (s.length * k a + 1)) ?_
    (Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ (Nat.mul_le_mul_right _ hs.length_le)))
  have sub := hs.subset
  clear hs
  induction s with
  | nil => simpa using hz
  | cons i s ih =>
    refine (short _ _ _ _ (lt a i (sub List.mem_cons_self)) (ih fun _ h => sub (List.mem_cons_of_mem _ h))).trans_eq ?_
    rw [← Nat.pow_add, List.length_cons]
    exact congrArg _ (by ring)

@[ptime] theorem BTime.listSumNat (hl : PTime e l) (hf : BTime (ext e ι) fun p => f p.1 p.2) :
    BTime e fun a => ((l a).map (f a)).sum :=
  .fold (· + ·) 0 (by decide) (fun x y X Y _ _ => by nlinarith) (by polytime) hl hf
@[ptime] theorem BTime.listProdNat (hl : PTime e l) (hf : BTime (ext e ι) fun p => f p.1 p.2) :
    BTime e fun a => ((l a).map (f a)).prod :=
  .fold (· * ·) 1 (by decide) (fun _ _ _ _ => Nat.mul_lt_mul'') (by polytime) hl hf
@[ptime] theorem BTime.sumNat (hs : PTime e s) (hf : BTime (ext e ι) fun p => f p.1 p.2) :
    BTime e fun a => ∑ i ∈ s a, f a i := (BTime.listSumNat hs.sorted hf).congr fun _ => (sum_map_sorted ..).symm
@[ptime] theorem BTime.prodNat (hs : PTime e s) (hf : BTime (ext e ι) fun p => f p.1 p.2) :
    BTime e fun a => ∏ i ∈ s a, f a i := (BTime.listProdNat hs.sorted hf).congr fun _ => (prod_map_sorted ..).symm
end Lists

/-! ## Powers -/

/-- A power with an exponent in unary. -/
@[ptime] theorem BTime.powNat (hm : BTime e m) (hk : PTime e k) : BTime e fun a => m a ^ k a :=
  (BTime.prodNat (f := fun a _ => m a) hk.finsetRange hm.weaken).congr fun _ => by simp
@[ptime] protected theorem BTime.factorial (hk : PTime e k) : BTime e fun a => (k a).factorial :=
  (BTime.prodNat (f := fun _ i => i + 1) hk.finsetRange (by polytime)).congr fun _ =>
    (Finset.prod_range_add_one_eq_factorial _).symm
@[ptime] protected theorem BTime.choose (hn : PTime e n) (hk : PTime e k) : BTime e fun a => (n a).choose (k a) := by
  refine BTime.congr (f := fun a => if k a ≤ n a then (n a).factorial / ((k a).factorial * (n a - k a).factorial) else 0)
    (by polytime) fun a => ?_
  split_ifs with h
  exacts [Nat.choose_eq_factorial_div_factorial h, Nat.choose_eq_zero_of_lt (not_le.1 h)]
@[ptime] protected theorem BTime.nthRoot (hk : PTime e k) (hn : BTime e n) : BTime e fun a => Nat.nthRoot (k a) (n a) := by
  refine .of_pdec_le (PDec.congr (p := fun x => if k x.1 = 0 then x.2.val ≤ 1 else x.2.val ^ k x.1 ≤ n x.1) (by polytime)
    fun x => ?_) (hn.addNat (.const 1)) fun a => ?_
  · split_ifs with h
    exacts [by rw [h]; rfl, Nat.le_nthRoot_iff h]
  · obtain h | h := eq_or_ne (k a) 0
    exacts [by rw [h]; exact Nat.le_add_left 1 _,
      Nat.le_succ_of_le ((Nat.le_self_pow h _).trans (Nat.pow_nthRoot_le (.inl h)))]
@[polytime] protected theorem BTime.log (hm : BTime e m) (hn : BTime e n) : PTime e fun a => Nat.log (m a) (n a) := by
  obtain ⟨k, hk, lt⟩ := hn.exists_length
  have iff (a i) : Nat.log (m a) (n a) ≤ i ↔ m a ≤ 1 ∨ n a = 0 ∨ n a < m a ^ (i + 1) := by
    by_cases one : m a ≤ 1
    · simp [one, Nat.log_of_left_le_one one]
    by_cases zero : n a = 0
    · simp [zero]
    simp only [one, zero, false_or, ← Nat.log_lt_iff_lt_pow (not_le.1 one) zero, Nat.lt_succ_iff]
  exact .of_pdec_le (by simp only [iff]; polytime) (hk.pbound.of_le fun a => (iff ..).2 <| (le_or_gt ..).imp_right fun one =>
    .inr ((lt a).trans_le ((Nat.pow_le_pow_left one _).trans (Nat.pow_le_pow_right (Nat.le_of_lt one) (Nat.le_succ _)))))
@[polytime] protected theorem BTime.clog (hm : BTime e m) (hn : BTime e n) : PTime e fun a => Nat.clog (m a) (n a) := by
  obtain ⟨k, hk, lt⟩ := hn.exists_length
  have iff (a i) : Nat.clog (m a) (n a) ≤ i ↔ m a ≤ 1 ∨ n a ≤ m a ^ i := by
    by_cases one : m a ≤ 1
    · simp [one, Nat.clog_of_left_le_one one]
    · simp only [one, false_or, Nat.clog_le_iff_le_pow (not_le.1 one)]
  exact .of_pdec_le (by simp only [iff]; polytime) (hk.pbound.of_le fun a => (iff ..).2 <| (le_or_gt ..).imp_right fun one =>
    (lt a).le.trans (Nat.pow_le_pow_left one _))

/-- **Repeated squaring.** A power with an exponent in binary, modulo a positive number. -/
theorem BTime.powMod (hm : BTime e m) (hn : BTime e n) (hq : BTime e q) (pos : ∀ a, 0 < q a) :
    BTime e fun a => m a ^ n a % q a := by
  obtain ⟨k, hk, lt⟩ := hn.exists_length₂ hq
  refine (BTime.recurrence (σ := fun a i => m a ^ (n a / 2 ^ (k a - i)) % q a)
    (fun a i x => x ^ 2 * m a ^ ((n a).testBit (k a - (i + 1))).toNat % q a) (fun a i hi => ?_) hk.pbound
    (fun a i _ => (Nat.mod_lt _ (pos a)).trans (lt a).2) hk
    (((BTime.const 1).modNat hq).congr fun a => by simp [Nat.div_eq_of_lt (lt a).1]) (by polytime)).congr fun a => by simp
  rw [show k a - i = k a - (i + 1) + 1 by omega, Nat.pow_succ (n := 2), ← Nat.div_div_eq_div_mul, Nat.toNat_testBit,
    Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod']

/-! ## Euclid's algorithm -/

/-- A step of Euclid's algorithm on two remainders, together with their coefficients modulo `q`. -/
private def euclidStep (q : ℕ) (t : (Binary ℕ × Binary ℕ) × Binary ℕ × Binary ℕ) :
    (Binary ℕ × Binary ℕ) × Binary ℕ × Binary ℕ :=
  if t.1.2.val = 0 then t else
    ((t.1.2, ⟨t.1.1.val % t.1.2.val⟩), t.2.2, ⟨(t.2.1.val + (q - 1) * (t.1.1.val / t.1.2.val) * t.2.2.val) % q⟩)

/-- What holds after `i` steps. The product of the remainders is halved in each step. -/
private structure EuclidInv (x q i r r' s s' : ℕ) : Prop where
  le : r' ≤ r ∧ r ≤ q ∧ s ≤ q ∧ s' ≤ q
  small : 2 ^ i * (r * r') ≤ q * q
  gcd : Nat.gcd r' r = Nat.gcd x q
  left : (s * x : ZMod q) = r
  right : (s' * x : ZMod q) = r'

private theorem euclid_spec (x : ℕ) {q : ℕ} (pos : 0 < q) (i : ℕ) {t}
    (ht : (euclidStep q)^[i] ((⟨q⟩, ⟨x % q⟩), ⟨0⟩, ⟨1⟩) = t) : EuclidInv x q i t.1.1.val t.1.2.val t.2.1.val t.2.2.val := by
  induction i generalizing t with
  | zero =>
    subst ht
    have le := (Nat.mod_lt x pos).le
    exact ⟨⟨le, le_rfl, q.zero_le, pos⟩, by simpa using Nat.mul_le_mul_left q le,
      (Nat.gcd_rec q x).symm.trans (Nat.gcd_comm ..), by simp, by simp⟩
  | succ i ih =>
    have h := ih rfl
    rw [Function.iterate_succ_apply'] at ht
    generalize (euclidStep q)^[i] _ = t₀ at h ht
    obtain ⟨⟨⟨r⟩, ⟨r'⟩⟩, ⟨s⟩, ⟨s'⟩⟩ := t₀
    subst ht
    dsimp only at h
    unfold euclidStep
    split_ifs with zero
    · obtain rfl : r' = 0 := zero
      exact ⟨h.le, by simp, h.gcd, h.left, h.right⟩
    · have lt : r % r' < r' := Nat.mod_lt _ (Nat.pos_of_ne_zero zero)
      have le := h.le
      have half : 2 * (r % r') ≤ r := by
        have := Nat.mod_le (r - r') r'
        rw [← Nat.mod_eq_sub_mod le.1] at this
        omega
      refine ⟨⟨lt.le, le.1.trans le.2.1, le.2.2.2, (Nat.mod_lt _ pos).le⟩, le_trans ?_ h.small,
        (Nat.gcd_rec r' r).symm.trans h.gcd, h.right, ?_⟩
      · calc 2 ^ (i + 1) * (r' * (r % r')) = 2 ^ i * (2 * (r % r') * r') := by ring
          _ ≤ 2 ^ i * (r * r') := by gcongr
      · have split : ((r % r' : ℕ) : ZMod q) + r' * (r / r' : ℕ) = r := by
          rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
        simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_pred pos, ZMod.natCast_self]
        linear_combination h.left - ((r / r' : ℕ) : ZMod q) * h.right - split

/-- **Euclid's algorithm** finds the greatest common divisor of `m` and `q`, and writes it as a multiple of `m`
modulo `q`. -/
theorem BTime.euclid (hm : BTime e m) (hq : BTime e q) (pos : ∀ a, 0 < q a) : (BTime e fun a => Nat.gcd (m a) (q a)) ∧
    ∃ s : α → ℕ, BTime e s ∧ ∀ a, (s a * m a : ZMod (q a)) = Nat.gcd (m a) (q a) := by
  obtain ⟨k, hk, lt⟩ := (hq.mulNat hq).exists_length
  have one := SmallIf.le_binary hq
  have run : PTime e fun a => (euclidStep (q a))^[k a] ((⟨q a⟩, ⟨m a % q a⟩), ⟨0⟩, ⟨1⟩) :=
    .iterate_of_invariant ((one.prod one).prod (one.prod one))
      (fun a i _ => have le := (euclid_spec (m a) (pos a) i rfl).le; ⟨⟨le.2.1, le.1.trans le.2.1⟩, le.2.2⟩)
      (by polytime) hk (by polytime)
  have spec (a) {t} (ht : (euclidStep (q a))^[k a] ((⟨q a⟩, ⟨m a % q a⟩), ⟨0⟩, ⟨1⟩) = t) :
      Nat.gcd (m a) (q a) = t.1.1.val := by
    have h := euclid_spec (m a) (pos a) (k a) ht
    have zero : t.1.2.val = 0 := by
      by_contra ne
      have := Nat.le_mul_of_pos_right (2 ^ k a) (Nat.mul_pos ((Nat.pos_of_ne_zero ne).trans_le h.le.1) (Nat.pos_of_ne_zero ne))
      exact absurd (this.trans h.small) (not_le.2 (lt a))
    rw [← h.gcd, zero, Nat.gcd_zero_left]
  exact ⟨(BTime.val run.fst.fst).congr fun a => spec a rfl, _, .val run.snd.fst, fun a => by
    rw [spec a rfl]
    exact (euclid_spec (m a) (pos a) (k a) rfl).left⟩

@[ptime] theorem BTime.gcdNat (hm : BTime e m) (hn : BTime e n) : BTime e fun a => Nat.gcd (m a) (n a) := by
  refine (BTime.ite (.eqBinary hn (.const 0)) hm (hm.euclid (hn.maxNat (.const 1)) fun _ => by omega).1).congr fun a => ?_
  split_ifs with h
  · rw [h, Nat.gcd_zero_right]
  · rw [max_eq_left (by omega)]
@[ptime] theorem BTime.lcmNat (hm : BTime e m) (hn : BTime e n) : BTime e fun a => Nat.lcm (m a) (n a) :=
  (hm.mulNat hn).divNat (hm.gcdNat hn)

end Complexity
