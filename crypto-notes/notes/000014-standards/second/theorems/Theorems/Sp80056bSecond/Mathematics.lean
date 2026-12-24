import Theorems.Sp80056bSecond.Numbers
import Theorems.Sp80056bSecond.Strength

/-! What the methods of the second text compute, as relations. -/
namespace Standards.Sp80056bSecond.Mathematics

/-! ## Repetition -/

/-- The result is that of the first attempt that is not discarded. -/
theorem firstKept_iff {α : Type} (attempt : ℕ → Outcome (Option α)) (i : ℕ) (r : Except Indication α) :
    firstKept attempt i = some r ↔
      ∃ j ≥ i, (attempt j).run = some (r.map some) ∧ ∀ k ≥ i, k < j → (attempt k).run = some (.ok none) := by
  constructor
  · refine firstKept.partial_correctness attempt (motive := fun i r => ∃ j ≥ i, (attempt j).run = some (r.map some) ∧
      ∀ k ≥ i, k < j → (attempt k).run = some (.ok none)) (fun f ih i r h => ?_) i r
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    rcases x with e | _ | a
    · cases h; exact ⟨i, le_rfl, hx, by omega⟩
    · obtain ⟨j, hj, a, b⟩ := ih _ _ h
      exact ⟨j, by omega, a, fun k hk lt => if e : k = i then e ▸ hx else b k (by omega) lt⟩
    · cases h; exact ⟨i, le_rfl, hx, by omega⟩
  · rintro ⟨j, hj, a, b⟩
    induction hj using Nat.decreasingInduction with
    | self => rw [firstKept, a]; cases r <;> rfl
    | of_succ k lt ih => rw [firstKept, b k le_rfl lt]; exact ih fun m hm => b m (by omega)

/-! ## Appendix C -/

theorem gcd_two_pow {t r : ℕ} (h : Odd r) : (2 ^ t * r).gcd (2 ^ len (2 ^ t * r)) = 2 ^ t := by
  have : t ≤ len (2 ^ t * r) := Nat.le_succ_of_le ((Nat.le_log2 (by have := h.pos; positivity)).2
    (Nat.le_mul_of_pos_right _ h.pos))
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le this
  rw [e, pow_add, Nat.gcd_mul_left, (Nat.Coprime.pow_right _ h.coprime_two_right : r.gcd _ = 1), mul_one]

/-- `y` is a square root of 1 modulo `n` other than `±1`. -/
def Splits (n y : ℕ) : Prop := y ≠ 1 ∧ y + 1 ≠ n ∧ y * y % n = 1

theorem root_iff {n t r g y : ℕ} (h : Odd r) :
    root n (2 ^ t * r) g = some y ↔ Splits n y ∧ ∃ j < t, y = g ^ (2 ^ j * r) % n := by
  have later {i j : ℕ} (lt : i < j) (s : Splits n (g ^ (2 ^ i * r) % n)) : g ^ (2 ^ j * r) % n = 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt lt
    have one : 1 % n = 1 := by rw [← s.2.2, Nat.mod_mod]
    rw [show 2 ^ (i + k + 1) * r = (2 ^ i * r + 2 ^ i * r) * 2 ^ k by ring, pow_mul, Nat.pow_mod, pow_add, Nat.mul_mod,
      s.2.2, one_pow, one]
  simp only [root, gcd_two_pow h, Nat.log2_two_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos t), power_eq,
    List.find?_map, Option.map_eq_some_iff, List.find?_range_eq_some, Function.comp, decide_eq_true_eq,
    List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  exact ⟨fun ⟨j, ⟨s, lt, _⟩, e⟩ => ⟨e ▸ s, j, lt, e.symm⟩,
    fun ⟨s, j, lt, e⟩ => ⟨j, ⟨e ▸ s, lt, fun i hi si => s.1 (e ▸ later hi si)⟩, e.symm⟩⟩

theorem root_zero (n g : ℕ) : root n 0 g = none := by
  rcases n with _ | _ | n <;> simp [root, len, power_eq, Nat.log2_zero, show Nat.log2 2 = 1 from rfl]

theorem Splits.gcd_eq {p q y : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : y < p * q) (s : Splits (p * q) y) :
    (y - 1).gcd (p * q) = p ∨ (y - 1).gcd (p * q) = q := by
  obtain ⟨one, last, sq⟩ := s
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at sq)
  have dvd : p * q ∣ z * (z + 2) := ⟨(z + 1) * (z + 1) / (p * q), by
    have := Nat.div_add_mod ((z + 1) * (z + 1)) (p * q); rw [sq] at this; nlinarith⟩
  obtain ⟨a, b, ha, hb, e⟩ := Nat.dvd_mul.1 (Nat.gcd_dvd_right z (p * q))
  rw [Nat.add_sub_cancel]
  rcases (Nat.dvd_prime hp).1 ha with rfl | rfl <;> rcases (Nat.dvd_prime hq).1 hb with rfl | rfl
  · have := Nat.le_of_dvd (by omega) (Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm e.symm) dvd); omega
  · exact .inr (by omega)
  · exact .inl (by omega)
  · have := Nat.le_of_dvd (by omega) (show a * b ∣ z from e.dvd.trans (Nat.gcd_dvd_left ..)); omega

theorem probabilistic_factors {p q e d : ℕ} (hp : p.Prime) (hq : q.Prime) {g} {x : ℕ × ℕ}
    (h : probabilistic (p * q) e d g = some x) : x = (p, q) ∨ x = (q, p) := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some hy
  have m0 : d * e - 1 ≠ 0 := fun z => by simp [z, root_zero] at hi
  obtain ⟨t, r, odd, e⟩ := Nat.exists_eq_two_pow_mul_odd m0
  obtain ⟨s, j, -, e⟩ := (root_iff odd).1 (e ▸ hi)
  rcases s.gcd_eq hp hq (e ▸ Nat.mod_lt _ (mul_pos hp.pos hq.pos)) with e | e <;> simp [e, hp.ne_zero, hq.ne_zero]

/-- C.2 gives two numbers with the product `n` whose `(p - 1) (q - 1)` is `a / (m + 1)`. -/
theorem deterministic_iff {n e d p q : ℕ} (hn : 0 < n) (hd : 0 < d * e) :
    deterministic n e d = some (p, q) ↔ q < p ∧ n = p * q ∧
      let a : ℤ := (d * e - 1) * Int.gcd (n - 1) (d * e - 1); a = (a / n + 1) * ((p - 1) * (q - 1)) := by
  have a0 : (0 : ℤ) ≤ (d * e - 1) * Int.gcd (n - 1) (d * e - 1) :=
    mul_nonneg (Int.sub_nonneg.2 (by exact_mod_cast hd)) (by positivity)
  simp only [deterministic]
  generalize ((d * e - 1) * Int.gcd (n - 1) (d * e - 1) : ℤ) = a at *
  have ⟨k0, lt⟩ : 0 < a / n + 1 ∧ a < (a / n + 1) * n :=
    ⟨by have := Int.ediv_nonneg a0 n.cast_nonneg; omega, Int.lt_ediv_add_one_mul_self _ (by omega)⟩
  generalize a / n + 1 = k at *
  constructor
  · intro h
    split_ifs at h with c
    obtain ⟨⟨f, rfl⟩, pos, sq⟩ := c
    rw [Int.mul_ediv_cancel_left _ k0.ne'] at *
    have fn : f < n := lt_of_mul_lt_mul_left lt k0.le
    generalize hb : (n + 1 - f : ℤ) = b at *
    generalize (b ^ 2 - 4 * n).toNat.sqrt = u at *
    have ub : (u : ℤ) < b := by nlinarith
    have u0 : (0 : ℤ) < u := by by_contra; rw [show (u : ℤ) = 0 by omega] at sq; omega
    obtain ⟨w, hw⟩ : Even (b - u) := by
      have : Even ((b - u) * (b + u)) := ⟨2 * n, by nlinarith⟩
      grind
    obtain ⟨hp, hq⟩ := Prod.mk.inj (Option.some.inj h)
    have ⟨hp, hq⟩ : (p : ℤ) = w + u ∧ (q : ℤ) = w := by omega
    have prod : (n : ℤ) = p * q := by rw [hp, hq]; nlinarith
    exact ⟨by omega, by exact_mod_cast prod, by congr 1; nlinarith⟩
  · rintro ⟨qp, rfl, rfl⟩
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt qp
    rw [Int.mul_ediv_cancel_left _ k0.ne']
    have b : ((q + u + 1) * q : ℕ) + 1 - ((q + u + 1 : ℕ) - 1 : ℤ) * (q - 1) = 2 * q + (u + 1 : ℕ) := by push_cast; ring
    have D : (2 * q + (u + 1 : ℕ) : ℤ) ^ 2 - 4 * ((q + u + 1) * q : ℕ) = ((u + 1) * (u + 1) : ℕ) := by push_cast; ring
    rw [b, D, Int.toNat_natCast, Nat.sqrt_eq, if_yes ⟨Dvd.intro _ rfl, by positivity, by push_cast; ring⟩]
    congr 2 <;> omega

/-! ## 6.4 Validation -/

@[simp] theorem require_bind {α : Type} (p : Prop) [Decidable p] (e : Indication) (f : Unit → Outcome α) :
    (monadLift (require p e) >>= f : Outcome α) = if p then f () else throw e := by
  unfold require; split <;> rfl

theorem sizes_eq_ok {s nBits : ℕ} {b : Bool} : sizes s nBits b = .ok () ↔ (112 ≤ s ∧ s ≤ 256) ∧ Adequate s nBits ∧ b := by
  simp only [sizes, require]; split_ifs <;> simp only [bind, Except.bind, reduceCtorEq, true_iff, false_iff] <;> tauto

theorem exponent_of_met {I : Intended} {e : ℕ} {K} (h : I.InRange e) (h' : I.Met e K) : Exponent e := by
  cases I <;> simp only [Intended.InRange, Intended.Met, decide_eq_true_eq] at h h'
  · exact h'.1 ▸ h
  · have lo : 2 ^ 16 ≤ e := (Nat.le_log2 (by omega)).1 (by have := h'.2.1; unfold len at this; omega)
    have hi : e < 2 ^ 256 := (Nat.log2_lt (by omega)).1 (by have := h'.2.1; unfold len at this; omega)
    exact ⟨h'.1, by omega, hi⟩
  · exact h

/-- With a test that decides primality, validation accepts the pairs that 6.2.1 calls valid and that fit the inputs. -/
theorem validate_iff {s nBits I P K prime R} (decides : ∀ w, prime w = some (decide w.Prime)) :
    (validate s nBits I P K prime R).run = some (.ok ()) ↔
      (112 ≤ s ∧ s ≤ 256) ∧ Adequate s nBits ∧ I.InRange P.e ∧ I.Met P.e K ∧ len P.n = nBits ∧
      (∀ n ∈ K.moduli, n = P.n) ∧ K.Components P.e ∧ ∃ p q, K.factors P R = some (p, q) ∧ Valid P.n P.e K.d p q := by
  have lift (w) {α} (f : Bool → Outcome α) : (monadLift (prime w) >>= f : Outcome α) = f (decide w.Prime) := by
    rw [decides]; rfl
  have product {p q} (m : ∀ n ∈ K.moduli, n = P.n) (h : K.factors P R = some (p, q)) : P.n = p * q := by
    cases K <;> simp_all [PrivateKey.factors, PrivateKey.moduli]
  have valid {p q} (hp : p.Prime) (hq : q.Prime) (a : 1962 ≤ nBits) (h : Factors nBits P.e p q) :
      p ≠ q ∧ p % 2 = 1 ∧ q % 2 = 1 := by
    have big : 2 ^ 3 ≤ 2 ^ nBits := Nat.pow_le_pow_right two_pos (by omega)
    refine ⟨fun e => ?_, hp.eq_two_or_odd.resolve_left fun e => ?_, hq.eq_two_or_odd.resolve_left fun e => ?_⟩
    · have := h.2.2.1; simp [e] at this; exact this.not_gt (by positivity)
    · have := h.1.1; rw [e] at this; omega
    · have := h.2.1.1; rw [e] at this; omega
  rw [← and_assoc, ← and_assoc, and_assoc (c := _ = true), ← sizes_eq_ok, validate]
  rcases hs : sizes s nBits (I.InRange P.e) with e | _
  · exact iff_of_false (by rintro ⟨⟩) (by simp)
  have ⟨t, a, r⟩ := sizes_eq_ok.1 hs
  change (require _ _ >>= _ : Outcome Unit).run = _ ↔ _
  rw [require_bind]
  split_ifs with c
  swap
  · exact iff_of_false (by rintro ⟨⟩) fun ⟨_, m, l, n, _, p, q, _, v⟩ => c ⟨m, n, l, l ▸ v.2.2.2.2.2.2.1⟩
  obtain ⟨m, n, rfl, even⟩ := c
  rcases hf : K.factors P R with _ | ⟨p, q⟩
  · exact iff_of_false (by rintro ⟨⟩) (by simp)
  change (require _ _ >>= _ : Outcome Unit).run = _ ↔ _
  simp only [require_bind, lift, Valid, isPrime_iff, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq]
  constructor
  · intro h
    split_ifs at h with f hp hq <;> try cases h
    unfold require at h
    split_ifs at h with x <;> try cases h
    have v := valid hp hq (le_of_adequate t.1 a) f
    exact ⟨trivial, m, trivial, n, x.2, p, q, ⟨rfl, rfl⟩, hp, hq, v.1, v.2.1, v.2.2, product n hf, even,
      exponent_of_met r m, f, x.1⟩
  · rintro ⟨-, -, -, -, c, _, _, ⟨rfl, rfl⟩, hp, hq, -, -, -, -, -, -, f, x⟩
    rw [if_yes f, if_yes hp, if_yes hq, require, if_yes ⟨x, c⟩]; rfl

/-! ## 7 RSA in the ring of residues -/

theorem RSAEP_iff {P : PublicKey} {m : ℕ} {c : Fin P.n} :
    RSAEP P m = .ok c ↔ Inner P.n m ∧ (c.val : ZMod P.n) = (m : ZMod P.n) ^ P.e := by
  rw [RSAEP]
  split_ifs with h
  · have : NeZero P.n := ⟨by omega⟩
    rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt c.isLt, and_iff_right h, ← powMod_eq]
    exact ⟨fun e => congrArg Fin.val (Except.ok.inj e).symm, fun e => congrArg _ (Fin.ext e.symm)⟩
  · simp [h]

/-- In the CRT format, the residue that is `c^dP` modulo `p` and `c^dQ` modulo `q`. -/
theorem RSADP_crt {e d p q dP dQ qInv c : ℕ} {m : Fin (p * q)} (inv : qInv * q % p = 1)
    (h : RSADP (.crt (p * q) e d p q dP dQ qInv) c = .ok m) : m ≡ c ^ dP [MOD p] ∧ m ≡ c ^ dQ [MOD q] := by
  rw [RSADP] at h
  split_ifs at h with i
  have ⟨hp, hq⟩ : (p : ℤ) ∣ (p * q : ℕ) ∧ (q : ℤ) ∣ (p * q : ℕ) := by simp
  have : NeZero (p * q) := ⟨by have := i.2; simp only [PrivateKey.n] at this; omega⟩
  have e : (m : ℤ) = _ := (congrArg (fun x : Fin (p * q) => (x : ℤ)) (Except.ok.inj h)).symm.trans (coe_mod ..)
  have one : (1 : ZMod p) = qInv * q := by rw [← Nat.cast_mul, ← ZMod.natCast_mod, inv, Nat.cast_one]
  simp only [← Int.natCast_modEq_iff, Int.ModEq, e, Int.emod_emod_of_dvd _ hp, Int.emod_emod_of_dvd _ hq, power_eq]
  refine ⟨(ZMod.intCast_eq_intCast_iff' ..).1 ?_, by simp⟩
  simp only [Int.cast_add, Int.cast_mul, ZMod.intCast_mod, Int.cast_sub, Int.cast_natCast, ZMod.natCast_mod]
  linear_combination (((c ^ dQ % q : ℕ) : ZMod p) - (c ^ dP : ℕ)) * one

/-! ## 7.2.2 OAEP -/

theorem carried_iff {HA DB K : Bytes} : carried HA DB = some K ↔ ∃ i, DB = HA ++ .replicate i 0 ++ 1 :: K := by
  have unique {i j : ℕ} {K K' : Bytes} (e : List.replicate i (0 : Byte) ++ 1 :: K = .replicate j 0 ++ 1 :: K') :
      K = K' := by
    simpa using congrArg (List.dropWhile (· = 0)) e
  refine ⟨fun h => ⟨_, by simpa [dataBlock] using List.find?_some h⟩, fun ⟨i, e⟩ => ?_⟩
  have block : DB = dataBlock DB.length HA K := by
    rw [dataBlock, show DB.length - _ = i by simp [e]; omega, e]
  have mem : K ∈ (List.range DB.length).map fun j => DB.drop (j + 1) :=
    List.mem_map.2 ⟨HA.length + i, by simp [e], by
      rw [e, List.append_cons]; exact List.drop_left' (by simp; omega)⟩
  obtain ⟨K', h⟩ : ∃ K', carried HA DB = some K' :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨K, mem, decide_eq_true block⟩)
  have := e.symm.trans (show DB = dataBlock DB.length HA K' by simpa using List.find?_some h)
  rw [dataBlock, List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at this
  rw [unique this]; exact h

/-- The mask is the start of `hash(mgfSeed || 0) || hash(mgfSeed || 1) || …`. -/
theorem getElem_MGF {G seed k} {mask : Vector Byte k} (h : MGF G seed k = .ok mask) (i : ℕ) (hi : i < k) (c l b) :
    mask[i] = (G.hash.hash (seed ++ (I2BS 4 ⟨i / G.hash.L, c⟩).toList) l)[i % G.hash.L]'b := by
  simp only [MGF] at h
  split_ifs at h
  cases h
  simp only [Vector.getElem_ofFn]

theorem masked_masked {G seed k} {X Y : Vector Byte k} (h : masked G seed X = .ok Y) : masked G seed Y = .ok X := by
  unfold masked at *
  cases hm : MGF G seed k <;> rw [hm] at h <;> cases h
  exact congrArg Except.ok (Vector.ext fun i hi => by
    rw [getElem_xor_bytes, getElem_xor_bytes, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero])

/-! ## 5.5.2, 5.6 Strings -/

/-- An item `Datalen || Data` can be read off the front of a string. -/
theorem counted_unambiguous {x y : Counted} (h : x.w = y.w) {a b : Bits} (e : x.string ++ a = y.string ++ b) :
    x.Data = y.Data ∧ a = b := by
  obtain ⟨w, X, hX⟩ := x
  obtain ⟨_, Y, hY⟩ := y
  cases h
  simp only [Counted.string, List.append_assoc] at e
  have ⟨l, r⟩ := List.append_inj e (by simp)
  have l : X.length = Y.length := by simpa using congrArg BitVec.toNat (bitsMsb_inj (Vector.toList_inj.1 l))
  have ⟨l, r⟩ := List.append_inj r (by simp [l])
  exact ⟨bitsOfBytesMsb_inj l, r⟩

/-- `MacData` as sections 8 and 9 print it. -/
theorem MacData_eq (C : Confirmation) (E : Established) (P : Party) :
    C.MacData E P = bitsOfBytesMsb (C.direction.message P) ++ C.ID P ++ C.ID P.other ++
      bitsOfBytesMsb (E.EphemData P) ++ bitsOfBytesMsb (E.EphemData P.other) ++ C.Text P := by
  simp [Confirmation.MacData]

theorem allows_iff (F : Family) (D : Direction) : F.Allows D ↔ F = .KAS2 ∨ D = .unilateral .V := by
  rcases F <;> rcases D with (_ | _) | _ <;> simp <;> decide

end Standards.Sp80056bSecond.Mathematics
