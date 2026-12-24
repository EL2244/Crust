import Theorems.Fips186.Primality
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Basic

/-! FIPS 186-5, B.3.1: at most a quarter of the bases let a composite number pass. -/
namespace Standards.Fips186
open ZMod Finset Sp800186
variable {n : ℕ}

private theorem two_mul_card_le {G : Type} [Group G] [Finite G] {H K : Subgroup G} (h : H < K) :
    2 * Nat.card H ≤ Nat.card K := by
  obtain ⟨c, hc⟩ := Subgroup.card_dvd_of_le h.le
  have lt : Nat.card H ≠ Nat.card K := fun e => h.ne (Subgroup.eq_of_le_of_card_ge h.le e.ge)
  have : 0 < Nat.card K := Nat.card_pos
  rw [hc] at lt this ⊢
  obtain _ | _ | c := c
  · simp at this
  · simp at lt
  · nlinarith

private theorem four_mul_card_le {G : Type} [Group G] [Finite G] {H K : Subgroup G} (h : H < K) (hK : K ≠ ⊤) :
    4 * Nat.card H ≤ Nat.card G := by
  have := two_mul_card_le h
  have := two_mul_card_le hK.lt_top
  rw [Subgroup.card_top] at this
  omega

/-- The units whose `e`-th power is `±1` modulo the divisor `d`. -/
private def signs {d : ℕ} (h : d ∣ n) (e : ℕ) : Subgroup (ZMod n)ˣ where
  carrier := {x | castHom h (ZMod d) (x ^ e) = 1 ∨ castHom h (ZMod d) (x ^ e) = -1}
  one_mem' := .inl (by rw [Units.val_one, one_pow, map_one])
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Units.val_mul, mul_pow, map_mul] at *
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp only [hx, hy] <;> simp
  inv_mem' := by
    intro x hx
    have : castHom h (ZMod d) (x ^ e) * castHom h (ZMod d) ((x⁻¹ : (ZMod n)ˣ) ^ e) = 1 := by
      rw [← map_mul, ← mul_pow, Units.mul_inv, one_pow, map_one]
    refine hx.imp (fun hx => ?_) fun hx => ?_ <;> rw [hx] at this
    · rwa [one_mul] at this
    · rwa [neg_one_mul, neg_eq_iff_eq_neg] at this

private theorem cast_cast {c d : ℕ} (hc : c ∣ d) (hd : d ∣ n) (z : ZMod n) :
    castHom hc (ZMod c) (castHom hd (ZMod d) z) = castHom (hc.trans hd) (ZMod c) z :=
  congr($(castHom_comp hc hd) z)

private theorem signs_le {c d : ℕ} (hc : c ∣ d) (hd : d ∣ n) (e : ℕ) : signs hd e ≤ signs (hc.trans hd) e :=
  fun _ hx => hx.imp (fun h => by rw [← cast_cast hc hd, h, map_one]) fun h => by
    rw [← cast_cast hc hd, h, map_neg, map_one]

/-- From a unit whose `e`-th power is `-1`, one whose power is `-1` modulo `u` and `1` modulo `v`. -/
private theorem exists_mixed {u v e : ℕ} (hn : n = u * v) (co : u.Coprime v) (he : e ≠ 0) {x : ZMod n}
    (hx : x ^ e = -1) : ∃ y : (ZMod n)ˣ, y ^ (2 * e) = 1 ∧
      castHom (Dvd.intro _ hn.symm) (ZMod u) (y ^ e) = -1 ∧
      castHom (Dvd.intro_left _ hn.symm) (ZMod v) (y ^ e) = 1 := by
  obtain ⟨k, hu, hv⟩ := Nat.chineseRemainder co 1 0
  have idem : (k : ZMod n) * k = k := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, hn, ← Nat.modEq_and_modEq_iff_modEq_mul co]
    exact ⟨by simpa using hu.mul_left k, ((hv.mul_left k).trans (by simp [Nat.ModEq])).trans hv.symm⟩
  have pow (j : ℕ) : (k * x + (1 - k)) ^ j = k * x ^ j + (1 - k) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih]; linear_combination (x ^ (j + 1) - x ^ j - x + 1) * idem
  have sq : (k * x + (1 - k)) ^ (2 * e) = 1 := by rw [pow, pow_mul', hx]; ring
  refine ⟨.ofPowEqOne _ _ sq (by omega), Units.ext (by simp), ?_, ?_⟩ <;>
    simp only [Units.val_ofPowEqOne, pow, hx, map_add, map_mul, map_sub, map_neg, map_one, map_natCast]
  · simp [(ZMod.natCast_eq_natCast_iff ..).2 hu]
  · simp [(ZMod.natCast_eq_natCast_iff ..).2 hv]

private theorem not_mem_signs {c c' d e : ℕ} (hc : c ∣ d) (hc' : c' ∣ d) (hd : d ∣ n) (h : 2 < c) (h' : 2 < c')
    {y : (ZMod n)ˣ} (hy : castHom (hc.trans hd) (ZMod c) (y ^ e) = -1)
    (hy' : castHom (hc'.trans hd) (ZMod c') (y ^ e) = 1) : y ∉ signs hd e := by
  have := Fact.mk h; have := Fact.mk h'
  rintro (e | e)
  · rw [← cast_cast hc hd, e, map_one] at hy; exact neg_one_ne_one hy.symm
  · rw [← cast_cast hc' hd, e, map_neg, map_one] at hy'; exact neg_one_ne_one hy'

/-- The units that pass Fermat's test. -/
private abbrev fermat (n : ℕ) : Subgroup (ZMod n)ˣ := (powMonoidHom (n - 1)).ker

private theorem squarefree_of_fermat [NeZero n] (h : fermat n = ⊤) : Squarefree n := by
  refine Nat.squarefree_iff_prime_squarefree.2 fun p hp ⟨c, hc⟩ => ?_
  have hn := NeZero.pos n
  obtain ⟨t, ht⟩ : ∃ t : ZMod n, t = (p * c : ℕ) := ⟨_, rfl⟩
  have sq : t * t = 0 := by
    rw [ht, ← Nat.cast_mul, natCast_eq_zero_iff]; exact ⟨c, by rw [hc]; ring⟩
  have pow (j : ℕ) : (1 + t) ^ j = 1 + j * t := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih]; push_cast; linear_combination j * sq
  have := Units.ext_iff.1 (h.ge (Subgroup.mem_top (.ofPowEqOne (1 + t) n (by simp [pow]) hn.ne')))
  simp [pow, hn, Nat.cast_pred] at this
  rw [ht, natCast_eq_zero_iff] at this
  have hc0 : 0 < p * c := Nat.pos_of_ne_zero fun e => by rw [mul_assoc, e] at hc; omega
  have := Nat.le_of_dvd hc0 this
  have := hp.two_le
  nlinarith

private theorem fermat_ne_top {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q) : fermat (p * q) ≠ ⊤ := by
  intro h
  have := Fact.mk hq
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  obtain ⟨x, rfl⟩ := unitsMap_surjective (Dvd.intro_left p rfl) g
  rw [Nat.card_eq_fintype_card, card_units] at hg
  have : x ^ (p * q - 1) = 1 := h.ge (Subgroup.mem_top x)
  have d := orderOf_dvd_of_pow_eq_one (x := unitsMap (Dvd.intro_left p rfl) x) (by rw [← map_pow, this, map_one])
  have := hp.two_le
  rw [hg, show p * q - 1 = p - 1 + (q - 1) * p by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt lt; simp [mul_add, mul_comm]; omega,
    Nat.dvd_add_left (dvd_mul_right ..)] at d
  have := Nat.le_of_dvd (by omega) d
  omega

private theorem card_fermat_le {p k : ℕ} (hp : p.Prime) : Nat.card (fermat (p ^ (k + 1))) ≤ p - 1 := by
  have := Fact.mk hp
  rw [← card_units p, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective
    ((unitsMap (dvd_pow_self p k.succ_ne_zero)).comp (fermat _).subtype) ((injective_iff_map_eq_one _).2 ?_)
  rintro ⟨x, hx⟩ h
  have h1 : ((p : ℕ) : ZMod (p ^ (k + 1))) ∣ x - 1 := by
    obtain ⟨z, hz⟩ := natCast_zmod_surjective (x : ZMod (p ^ (k + 1)))
    have := Units.ext_iff.1 h
    simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, unitsMap_val, ← hz, Units.val_one] at this
    rw [cast_natCast (dvd_pow_self p k.succ_ne_zero), ← Nat.cast_one, natCast_eq_natCast_iff] at this
    obtain ⟨c, hc⟩ := this.symm.dvd
    exact ⟨c, by rw [← hz]; exact_mod_cast congrArg (Int.cast (R := ZMod (p ^ (k + 1)))) hc⟩
  have h2 := dvd_sub_pow_of_dvd_sub h1 k
  rw [← Nat.cast_pow, natCast_self, zero_dvd_iff, one_pow, sub_eq_zero] at h2
  have co : (p ^ k).Coprime (p ^ (k + 1) - 1) :=
    ((Nat.coprime_self_sub_right (Nat.one_le_pow _ _ hp.pos)).2 (by simp)).coprime_dvd_left (pow_dvd_pow p k.le_succ)
  exact Subtype.ext (pow_eq_one_iff_of_coprime co |>.1 ⟨Units.ext h2, hx⟩)

private theorem exists_split (h : 1 < n) :
    ∃ p k r : ℕ, p.Prime ∧ n = p ^ (k + 1) * r ∧ (p ^ (k + 1)).Coprime r := by
  have hp := Nat.minFac_prime h.ne'
  obtain ⟨_ | k, r, hr, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) _ hp.ne_one
  · exact absurd (by simpa [← show n = r by simpa using e] using n.minFac_dvd) hr
  · exact ⟨_, k, r, hp, e, (hp.coprime_iff_not_dvd.2 hr).pow_left _⟩

private theorem two_lt_of_dvd {d : ℕ} (odd : Odd n) (h : d ∣ n) (h1 : d ≠ 1) : 2 < d := by
  obtain ⟨c, hc⟩ := odd.of_dvd_nat h
  omega

private theorem exponent_eq_zero {p k : ℕ} (hn : Squarefree n) (hp : p.Prime) (h : p ^ (k + 1) ∣ n) : k = 0 := by
  have := (Nat.squarefree_pow_iff hp.ne_one k.succ_ne_zero).1 (hn.squarefree_of_dvd h)
  omega

private theorem signs_le_fermat {e : ℕ} (he : 2 * e ∣ n - 1) : signs (dvd_refl n) e ≤ fermat n := by
  obtain ⟨c, hc⟩ := he
  rintro x (h | h) <;> rw [castHom_self, RingHom.id_apply] at h <;> ext <;>
    simp [hc, mul_comm 2 e, pow_mul, h]

/-- For a prime power, the units that pass Fermat's test embed in the units modulo the prime. Otherwise there is a
subgroup strictly between `signs` and all units: those that pass Fermat's test, or, if all do and `n` therefore has
three coprime factors, those with a sign modulo the product of two of them. -/
private theorem card_signs_le [NeZero n] (odd : Odd n) (h9 : 9 < n) (composite : ¬n.Prime) {e : ℕ} (he0 : e ≠ 0)
    (he : 2 * e ∣ n - 1) {x : ZMod n} (hx : x ^ e = -1) : 4 * Nat.card (signs (dvd_refl n) e) ≤ n.totient := by
  have le := signs_le_fermat he
  obtain ⟨p, k, r, hp, hn, co⟩ := exists_split (by omega : 1 < n)
  have power {p k : ℕ} (hp : p.Prime) : p ^ (k + 1) ≠ 1 := (Nat.one_lt_pow k.succ_ne_zero hp.one_lt).ne'
  by_cases hr : r = 1
  · obtain rfl : n = p ^ (k + 1) := by simpa [hr] using hn
    have := (Subgroup.card_le_of_le le).trans (card_fermat_le hp)
    have p2 := two_lt_of_dvd odd (dvd_pow_self p k.succ_ne_zero) hp.ne_one
    have : 4 ≤ p ^ k := by
      obtain _ | _ | k := k
      · simp [hp] at composite
      · norm_num at h9 ⊢; by_contra; nlinarith
      · exact (Nat.pow_le_pow_right (n := 2) two_pos (Nat.le_add_left 2 k)).trans (Nat.pow_le_pow_left p2.le _)
    rw [Nat.totient_prime_pow_succ hp]
    exact Nat.mul_le_mul ‹_› ‹_›
  rw [← card_units_eq_totient, ← Nat.card_eq_fintype_card]
  obtain ⟨y, y2, yu, yr⟩ := exists_mixed hn co he0 hx
  have hu : p ^ (k + 1) ∣ n := Dvd.intro _ hn.symm
  have hr' : r ∣ n := Dvd.intro_left _ hn.symm
  have hy := not_mem_signs hu hr' (dvd_refl n) (two_lt_of_dvd odd hu (power hp)) (two_lt_of_dvd odd hr' hr) yu yr
  by_cases all : fermat n = ⊤
  swap
  · obtain ⟨c, hc⟩ := he
    exact four_mul_card_le (lt_of_le_of_ne le fun e => hy (e.ge (by simp [hc, pow_mul y (2 * _), y2]))) all
  obtain ⟨q, j, s, hq, hr, co'⟩ := exists_split (two_lt_of_dvd odd hr' hr).le
  have hv : q ^ (j + 1) ∣ r := Dvd.intro _ hr.symm
  have hs : s ∣ r := Dvd.intro_left _ hr.symm
  by_cases s1 : s = 1
  · obtain rfl := exponent_eq_zero (squarefree_of_fermat all) hp hu
    obtain rfl := exponent_eq_zero (squarefree_of_fermat all) hq (hv.trans hr')
    simp only [s1, zero_add, pow_one, mul_one] at hr hn co
    subst hr
    rcases lt_or_gt_of_ne ((Nat.coprime_primes hp hq).1 co) with lt | lt
    · exact absurd (hn ▸ all) (fermat_ne_top hp hq lt)
    · exact absurd ((hn.trans (mul_comm ..)) ▸ all) (fermat_ne_top hq hp lt)
  obtain ⟨z, -, zv, zs⟩ := exists_mixed (n := n) (u := q ^ (j + 1)) (v := p ^ (k + 1) * s) (by rw [hn, hr]; ring)
    ((co.symm.coprime_dvd_left hv).mul_right co') he0 hx
  have hz := not_mem_signs hv hs hr' (two_lt_of_dvd odd (hv.trans hr') (power hq)) (two_lt_of_dvd odd (hs.trans hr') s1)
    zv (by have := congrArg (castHom (dvd_mul_left s _) (ZMod s)) zs; rwa [cast_cast, map_one] at this)
  exact four_mul_card_le (K := signs hr' e) (lt_of_le_of_ne (signs_le hr' (dvd_refl n) e) fun e => hy (e.ge (.inl yr)))
    fun e => hz (e.ge (Subgroup.mem_top z))

/-- B.3.1, Rabin's bound: for an odd composite `w > 9`, at most a quarter of the units modulo `w` are bases to which `w`
is a strong probable prime. -/
theorem rabin_bound {w a m : ℕ} (odd : Odd w) (h9 : 9 < w) (composite : ¬w.Prime) (hw : w - 1 = 2 ^ a * m)
    (hm : Odd m) : 4 * {b : ZMod w | b ^ m = 1 ∨ ∃ j < a, b ^ (2 ^ j * m) = -1}.ncard ≤ w.totient := by
  classical
  have : NeZero w := ⟨by omega⟩
  obtain _ | a := a
  · obtain ⟨_, _⟩ := odd; obtain ⟨_, _⟩ := hm; omega
  let P (j : ℕ) := ∃ x : ZMod w, x ^ (2 ^ j * m) = -1
  obtain ⟨x, hx⟩ : P (Nat.findGreatest P a) := Nat.findGreatest_spec a.zero_le ⟨-1, by simp [hm.neg_one_pow]⟩
  have largest (j) (hj : j ≤ a) : P j → j ≤ Nat.findGreatest P a := Nat.le_findGreatest hj
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (Nat.findGreatest_le (P := P) a)
  generalize Nat.findGreatest P a = k at *
  have h0 : 2 ^ k * m ≠ 0 := mul_ne_zero (by positivity) hm.pos.ne'
  refine le_trans (Nat.mul_le_mul_left 4 ?_) (card_signs_le odd h9 composite h0 ⟨2 ^ c, by rw [hw, hc]; ring⟩ hx)
  refine (Set.ncard_le_ncard (t := Units.val '' signs (dvd_refl w) (2 ^ k * m)) fun b hb => ?_).trans
    (Set.ncard_image_le ..)
  have sign : b ^ (2 ^ k * m) = 1 ∨ b ^ (2 ^ k * m) = -1 := by
    rcases hb with hb | ⟨j, hj, hb⟩
    · exact .inl (by rw [pow_mul', hb, one_pow])
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (largest j (by omega) ⟨b, hb⟩)
      rw [pow_add, mul_right_comm, pow_mul, hb]; exact neg_one_pow_eq_or ..
  exact ⟨.ofPowEqOne b (2 ^ k * m * 2) (by rcases sign with h | h <;> rw [pow_mul, h] <;> simp) (by omega),
    by simpa [signs] using sign, rfl⟩

/-- B.3.1: the bound of `rabin_bound` fails for 9, which has six units, of which 1 and 8 pass. -/
theorem rabin_bound_nine : {b ∈ range 9 | MillerRabin.round 9 3 1 b} = {1, 8} ∧ Nat.totient 9 = 6 := by
  decide +kernel

/-- B.3.1: the bound of `rabin_bound` is attained for 15, which has eight units, of which 1 and 14 pass. -/
theorem rabin_bound_fifteen : {b ∈ range 15 | MillerRabin.round 15 1 7 b} = {1, 14} ∧ Nat.totient 15 = 8 := by
  decide +kernel

private theorem card_round_nine : 4 * #{b ∈ Icc 2 7 | MillerRabin.round 9 3 1 b} ≤ 6 := by decide +kernel

/-- B.3.1: for every odd composite `w`, with `a` and `m` of steps 1 and 2, at most a quarter of the `w - 3` bases that
step 4.2 keeps reach step 4.7. -/
theorem MillerRabin.card_round_le {w : ℕ} [NeZero w] (odd : Odd w) (h1 : 1 < w) (composite : ¬w.Prime) :
    let a := (factorTwos (w - 1)).2
    4 * #{b ∈ Icc 2 (w - 2) | round w a ((w - 1) / 2 ^ a) b} ≤ w - 3 := by
  intro a
  obtain ⟨largest, hw, hm⟩ := factorTwos_largest (k := w - 1) (by omega)
  have ⟨c, hc⟩ := odd
  by_cases h9 : 9 < w
  · have ha : 0 < a := largest.2 ⟨c, by omega⟩
    have := rabin_bound odd h9 composite hw hm
    have := Nat.totient_lt w h1
    have := mt (Nat.totient_eq_iff_prime (by omega)).1 composite
    obtain ⟨_, _⟩ := Nat.totient_even (n := w) (by omega)
    refine (Nat.mul_le_mul_left 4 ?_).trans (le_trans ‹4 * _ ≤ _› (by omega))
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn Nat.cast (fun b hb => (round_iff h1 ha).1 (mem_filter.1 hb).2)
      fun x hx y hy e => ?_
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hx hy
    exact Nat.ModEq.eq_of_lt_of_lt ((natCast_eq_natCast_iff ..).1 e) (by omega) (by omega)
  · obtain rfl : w = 9 := by
      interval_cases w <;> first | rfl | omega | exact absurd (by decide) composite
    obtain e : a = 3 := largest.unique ⟨by decide, fun j hj => (Nat.pow_dvd_pow_iff_le_right one_lt_two).1 hj⟩
    rw [e]; exact (card_round_nine :)

end Standards.Fips186
