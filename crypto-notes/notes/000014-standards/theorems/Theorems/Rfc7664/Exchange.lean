import Theorems.Rfc7664.Groups
import Theorems.Sp800186.Auxiliary
import Theorems.Sp800186.Curves

/-! RFC 7664, section 3: the password element and the two exchanges. -/
namespace Standards.Rfc7664
variable (f : Functions) (Alice Bob password : Bits) (label : String)

/-! ## The password element -/

/-- Both peers compute the same base, whichever identity each puts first. -/
theorem base_comm : base f Alice Bob password = base f Bob Alice password := by
  funext c; rw [base, base, min_comm, max_comm]

theorem base_add (c : ℕ) : base f Alice Bob password (c + 256) = base f Alice Bob password c := by
  rw [base, base, BitVec.ofNat_add, show BitVec.ofNat 8 256 = 0#8 from rfl, BitVec.add_zero]

theorem seed_range (p : ℕ) [NeZero (p - 1)] (base : Bits) : 1 ≤ seed f label p base ∧ seed f label p base ≤ p - 1 :=
  ⟨Nat.le_add_left .., Fin.isLt _⟩

/-- A search among values with the period 256 ends if one of the first 256 is taken, and otherwise never. -/
private theorem ends_iff {α : Type} {attempt : ℕ → Option α} (h : ∀ c, attempt (c + 256) = attempt c) :
    (∃ a, First attempt 1 a) ↔ ∃ c ∈ Set.Icc 1 256, (attempt c).isSome := by
  classical
  constructor
  · rintro ⟨a, n, e, hn⟩
    refine ⟨1 + n, ⟨by omega, not_lt.1 fun l => ?_⟩, by simp [e]⟩
    rw [show 1 + n = 1 + (n - 256) + 256 by omega, h, hn _ (by omega)] at e; cases e
  · rintro ⟨c, ⟨h1, -⟩, e⟩
    have ex : ∃ n, (attempt (1 + n)).isSome := ⟨c - 1, by rwa [show 1 + (c - 1) = c by omega]⟩
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (Nat.find_spec ex)
    exact ⟨a, _, e, fun j hj => by simpa using Nat.find_min ex hj⟩

variable {p : ℕ} [NeZero p] [NeZero (p - 1)]

namespace ECC
variable (D : Domain (.prime p)) (k : ℕ) (sqrt : GF p → GF p)

/-- The loop ends if one of the 256 values of the counter gives a residue. -/
theorem ends_iff : (PE f Alice Bob password label sqrt D k).isSome ↔
    ∃ c ∈ Set.Icc 1 256, (attempt f Alice Bob password label D c).isSome := by
  rw [← Rfc7664.ends_iff fun c => by simp only [attempt, base_add]]
  simp only [PE, bind, Option.isSome_iff_exists, Option.bind_eq_some_iff, loop_eq_some, Hunted, reduceCtorEq, false_or,
    true_and]
  exact ⟨fun ⟨_, a, h, _⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨_, a, h, (apply_ite some ..).symm⟩⟩

/-- The password element is the point with the first suitable seed as `x` and the last bit of its base in `y`. This
depends neither on `k` nor on the root that `sqrt` chooses. -/
theorem PE_eq_some [GF.OddPrime p] (hs : ∀ v, IsSquare v → sqrt v ^ 2 = v) {x y} :
    PE f Alice Bob password label sqrt D k = some (x, y) ↔
      ∃ save, First (attempt f Alice Bob password label D) 1 (x, save) ∧
        D.OnCurve (some (x, y)) ∧ lsb y.val = lsbBits save := by
  have flip {y : GF p} (h : y ≠ 0) : lsb (-y).val = !lsb y.val := by
    have := (Fact.out : p.Prime).eq_two_or_odd; have := GF.OddPrime.two_lt (p := p); have := y.val_lt
    have : y.val ≠ 0 := fun e => h (GF.ext e)
    rw [GF.val_neg, Nat.mod_eq_of_lt (by omega)]; simp only [lsb, ← decide_not, decide_eq_decide]; omega
  simp only [PE, bind, Option.bind_eq_some_iff, loop_eq_some, Hunted, reduceCtorEq, false_or, true_and, Prod.exists]
  have root {x save} (h : First (attempt f Alice Bob password label D) 1 (x, save)) :
      sqrt (x ^ 3 + D.a * x + D.b) ^ 2 = x ^ 3 + D.a * x + D.b ∧ sqrt (x ^ 3 + D.a * x + D.b) ≠ 0 := by
    obtain ⟨n, e, -⟩ := h
    simp only [attempt] at e; split_ifs at e with c; cases e
    have := (lgr_eq_one_iff _).1 c
    exact ⟨hs _ this.2, fun e => this.1 (by rw [← hs _ this.2, e]; simp)⟩
  constructor
  · rintro ⟨x', save, h, e⟩
    obtain ⟨r, r0⟩ := root h
    split_ifs at e with c <;> cases e
    · exact ⟨save, h, r, c⟩
    · exact ⟨save, h, (neg_sq _).trans r, by rw [flip r0]; exact (Bool.not_eq_iff.2 (by simpa using c))⟩
  · rintro ⟨save, h, (on : y ^ 2 = _), e⟩
    obtain ⟨r, r0⟩ := root h
    refine ⟨x, save, h, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (on.trans r.symm) with rfl | rfl
    · rw [if_yes e]; rfl
    · rw [if_no (by rw [← e, flip r0]; simp)]; rfl

theorem PE_comm : PE f Alice Bob password label sqrt D k = PE f Bob Alice password label sqrt D k := by
  have : attempt f Alice Bob password label D = attempt f Bob Alice password label D := by
    funext c; rw [attempt, attempt, base_comm]
  rw [PE, PE]; congr 1; ext; rw [loop_eq_some, this, loop_eq_some]

variable {D k sqrt} [GF.OddPrime p] [hD : D.Valid] (one : D.h = 1)
include one

/-- The password element is a valid element. -/
theorem PE_valid (hs : ∀ v, IsSquare v → sqrt v ^ 2 = v) {x y}
    (e : PE f Alice Bob password label sqrt D k = some (x, y)) : validate D (some (x.val, y.val)) = some (some (x, y)) := by
  obtain ⟨save, ⟨n, e, -⟩, on, -⟩ := (PE_eq_some f Alice Bob password label D k sqrt hs).1 e
  refine (validate_eq_some D one).2 ⟨x, y, fun z => ?_, on, rfl, rfl⟩
  simp only [attempt] at e; split_ifs at e
  have := seed_range f label p (base f Alice Bob password (1 + n))
  have v := congrArg GF.val ((Prod.mk.inj (Option.some.inj e)).1.trans z)
  have := NeZero.pos p
  rw [GF.val_ofNat, Nat.mod_eq_of_lt (by omega)] at v
  exact absurd (v.trans (Nat.zero_mod p)) (by omega)

omit [NeZero (p - 1)] in
/-- Of the `p` values of `x`, `(q - 1) / 2` give a residue. -/
theorem card_residues : 2 * Nat.card {x : GF p // lgr (x ^ 3 + D.a * x + D.b).val p = 1} + 1 = D.n := by
  classical
  have e : D.Point ≃ Option (Σ x : GF p, {y : GF p // D.OnCurve (some (x, y))}) :=
    ⟨fun | ⟨.none, _⟩ => .none | ⟨some (x, y), h⟩ => some ⟨x, y, h⟩,
     fun | .none => ⟨.none, trivial⟩ | some ⟨x, y, h⟩ => ⟨some (x, y), h⟩,
     by rintro ⟨_ | _, _⟩ <;> rfl, by rintro (_ | _) <;> rfl⟩
  have each (x : GF p) : Nat.card {y : GF p // D.OnCurve (some (x, y))} =
      if lgr (x ^ 3 + D.a * x + D.b).val p = 1 then 2 else 0 := by
    split_ifs with c <;> rw [lgr_eq_one_iff] at c
    · obtain ⟨ne, r, hr⟩ := c
      have r0 : r ≠ -r := fun e => ne (hr.trans (mul_left_cancel₀ GF.two_ne_zero' (by linear_combination r * e)))
      rw [← Set.ncard_pair r0, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (.subtypeEquivRight fun y => show y ^ 2 = _ ↔ _ by
        rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]; rfl)
    · have : IsEmpty {y : GF p // D.OnCurve (some (x, y))} := ⟨fun ⟨y, (h : y ^ 2 = _)⟩ =>
        c ⟨h ▸ pow_ne_zero 2 (y_ne_zero D one h), y, by rw [← h, sq]⟩⟩
      exact Nat.card_of_isEmpty
  rw [show D.n = Nat.card D.Point by rw [hD.card, one, one_mul], Nat.card_congr e, Finite.card_option, Nat.card_sigma]
  simp only [each]; simp [Finset.sum_ite, Fintype.card_subtype, mul_comm]

end ECC

namespace FFC
variable (D : FFCDomain p) (k : ℕ)

theorem PE_eq_some {X} :
    PE f Alice Bob password label D k = some X ↔ First (attempt f Alice Bob password label D) 1 X := by
  simp [PE, loop_eq_some, Hunted]

theorem ends_iff : (PE f Alice Bob password label D k).isSome ↔
    ∃ c ∈ Set.Icc 1 256, (attempt f Alice Bob password label D c).isSome := by
  rw [← Rfc7664.ends_iff fun c => by simp only [attempt, base_add]]
  simp only [Option.isSome_iff_exists, PE_eq_some]

theorem PE_comm : PE f Alice Bob password label D k = PE f Bob Alice password label D k := by
  have : attempt f Alice Bob password label D = attempt f Bob Alice password label D := by
    funext c; rw [attempt, attempt, base_comm]
  ext; rw [PE_eq_some, this, PE_eq_some]

variable {D} [GF.OddPrime p] (h : D.Valid)
include h

omit [NeZero (p - 1)] in
private theorem dvd : D.q ∣ p - 1 := by
  have := (Fact.out : p.Prime).eq_two_or_odd; have := GF.OddPrime.two_lt (p := p)
  exact h.dvd.trans ⟨2, by omega⟩

/-- The password element generates a group of the order `q`. -/
theorem orderOf_PE {X} (e : PE f Alice Bob password label D k = some X) : orderOf X = D.q := by
  obtain ⟨n, e, -⟩ := (PE_eq_some ..).1 e
  simp only [attempt] at e; split_ifs at e with c; cases e
  have := Fact.mk h.prime
  refine orderOf_eq_prime ?_ (one_lt_val.1 c).2
  rw [← pow_mul, Nat.div_mul_cancel (dvd h)]
  refine (congrArg (fun n => _ ^ (n - 1)) GF.card).symm.trans (FiniteField.pow_card_sub_one_eq_one _ fun e => ?_)
  have := seed_range f label p (base f Alice Bob password (1 + n))
  replace e := congrArg GF.val e
  have := NeZero.pos p
  rw [GF.val_ofNat, Nat.mod_eq_of_lt (by omega)] at e
  exact absurd (e.trans (Nat.zero_mod p)) (by omega)

omit [NeZero (p - 1)] in
/-- One seed in `q` is passed over. -/
theorem card_passed : Nat.card {seed : (GF p)ˣ // ¬(seed.val ^ ((p - 1) / D.q)).val > 1} * D.q = p - 1 := by
  have card : Nat.card (GF p)ˣ = p - 1 := by rw [Nat.card_units, Nat.card_eq_fintype_card, GF.card]
  have := IsCyclic.card_powMonoidHom_ker (GF p)ˣ ((p - 1) / D.q)
  rw [card, Nat.gcd_eq_right (Nat.div_dvd_of_dvd (dvd h))] at this
  refine .trans (congrArg (· * D.q) (.trans (Nat.card_congr (.subtypeEquivRight fun u => ?_)) this))
    (Nat.div_mul_cancel (dvd h))
  simp [one_lt_val, Units.ext_iff]

end FFC

/-! ## The exchanges -/

variable {G : Group} {Γ : Type} [AddCommGroup Γ] {φ : Γ → G.Element} (h : G.IsGroup φ) {PE : Γ}

theorem commit_spec {PE random i private' c} (e : commit G PE random i = some (private', c)) :
    ∃ mask : Range G.q, c = ⟨(private' + mask) % G.q, G.numbers (G.inverse (G.scalar_op mask PE))⟩ ∧
      1 < c.scalar ∧ c.scalar < G.q := by
  obtain ⟨n, e, -⟩ := (commit_eq_some ..).1 e
  simp only [commitOf] at e; split_ifs at e with l; cases e
  exact ⟨_, rfl, not_lt.1 l, Nat.mod_lt _ (NeZero.pos _)⟩

theorem sharedSecret_eq_some {PE private' own peer ss} : sharedSecret G PE private' own peer = some ss ↔
    own ≠ peer ∧ (1 < peer.scalar ∧ peer.scalar < G.q) ∧ ∃ X, G.validate peer.Element = some X ∧
      G.F (G.scalar_op private' (G.element_op X (G.scalar_op peer.scalar PE))) = some ss := by
  cases own; cases peer; simp [sharedSecret, bind, Option.bind_eq_some_iff]

include h

/-- If both use the same password element, a peer that accepts the commit of the other computes `F` of the element
times the two private values, which exists. -/
theorem sharedSecret_eq (hPE : PE ≠ 0) {own peer random i a b} (e : commit G (φ PE) random i = some (b, peer))
    (ne : own ≠ peer) (valid : (G.validate peer.Element).isSome) :
    sharedSecret G (φ PE) a own peer = G.F (φ ((a.val * b.val) • PE)) ∧ (G.F (φ ((a.val * b.val) • PE))).isSome := by
  have := Fact.mk h.prime
  have order : addOrderOf PE = G.q := addOrderOf_eq_prime (h.card ▸ card_nsmul_eq_zero') hPE
  have some : (G.F (φ ((a.val * b.val) • PE))).isSome := h.F _ fun e => by
    rcases (Nat.Prime.dvd_mul h.prime).1 (order ▸ addOrderOf_dvd_of_nsmul_eq_zero e) with d | d
    · exact Nat.not_dvd_of_pos_of_lt (by omega) a.2.2 d
    · exact Nat.not_dvd_of_pos_of_lt (by omega) b.2.2 d
  obtain ⟨mask, rfl, range⟩ := commit_spec e
  obtain ⟨X, valid⟩ := Option.isSome_iff_exists.1 valid
  obtain ⟨ss, hs⟩ := Option.isSome_iff_exists.1 some
  refine ⟨hs ▸ sharedSecret_eq_some.2 ⟨ne, range, X, valid, ?_⟩, some⟩
  obtain ⟨x, -, rfl, e⟩ := h.validate _ _ valid
  rw [h.scalar_op, h.inverse] at e
  rw [← h.injective e, h.scalar_op, h.element_op, h.scalar_op, ← hs,
    ← nsmul_eq_mod_nsmul _ (order ▸ addOrderOf_nsmul_eq_zero PE), add_nsmul, mul_nsmul']
  congr 3; abel

/-- Two peers with the same password element that accept each other's commits have the same secret. -/
theorem sharedSecret_comm (hPE : PE ≠ 0) {A B r r' i j a b s t} (hA : commit G (φ PE) r i = some (a, A))
    (hB : commit G (φ PE) r' j = some (b, B)) (hs : sharedSecret G (φ PE) a A B = some s)
    (ht : sharedSecret G (φ PE) b B A = some t) : s = t := by
  obtain ⟨n, -, _, v, -⟩ := sharedSecret_eq_some.1 hs
  obtain ⟨n', -, _, v', -⟩ := sharedSecret_eq_some.1 ht
  rw [(sharedSecret_eq h hPE hB n (by simp [v])).1] at hs
  rw [(sharedSecret_eq h hPE hA n' (by simp [v'])).1, mul_comm, hs] at ht
  exact Option.some.inj ht

omit h in
/-- A peer that knows the password element can make the argument of `F` the identity element. -/
theorem sharedSecret_identity (h : G.IsGroup φ) {own a s} (range : 1 < s ∧ s < G.q)
    (ne : own ≠ ⟨s, G.numbers (φ (-(s • PE)))⟩) (valid : G.validate (G.numbers (φ (-(s • PE)))) = some (φ (-(s • PE)))) :
    sharedSecret G (φ PE) a own ⟨s, G.numbers (φ (-(s • PE)))⟩ = G.F (φ 0) := by
  ext ss; simp [sharedSecret_eq_some, ne, range, valid, h.scalar_op, h.element_op]

omit h in
theorem subkeys_append (e : Encodings G) (ss : ℕ) : (subkeys f e ss).1.toList ++ (subkeys f e ss).2.toList =
    (f.KDF (len G.p * 2) (e.ss ss) "Dragonfly Key Derivation").toList := by
  simp only [subkeys, toList_first]
  rw [List.take_of_length_le (l := List.drop ..) (by simp; omega), List.take_append_drop]

omit h in
/-- Authentication succeeds on the confirmation that the peer computes from the same secret, and on nothing else. -/
theorem accept_eq_some (e : Encodings G) {ss own peer id received mk} : accept f e ss own peer id received = some mk ↔
    received = confirm f e (subkeys f e ss).1 peer own id ∧ mk = (subkeys f e ss).2 := by
  simp [accept, bind, Option.bind_eq_some_iff, eq_comm (a := mk)]

/-- Two peers with the same password element, whose commits differ and are valid, both succeed with the same key. -/
theorem complete (e : Encodings G) (hPE : PE ≠ 0) {A B r r' i j a b} (hA : commit G (φ PE) r i = some (a, A))
    (hB : commit G (φ PE) r' j = some (b, B)) (ne : A ≠ B) (vA : (G.validate A.Element).isSome)
    (vB : (G.validate B.Element).isSome) : ∃ ss, let (kck, mk) := subkeys f e ss
      sharedSecret G (φ PE) a A B = some ss ∧ accept f e ss A B Bob (confirm f e kck B A Bob) = some mk ∧
      sharedSecret G (φ PE) b B A = some ss ∧ accept f e ss B A Alice (confirm f e kck A B Alice) = some mk := by
  obtain ⟨s, some⟩ := sharedSecret_eq h hPE hB ne vB
  obtain ⟨ss, hs⟩ := Option.isSome_iff_exists.1 some
  exact ⟨ss, s.trans hs, (accept_eq_some ..).2 ⟨rfl, rfl⟩,
    (sharedSecret_eq h hPE hA ne.symm vA).1.trans (mul_comm b.val _ ▸ hs), (accept_eq_some ..).2 ⟨rfl, rfl⟩⟩

omit h [NeZero (p - 1)] in
/-- In an ECC group, the element of a commit is valid unless `x = 0`. -/
theorem ECC.commit_valid [GF.OddPrime p] {D : Domain (.prime p)} [hD : D.Valid] (one : D.h = 1) {PE : D.Point}
    (hPE : PE ≠ 0) {random i a c} (e : commit (ECC D one) PE.1 random i = some (a, c)) :
    ∃ x y, c.Element = some (x, y) ∧ (((ECC D one).validate c.Element).isSome ↔ x ≠ 0) := by
  obtain ⟨mask, rfl, -⟩ := commit_spec e
  have h := isGroup D one
  have := Fact.mk h.prime
  have order : addOrderOf PE = (ECC D one).q := addOrderOf_eq_prime (h.card ▸ card_nsmul_eq_zero') hPE
  simp only [h.scalar_op, h.inverse]
  generalize hQ : -(mask.val • PE) = Q
  obtain ⟨_ | ⟨x, y⟩, on⟩ := Q
  · have := addOrderOf_dvd_of_nsmul_eq_zero (neg_eq_zero.1 (hQ.trans (Curve.Point.val_eq_none.1 rfl)))
    exact absurd (order.symm.dvd.trans this) (Nat.not_dvd_of_pos_of_lt (by omega) mask.2.2)
  refine ⟨x.val, y.val, rfl, Option.isSome_iff_exists.trans ⟨?_, fun n => ⟨_, (validate_eq_some D one).2
    ⟨x, y, fun z => n (z ▸ rfl), on, rfl, rfl⟩⟩⟩⟩
  rintro ⟨X, v : validate D (some (GF.val x, GF.val y)) = some X⟩ z
  obtain ⟨x', _, n, -, -, e⟩ := (validate_eq_some D one).1 v
  exact n (GF.ext ((Prod.mk.inj (Option.some.inj e)).1.symm.trans z))

omit h [NeZero (p - 1)] in
/-- In an FFC group of odd order, the element of a commit is valid. -/
theorem FFC.commit_valid [GF.OddPrime p] {D : FFCDomain p} (hq : D.q.Prime) (odd : D.q ≠ 2) {PE : GF p}
    (hPE : orderOf PE = D.q) {random i a c} (e : commit (FFC D) PE random i = some (a, c)) :
    ((FFC D).validate c.Element).isSome := by
  obtain ⟨mask, rfl, -⟩ := commit_spec e
  refine Option.isSome_iff_exists.2 ⟨((PE ^ mask.val)⁻¹ : GF p), (validate_eq_some hq odd).2 ⟨?_, rfl⟩⟩
  rw [← inv_pow, Nat.Coprime.orderOf_pow, ← hPE]
  · exact orderOf_eq_orderOf_iff.2 (by simp)
  · rw [show orderOf PE⁻¹ = D.q from hPE ▸ orderOf_eq_orderOf_iff.2 (by simp), hq.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by omega) mask.2.2

/-! ## The premises can be met -/

omit h

theorem witness_ECC : (ECC Sp800186.P256).IsGroup (Subtype.val : Sp800186.P256.Point → _) := ECC.isGroup _ rfl

omit [NeZero (p - 1)] in
theorem witness_sqrt [GF.OddPrime p] (v : GF p) (s : IsSquare v) : (Sp800186.sqrt v).getD 0 ^ 2 = v := by
  cases e : Sp800186.sqrt v with
  | none => exact absurd s (Sp800186.sqrt_eq_none_iff.1 e)
  | some y => exact Sp800186.sqrt_sound e

/-- P-256 has a point with `x = 0`, which is not a valid element. -/
theorem witness_zero : let y := 0x66485c780e2f83d72433bd5d84a06bb6541c2af31dae871728bf856a174f93f4
    Sp800186.P256.OnCurve (some (0, .ofNat _ y)) ∧ ECC.validate Sp800186.P256 (some (0, y)) = none :=
  ⟨show _ = _ by decide +kernel, by decide +kernel⟩

theorem witness_FFC : ∃ _ : GF.OddPrime 23, FFCDomain.Valid (p := 23) { G := 2, q := 11 } :=
  have e : (2 : GF 23) ^ 11 = 1 ∧ (2 : GF 23) ≠ 1 := by decide +kernel
  have : GF.OddPrime 23 := ⟨by decide +kernel, by decide⟩
  have := Fact.mk Nat.prime_eleven
  ⟨‹_›, this.out, orderOf_eq_prime e.1 e.2, by decide⟩

end Standards.Rfc7664
