import Theorems.Rfc9382Second.Mathematics
import Standards.Rfc7664Second
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! Dragonfly in Mathlib's groups. -/
namespace Standards.Rfc7664Second
open Rfc9382Second Rfc9382Second.Process

/-! ## Notation -/

theorem len_eq {p : ℕ} (h : p ≠ 0) : len p = (Nat.digits 2 p).length := by
  rw [len, Nat.log2_eq_log_two, Nat.length_digits _ _ one_lt_two h]

theorem lsb_append (a : Bits) (b : Bool) : lsb (a ++ [b]) = b.toNat := by
  cases b <;> simp [lsb, natOfBitsMsb, natOfBitsLsb]

theorem min_max {a b : Bits} (h : a ≠ b) : min a b = a ⊓ b ∧ max a b = a ⊔ b := by
  obtain h | h := lt_or_gt_of_ne h <;> simp [min, max, h, h.le, h.not_gt]

theorem min_max_comm (a b : Bits) : min a b = min b a ∧ max a b = max b a := by
  obtain h | rfl | h := lt_trichotomy a b <;> simp [min, max, *, not_lt_of_gt]

section
variable {p : ℕ} [NeZero p] [GF.OddPrime p]

theorem lgr_eq_one {a : GF p} : lgr a = 1 ↔ a ≠ 0 ∧ IsSquare a := by
  have : (-1 : GF p) ≠ 1 := fun e => GF.two_ne_zero' (p := p) (by linear_combination -e)
  by_cases h : a = 0 <;> simp [lgr, h]
  have := GF.pow_half a h; grind

theorem lgr_eq_quadraticChar (a : GF p) : lgr a = quadraticChar (GF p) a := by
  rw [quadraticChar_apply, quadraticCharFun]
  split_ifs with h s
  · simp [lgr, h]
  · exact lgr_eq_one.2 ⟨h, s⟩
  · have := mt lgr_eq_one.1 (by simp [s] : ¬(a ≠ 0 ∧ IsSquare a)); unfold lgr at *; grind

theorem lgr_eq_legendreSym (a : ℕ) : lgr (GF.ofNat p a) = legendreSym p a := by
  have e : GF.equivZMod (GF.ofNat p a) = ((a : ℤ) : ZMod p) := (GF.toZMod_ofNat a).trans (by simp)
  rw [lgr_eq_quadraticChar, legendreSym, ← e]
  have (x : GF p) : IsSquare (GF.equivZMod x) ↔ IsSquare x :=
    ⟨fun h => by simpa using h.map GF.equivZMod.symm, fun h => h.map _⟩
  simp [quadraticChar_apply, quadraticCharFun, this]

/-- The blinded test decides whether `val` is a quadratic residue, whatever the random value. -/
theorem is_quadratic_residue_iff {qr qnr : GF p} (h : lgr qr = 1) (h' : lgr qnr = -1) (val random) :
    is_quadratic_residue qr qnr val random ↔ lgr val = 1 := by
  have := GF.OddPrime.two_lt (p := p)
  have := Nat.mod_lt random (show 0 < p - 1 by omega)
  have r : GF.ofNat p (random % (p - 1) + 1) ≠ 0 := fun e => by
    have := congrArg GF.val e
    rw [GF.val_ofNat, Nat.mod_eq_of_lt (by omega), Rfc8032.val_eq_zero.2 rfl] at this; omega
  simp only [lgr_eq_quadraticChar] at *
  simp only [is_quadratic_residue, lgr_eq_quadraticChar]
  split_ifs <;> simp only [map_mul, quadraticChar_sq_one' r, h, h'] <;> simp

theorem withSymbol_iff {symbol random} {a : GF p} : withSymbol p symbol random = some a ↔
    ∃ i, IsLeast {i | legendreSym p (random i) = symbol} i ∧ GF.ofNat p (random i) = a := by
  simp [withSymbol, firstValue_filter, lgr_eq_legendreSym]

end

/-! ## Two peers -/

variable {G R : Type} {x : ℕ} (P : Profile x)

theorem seed_range (D : Group G) (h : 1 < D.p) (base) : 1 ≤ seed D P base ∧ seed D P base < D.p := by
  have := Nat.mod_lt (natOfBitsMsb (P.KDF (len D.p + 64) base P.hunting)) (show 0 < D.p - 1 by omega)
  unfold seed; omega

theorem PE_comm (D : Group G) (a b password) : PE D P a b password = PE D P b a password := by
  simp only [PE, base, min_max_comm a b]

/-- What counter `c` gives. -/
def attempt (D : Group G) (a b password : Bits) (c : ℕ) : Option G :=
  D.peck (seed D P (base P a b password (.ofNat 8 c))) (lsb (base P a b password (.ofNat 8 c)))

theorem findSome?_range' (f : ℕ → Option G) (n i) {X} : (List.range' i n).findSome? f = some X ↔
    ∃ c < i + n, IsLeast {c | i ≤ c ∧ f c ≠ none} c ∧ f c = some X := by
  induction n generalizing i with
  | zero => simpa using fun c a b => absurd b.1.1 (by omega)
  | succ n ih =>
    rw [List.range'_succ, List.findSome?_cons]
    cases e : f i with
    | some Y =>
      have : IsLeast {c | i ≤ c ∧ f c ≠ none} i := ⟨by simp [e], fun _ h => h.1⟩
      exact ⟨fun h => ⟨i, by omega, this, e.trans h⟩, fun ⟨c, _, a, b⟩ => by rwa [a.unique this, e] at b⟩
    | none =>
      have : {c | i + 1 ≤ c ∧ f c ≠ none} = {c | i ≤ c ∧ f c ≠ none} := by ext c; grind
      simp only [ih, this, add_right_comm, add_assoc]

theorem PE_iff (D : Group G) {a b password X} : PE D P a b password = some X ↔
    ∃ c ≤ 255, IsLeast {c | 1 ≤ c ∧ attempt P D a b password c ≠ none} c ∧ attempt P D a b password c = some X := by
  exact (findSome?_range' (attempt P D a b password) 255 1).trans (by simp only [Nat.lt_succ_iff])

theorem keep_iff {q} {draws : ℕ → Draw q} {d} :
    keep draws = some d ↔ ∃ i, IsLeast {i | 2 ≤ (draws i).scalar} i ∧ draws i = d.val := by
  simp only [keep, firstValue_eq_some, zero_le, true_and, ne_eq, Option.dite_none_right_eq_some, dite_eq_right_iff,
    reduceCtorEq, imp_false, not_not, Option.some.injEq, Subtype.ext_iff]
  exact exists_congr fun n => and_congr_right fun h => ⟨(·.2), fun e => ⟨h.1, e⟩⟩

theorem subkeys_append (D : Group G) (ss) : ((subkeys D P ss).1 ++ (subkeys D P ss).2).toList =
    P.KDF (len D.p * 2) (P.secret ss) P.derivation := by
  refine List.ext_getElem (by simp; omega) fun i h _ => ?_
  simp only [subkeys, Vector.getElem_toList, Vector.getElem_append, Vector.getElem_ofFn]
  split
  · rfl
  · congr 1; omega

section
variable [AddCommGroup G] (D : Group G)

/-- 2.1: the scalar operation iterates the element operation. -/
theorem scalar_op (Y : G) : 1 • Y = Y ∧ ∀ x > 1, x • Y = Y + (x - 1) • Y :=
  ⟨one_nsmul Y, fun x h => by rw [← succ_nsmul', Nat.sub_add_cancel h.le]⟩

theorem unmask {E : G} (h : D.q • E = 0) (d : Draw D.q) : -(d.mask • E) + d.scalar • E = d.private • E := by
  rw [Draw.scalar, ← nsmul_eq_mod_nsmul _ h, add_nsmul]; abel

theorem ss_commit {E : G} (h : D.q • E = 0) (d d' : Kept D.q) (ne : commit D E d' ≠ commit D E d)
    (valid : D.valid (commit D E d').Element = some (-(d'.val.mask • E))) :
    ss D E d (commit D E d') = (D.F ((d.val.private * d'.val.private) • E)).elim (throw .identity) pure := by
  have : d'.val.scalar < D.q := Nat.mod_lt _ (by have := d'.val.range; omega)
  have := d'.2
  rw [ss, if_no ne, if_no (by simp only [commit]; omega), valid]
  simp only [commit, unmask D h, smul_smul]

theorem exchange {E : G} (h : D.q • E = 0) (a b) (d d' : Kept D.q) (ne : commit D E d' ≠ commit D E d)
    (valid : ∀ d ∈ [d, d'], D.valid (commit D E d).Element = some (-(d.val.mask • E))) {s}
    (e : D.F ((d.val.private * d'.val.private) • E) = some s) :
    Exchange (peer D P a b E d) (peer D P b a E d') (subkeys D P s).2 (subkeys D P s).2 := by
  simp only [peer]; steps
  refine .both ?_
  simp only [ss_commit D h _ _ ne (valid _ (by simp)), ss_commit D h _ _ ne.symm (valid _ (by simp)),
    mul_comm d'.val.private, e]; steps
  refine .both ?_; steps
  exact .complete

end

/-! ## Coordinates -/

section
variable [AddCommGroup G] [Add R] [Neg R] [SMul ℕ R]

/-- `f` gives the elements of the group `G` in the form in which `D` computes with them. -/
structure Group.Coordinates (D : Group R) (f : G → R) : Prop where
  injective : f.Injective
  add : ∀ X Y, f (X + Y) = f X + f Y
  neg : ∀ X, f (-X) = -f X
  smul : ∀ (k : ℕ) X, f (k • X) = k • f X
  valid : ∀ m Y, D.valid m = some Y → ∃ X, f X = Y

noncomputable abbrev Group.pull (D : Group R) (f : G → R) : Group G :=
  {D with coordinates := fun X => D.coordinates (f X), valid := fun m => (D.valid m).bind (Function.partialInv f),
          peck := fun seed bit => (D.peck seed bit).bind (Function.partialInv f)}

/-- A peer that computes with coordinates behaves as one that computes in the group. -/
theorem peer_pull {D : Group R} {f : G → R} (c : D.Coordinates f) (a b E d) :
    peer D P a b (f E) d = peer (D.pull f) P a b E d := by
  have commit : commit D (f E) d = commit (D.pull f) E d := by simp only [commit, c.neg, c.smul]
  have ss (m) : ss D (f E) d m = ss (D.pull f) E d m := by
    simp only [ss, commit]
    cases e : D.valid m.Element with
    | none => rfl
    | some Y =>
      obtain ⟨X, rfl⟩ := c.valid _ _ e
      simp only [Option.bind_some, Function.partialInv_left c.injective, Group.F, c.add, c.smul]
  simp only [peer, commit, ss]; rfl

end

variable {p : ℕ} [NeZero p] [GF.OddPrime p]

section
variable (D : Domain (.prime p)) (h : D.h = 1)

omit [GF.OddPrime p] in
theorem ecc_valid_iff {m Y} : (ecc D h).valid m = some Y ↔
    ∃ x y : GF p, x ≠ 0 ∧ y ≠ 0 ∧ D.OnCurve (some (x, y)) ∧ m = [x.val, y.val] ∧ Y = some (x, y) := by
  constructor
  · intro e
    simp only [ecc] at e
    split at e <;> [skip; cases e]
    split at e <;> cases e
    obtain ⟨a, b, c⟩ := ‹_ ∧ _›
    have val {z} (h : z < p) : (GF.ofNat p z).val = z := Nat.mod_eq_of_lt h
    exact ⟨_, _, by rw [ne_eq, ← Rfc8032.val_eq_zero, val a.2]; omega,
      by rw [ne_eq, ← Rfc8032.val_eq_zero, val b.2]; omega, c, by rw [val a.2, val b.2], rfl⟩
  · rintro ⟨x, y, a, b, c, rfl, rfl⟩
    simp only [ecc, GF.ofNat_val]
    exact if_yes ⟨⟨Nat.pos_of_ne_zero (mt Rfc8032.val_eq_zero.1 a), x.val_lt⟩,
      ⟨Nat.pos_of_ne_zero (mt Rfc8032.val_eq_zero.1 b), y.val_lt⟩, c⟩ ..

theorem ecc_peck_iff {seed bit} {Y : Point (.prime p)} : (ecc D h).peck seed bit = some Y ↔
    ∃ y : GF p, y ≠ 0 ∧ D.OnCurve (some (.ofNat p seed, y)) ∧ y.val % 2 = bit ∧ Y = some (.ofNat p seed, y) := by
  change (Option.bind _ fun _ => Option.bind _ fun _ => Option.bind _ fun _ => some _ : Option (Point _)) = some Y ↔ _
  simp only [Option.bind_eq_some_iff, Option.some.injEq]
  constructor
  · rintro ⟨_, a, root, b, y, c, rfl⟩
    unfold guard at a
    split at a <;> [skip; cases a]
    have := Sp800186.sqrt_sound b
    have m := List.mem_of_find?_eq_some c
    have : y ^ 2 = cubic D.toCurve (.ofNat p seed) := by simp at m; grind
    exact ⟨y, by rintro rfl; exact (lgr_eq_one.1 ‹_›).1 (by rw [← this]; simp), this,
      by simpa using List.find?_some c, rfl⟩
  · rintro ⟨y, a, (b : y ^ 2 = cubic D.toCurve _), rfl, rfl⟩
    have s : IsSquare (cubic D.toCurve (.ofNat p seed)) := ⟨y, by rw [← b, sq]⟩
    obtain ⟨root, e⟩ := Option.ne_none_iff_exists'.1 (mt Sp800186.sqrt_eq_none_iff.1 (not_not.2 s))
    refine ⟨(), if_yes (lgr_eq_one.2 ⟨b ▸ pow_ne_zero _ a, s⟩) .., root, e, y, ?_, rfl⟩
    have := Rfc8032.val_neg_mod_two a
    obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 ((Sp800186.sqrt_sound e).trans b.symm)
    · simp
    · simp [show ¬(-y).val % 2 = y.val % 2 by omega]

theorem ecc_coordinates [D.Valid] : (ecc D h).Coordinates fun X : D.Point => (X.1 : Affine D.toCurve) where
  injective := Subtype.val_injective
  add := Curve.Point.val_add
  neg := Curve.Point.val_neg
  smul := Curve.Point.val_nsmul
  valid _ _ e := let ⟨_, _, _, _, c, _, e⟩ := (ecc_valid_iff D h).1 e; ⟨⟨_, c⟩, e.symm⟩

end

variable {q : ℕ} [NeZero q]

/-- For an odd prime `q` the valid numbers are the residues of order `q`. -/
theorem ffc_valid_iff (hq : q.Prime) (odd : q ≠ 2) {m} {X : GF p} :
    (ffc p q).valid m = some X ↔ orderOf X = q ∧ m = [X.val] := by
  have := Fact.mk hq
  have := GF.OddPrime.two_lt (p := p)
  have one : (1 : GF p).val = 1 := Nat.mod_eq_of_lt (show 1 < p by omega)
  constructor
  · intro e
    simp only [ffc] at e
    split at e <;> [skip; cases e]
    split at e <;> cases e
    obtain ⟨a, b⟩ := ‹_ ∧ _›
    have val {z} (h : z + 1 < p) : (GF.ofNat p z).val = z := Nat.mod_eq_of_lt (by omega)
    exact ⟨orderOf_eq_prime b fun e => by have := val a.2; rw [e, one] at this; omega, by rw [val a.2]⟩
  · rintro ⟨e, rfl⟩
    obtain ⟨a, b⟩ := orderOf_eq_prime_iff.1 e
    have : X.val ≠ 0 := fun e => by simp [Rfc8032.val_eq_zero.1 e, hq.ne_zero] at a
    have : X.val ≠ 1 := fun e => b (GF.ext (e.trans one.symm))
    have : X.val ≠ p - 1 := fun e => by
      have : X = -1 := GF.ext (by rw [GF.val_neg, one, Nat.mod_eq_of_lt (by omega), e])
      rw [this, (hq.odd_of_ne_two odd).neg_one_pow] at a
      exact b (this.trans a)
    have := X.val_lt
    simp only [ffc, GF.ofNat_val]
    exact if_yes ⟨by omega, a⟩ ..

theorem ffc_peck_iff (hq : q.Prime) (dvd : q ∣ p - 1) {seed bit} {X : GF p} :
    (ffc p q).peck seed bit = some X ↔ orderOf X = q ∧ X = GF.ofNat p seed ^ ((p - 1) / q) := by
  have := Fact.mk hq
  have := GF.OddPrime.two_lt (p := p)
  have one : (1 : GF p).val = 1 := Nat.mod_eq_of_lt (show 1 < p by omega)
  have pos : (p - 1) / q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) dvd) hq.pos).ne'
  change (some (GF.ofNat p seed ^ ((p - 1) / q))).filter (1 < ·.val) = some X ↔ _
  simp only [Option.filter_eq_some_iff, Option.some.injEq, decide_eq_true_eq, orderOf_eq_prime_iff]
  generalize GF.ofNat p seed = s
  have mul : (s ^ ((p - 1) / q)) ^ q = s ^ (p - 1) := by rw [← pow_mul, Nat.div_mul_cancel dvd]
  constructor
  · rintro ⟨rfl, a⟩
    exact ⟨⟨mul.trans <| Rfc8032.fermat (by rintro rfl; simp [pos, Rfc8032.val_eq_zero.2] at a),
      fun e => by simp [e, one] at a⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    have : (s ^ ((p - 1) / q)).val ≠ 0 := fun e => by
      simp [Rfc8032.val_eq_zero.1 e, hq.ne_zero] at a
    have : (s ^ ((p - 1) / q)).val ≠ 1 := fun e => b (GF.ext (e.trans one.symm))
    exact ⟨rfl, by omega⟩

theorem ffc_coordinates : (ffc p q).Coordinates fun X : Additive (GF p)ˣ => show Residue p from X.toMul.val where
  injective _ _ e := Additive.toMul.injective (Units.ext e)
  add _ _ := rfl
  neg X := Units.val_inv_eq_inv_val X.toMul
  smul k X := Units.val_pow_eq_pow_val X.toMul k
  valid m Y e := by
    simp only [ffc] at e
    split at e <;> [skip; cases e]
    split at e <;> cases e
    exact ⟨.ofMul (.ofPowEqOne _ q ‹_ ∧ _›.2 (NeZero.ne q)), rfl⟩

end Standards.Rfc7664Second
