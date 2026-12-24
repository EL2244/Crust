import Standards.Sp80056a
import Theorems.Rfc3526Second.Agree
import Theorems.Rfc7919Second.Agree
import Theorems.Sp80056aSecond

/-! The two texts of SP 800-56A define the same functions. The first text has no causes of errors, so results are
compared through `Except.toOption`. -/
namespace Standards.Sp80056aSecond.Agree
open Party Subcategory Sp80056c
set_option exponentiation.threshold 2040
variable {K : Fq} {L μ : ℕ}

/-! ## 3.2 and Appendix C -/

theorem len (x : ℕ) [NeZero x] : len x = Sp80056a.len x := len_eq_log2 (NeZero.ne x)

theorem T (n : ℕ) (X : Bits) : T n X = (Sp80056a.T n X).toList := by simp [T_eq, Sp80056a.T]

theorem clog2 (x : ℕ) : ceilLog 2 x = Sec1.clog2 x := by
  unfold Sec1.clog2; split
  · rw [ceilLog, if_yes ‹_›]
  · rw [← len_eq_log2 (by omega), Sp80056aSecond.len, Nat.sub_add_cancel (by omega)]

theorem half (x : ℕ) : ceilLog 4 x = ceilDiv (Sec1.clog2 x) 2 := clog2 x ▸ ceilLog_pow 2 x le_add_self

theorem byteLength (q : ℕ) : byteLength q = Sp80056a.byteLength q := by
  rw [Sp80056a.byteLength, ← clog2]; exact ceilLog_pow 8 q (by omega)

theorem integerToBytes (C n : ℕ) (h) : integerToBytes C n h = Sp80056a.integerToByteString C n h := by
  have (i J : ℕ) : Sp80056a.integerToByteString.for i J = .ofFn fun j => .ofFin (Fin.ofNat 256 (J / 256 ^ j.rev.val)) := by
    induction i generalizing J with
    | zero => rfl
    | succ i ih =>
      ext1 j hj
      simp only [Sp80056a.integerToByteString.for, ih, Vector.getElem_push, Vector.getElem_ofFn]
      split
      · simp [Nat.div_div_eq_div_mul, ← pow_succ', show i - j = i - (j + 1) + 1 by omega]
      · exact BitVec.eq_of_toNat_eq (by simp [show i - j = 0 by omega]; omega)
  exact (this n C).symm

theorem bitsToInteger {n : ℕ} (b : Vector Bool n) : bitsToInteger b = Sp80056a.bitStringToInteger b := by
  simp [Sp80056aSecond.bitsToInteger, Sp80056a.bitStringToInteger, between, List.ofFn_eq_map, Function.comp_def, add_comm 1]

theorem elementToInteger (α : K) : (elementToInteger α).val = Sp80056a.fieldElementToInteger α := by
  cases K
  exacts [rfl, (elementToInteger_binary α).trans (bitsToInteger _)]

theorem toList_integerToBytes {C n n' : ℕ} (e : n = n') (h h') :
    (Sp80056aSecond.integerToBytes C n h).toList = (Sp80056a.integerToByteString C n' h').toList := by
  subst e; rw [integerToBytes]

theorem elementToBytes (α : K) :
    (elementToBytes (Sp80056aSecond.elementToInteger α)).toList = (Sp80056a.fieldElementToByteString α).toList := by
  cases K
  · exact toList_integerToBytes (byteLength _) _ (Nat.lt_of_lt_of_le (Fin.isLt α) (Sec1.q_le (.prime _)))
  · refine bitsOfBytesMsb_inj ((elementToBytes_binary α).trans (.trans ?_ (bitsOfBytesMsb_bytesOfBitsMsb _).symm))
    refine .trans ?_ ((Vector.toList_cast ..).trans Vector.toList_append).symm
    simp [Sp80056a.byteLength, Sec1.clog2_two_pow]

/-! ## Appendix D and 5.5 -/

theorem curves : curves.map (fun (D, s) => (D, s.val)) = Sp80056a.table24 := rfl

theorem groups : ikeGroups.map (fun (G, s) => (G.id, s.val)) = Sp80056a.table25.map (fun (G, s) => (G.id, s)) ∧
    tlsGroups.map (fun (G, s) => (G.value, s.val)) = Sp80056a.table26.map fun (G, s) => (G.value, s) := ⟨rfl, rfl⟩

theorem safePrimes : safePrimes.map (fun (p, s) => (p, s.val)) = Sp80056a.safePrimes := by
  have a := congrArg (List.map (·.2.2.1)) Rfc3526Second.Agree.estimates
  have b := congrArg (List.map (·.2.2.1)) Rfc7919Second.Agree.groups
  simp only [Rfc3526Second.estimates, Rfc3526.estimates, Rfc7919Second.groups, Rfc7919.groups, List.map_cons, List.map_nil,
    List.cons.injEq, Rfc7919Second.Agree.numbers, Rfc7919Second.Agree.numbers'] at a b
  simp only [Sp80056aSecond.safePrimes, ikeGroups, tlsGroups, Sp80056a.safePrimes, Sp80056a.table25, Sp80056a.table26,
    List.map_cons, List.map_nil, List.map_append, a, b, upTo]

theorem supports (max : Strength) (s : ℕ) : Supports max s ↔ Sp80056a.supports max s := by simp [Supports, Sp80056a.supports]

/-- The generator is an element of `GF(p)` in the first text and a number in the second. -/
abbrev up (D : Sp80056a.FFC) : FFC := {p := D.p, q := D.q, g := D.g.val}

section
variable (D : Sp80056a.FFC)

theorem base : (ffc (up D)).base = D.g := GF.ofNat_val _

theorem safeStrength : (up D).safeStrength.map (·.val) = D.safeStrength := by
  have look : (Sp80056aSecond.safePrimes.lookup D.p).map (·.val) = Sp80056a.safePrimes.lookup D.p := by
    rw [← safePrimes]
    induction Sp80056aSecond.safePrimes with
    | nil => rfl
    | cons r l ih => rw [List.map_cons, List.lookup_cons, List.lookup_cons]; split <;> [rfl; exact ih]
  have odd : ∀ r ∈ Sp80056a.safePrimes, r.1 % 2 = 1 ∧ 2 < r.1 := by decide +kernel
  simp only [FFC.safeStrength, Sp80056a.FFC.safeStrength, apply_ite (Option.map _), look, Option.map_none]
  cases e : Sp80056a.safePrimes.lookup D.p with
  | none => simp
  | some s =>
    obtain ⟨r, hr, e⟩ := List.lookup_isSome_iff.1 (e ▸ rfl : (Sp80056a.safePrimes.lookup D.p).isSome)
    have := eq_of_beq e ▸ odd r hr
    have two : (2 : GF D.p).val = 2 := Nat.mod_eq_of_lt this.2
    exact if_congr (and_congr (by omega) ⟨fun h => GF.ext (h.trans two.symm), fun h => h ▸ two⟩) rfl rfl

theorem safe (p : ℕ) (h) : let S := up (.safe p h); S.p = p ∧ S.q = (p - 1) / 2 ∧ S.g = 2 :=
  ⟨rfl, rfl, Nat.mod_eq_of_lt h⟩

theorem sized : D.fips186Strength = if (Sp80056aSecond.len D.p, Sp80056aSecond.len D.q) ∈ FFC.sizes then some 112 else none := by
  simp only [Sp80056a.FFC.fips186Strength, FFC.sizes, len, Sp80056a.FB, Sp80056a.FC, List.find?_cons]
  by_cases a : Sp80056a.len D.p = 2048 <;> by_cases b : Sp80056a.len D.q = 224 <;> by_cases c : Sp80056a.len D.q = 256 <;>
    simp [a, b, c]

theorem strength : (up D).strength.map (·.val) = D.strength := by
  simp only [FFC.strength, Sp80056a.FFC.strength, ← safeStrength, sized]
  cases (up D).safeStrength <;> [split <;> rfl; rfl]

theorem listed : (ffc (up D)).Listed ↔ D.safeStrength.isSome := by simp [← safeStrength]

end

theorem eccStrength (D : Domain K) : (ECC.strength D).map (·.val) = Sp80056a.ECC.strength D := by
  have same {K'} (E : Domain K') :
      (ECC.numbers D == ECC.numbers E) = decide (Sp80056a.ECC.parameters E = Sp80056a.ECC.parameters D) := by
    have (F : Fq) : ECC.FR F = Sp80056a.FR F := by cases F <;> rfl
    rw [Bool.eq_iff_iff]
    simp only [ECC.numbers, Sp80056a.ECC.parameters, this, beq_iff_eq, Prod.mk.injEq, List.cons.injEq,
      decide_eq_true_eq, and_true]
    constructor <;> simp +contextual
  rw [ECC.strength, Sp80056a.ECC.strength, ← curves]
  induction Sp80056aSecond.curves with
  | nil => rfl
  | cons r l ih =>
    simp only [List.map_cons, List.lookup_cons, List.find?_cons, same]
    cases decide (Sp80056a.ECC.parameters r.1.2 = Sp80056a.ECC.parameters D) <;> [exact ih; rfl]

/-! ## 5.6 Key pairs -/

theorem choices (D : Sp80056a.FFC) (N s : ℕ) :
    ((up D).SafeChoice N s ↔ D.safeInputs N s) ∧ ((up D).SizedChoice N s ↔ D.fips186Inputs N s) := by
  rw [FFC.SafeChoice, safeStrength]
  simp [FFC.SizedChoice, Sp80056a.FFC.safeInputs, Sp80056a.FFC.fips186Inputs, sized, ← len]

theorem admits (D : Sp80056a.FFC) (N s : ℕ) :
    (up D).Admits N s ↔ ¬D.strength ≠ some s ∧ ¬(N < 2 * s ∨ N > Sp80056a.len D.q) := by
  rw [FFC.Admits, strength]; simp [len]

theorem ffcExtraBits (D : Sp80056a.FFC) (N s : ℕ) (draw) :
    ((up D).extraBits N s draw).toOption = (D.extraRandomBits N s draw).map fun k => (k.x.val, k.y) := by
  unfold FFC.extraBits Sp80056a.FFC.extraRandomBits
  split
  · obtain ⟨a, b⟩ := (admits D N s).1 ‹_›
    rw [dif_no a, dif_no b]
    cases draw
    · rfl
    · simp only [Setting.extraBits, Setting.pair, GF.ofNat_val, bitsToInteger]; rfl
  · rw [admits] at *
    split_ifs <;> first | rfl | tauto

/-- A point as a public key, which the first text refuses if it is the identity. -/
def affine (r : Except Error (ℕ × Point K)) : Option (ℕ × K × K) := r.toOption.bind fun (d, Q) => Q.map (d, ·)

/-- The same bits, with the length computed in the other way. -/
def same {n n' : ℕ} (e : n = n') (d : Draw n) : Sp80056a.Returned n' := d.map (·.cast e)

theorem toInteger_cast {n n' : ℕ} (e : n = n') (b : Vector Bool n) :
    Sp80056a.bitStringToInteger (b.cast e) = Sp80056aSecond.bitsToInteger b := by subst e; exact (bitsToInteger b).symm

theorem eccExtraBits (D : Domain K) (s : ℕ) (draw) : affine (ECC.extraBits D s draw) =
    (Sp80056a.ECC.extraRandomBits D s (same (by rw [len]) draw)).map fun k => (k.d.val, k.Q) := by
  unfold ECC.extraBits Sp80056a.ECC.extraRandomBits
  simp only [eccStrength]
  split
  · rw [dif_no (by simp [*]), if_no (by simp [*])]
    cases draw
    · rfl
    · rw [Setting.extraBits_some, (ecc D).M_len]
      simp only [Setting.pair, affine, Except.toOption, same, Option.map_some, Option.bind_some, bind, toInteger_cast]
      exact (Option.map_bind.trans (by rw [Option.map_eq_bind]; rfl)).symm
  · split_ifs <;> rfl

/-- A loop that skips the draws on which `f` has no value. -/
theorem loop {α β γ : Type} {f : ℕ → Option α} {F : ℕ → IfEnds β} {g : α → γ} {g' : β → γ}
    (step : ∀ i, (F i).map g' = match f i with | some a => some (g a) | none => (F (i + 1)).map g')
    (ends : ∀ i b, F i = some b → ∃ j ≥ i, (f j).isSome) (i : ℕ) : (firstValue f i).map g = (F i).map g' := by
  have main (i a) (h : firstValue f i = some a) : (F i).map g' = some (g a) :=
    firstValue.partial_correctness f (fun i a => (F i).map g' = some (g a))
      (fun _ ih i a h => by rw [step]; split at h <;> [(cases h; simp [*]); (rw [‹f i = none›]; exact ih _ _ h)]) i a h
  cases e : firstValue f i with
  | some a => exact (main i a e).symm
  | none =>
    cases e' : F i with
    | none => rfl
    | some b =>
      have ex := ends i b e'
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (Nat.find_spec ex).2
      rw [firstValue_eq_some.2 ⟨_, (Nat.find_spec ex).1, ha, fun k a b => by simpa [a] using Nat.find_min ex b⟩] at e
      cases e

theorem ffcCandidates (D : Sp80056a.FFC) (N s : ℕ) (draws) : ((up D).candidates N s draws).map (·.toOption) =
    (D.testingCandidates N s draws).map (·.map fun k => (k.x.val, k.y)) := by
  unfold FFC.candidates Sp80056a.FFC.testingCandidates
  split
  · obtain ⟨a, b⟩ := (admits D N s).1 ‹_›
    have two := Sp80056a.FFC.two_le_M a b
    have test (c) : c + 1 < (ffc (up D)).M N ↔ ¬c > min (2 ^ N) D.q - 2 := by simp only [Setting.M]; omega
    rw [dif_no a, dif_no b]
    refine loop (fun i => ?_) (Sp80056a.FFC.testingCandidates.loop.partial_correctness D N two draws _ fun F ih i r h => ?_) 0
    · rw [Sp80056a.FFC.testingCandidates.loop]
      cases draws i
      · rfl
      · simp only [test, bitsToInteger, Setting.pair, GF.ofNat_val]; split <;> simp [*, Except.toOption]
    · split at h
      · exact ⟨i, le_rfl, by simp [*]⟩
      · dsimp only at h
        split at h
        · exact (ih _ _ h).imp fun _ h => ⟨by omega, h.2⟩
        · exact ⟨i, le_rfl, by simp only [*, bitsToInteger]; simp⟩
  · rw [admits] at *
    split_ifs <;> first | rfl | tauto

theorem eccCandidates (D : Domain K) (s : ℕ) (draws) : (ECC.candidates D s draws).map affine =
    (Sp80056a.ECC.testingCandidates D s fun i => same (len _) (draws i)).map (·.map fun k => (k.d.val, k.Q)) := by
  unfold ECC.candidates Sp80056a.ECC.testingCandidates
  simp only [eccStrength]
  split
  · have a : ¬Sp80056a.ECC.strength D = none := by simp [*]
    have two := Sp80056a.ECC.two_le_n a
    have test (c) : c + 1 < (ecc D).M (Sp80056aSecond.len D.n) ↔ ¬c > D.n - 2 := by rw [(ecc D).M_len]; dsimp only; omega
    rw [dif_no a, if_no (by simp [*])]
    refine loop (fun i => ?_) (Sp80056a.ECC.testingCandidates.loop.partial_correctness D two _ _ fun F ih i r h => ?_) 0
    · rw [Sp80056a.ECC.testingCandidates.loop]
      cases draws i
      · rfl
      · simp only [test, same, Option.map_some, toInteger_cast, Setting.pair]
        split <;> simp [*, Except.toOption, affine, Function.comp_def]
    · cases e : draws i
      · exact ⟨i, le_rfl, by simp [*]⟩
      · simp only [e, same, Option.map_some, toInteger_cast] at h
        split at h
        · exact (ih _ _ h).imp fun _ h => ⟨by omega, h.2⟩
        · exact ⟨i, le_rfl, by simp only [*]; simp⟩
  · split_ifs <;> rfl

theorem validPrivate (D : Sp80056a.FFC) (E : Domain K) (N x : ℕ) :
    ((ffc (up D)).ValidPrivate N x ↔ D.safePrivateKey N x) ∧
    ((ffc (up D)).ValidPrivate (Sp80056aSecond.len D.q) x ↔ D.fips186PrivateKey x) ∧
    ((ecc E).ValidPrivate (Sp80056aSecond.len E.n) x ↔ Sp80056a.ECC.privateKey E x) := by
  have := (ffc (up D)).M_len
  have := (ecc E).M_len
  simp only [Setting.ValidPrivate, Sp80056a.FFC.safePrivateKey, Sp80056a.FFC.fips186PrivateKey, Sp80056a.ECC.privateKey,
    decide_eq_true_eq, Setting.M] at *
  omega

theorem ffcConsistent (D : Sp80056a.FFC) (P : Pair (ffc (up D))) : P.Consistent ↔ D.consistent P.secret P.key.val := by
  simp only [Pair.Consistent, GF.ofNat_val, Sp80056a.FFC.consistent, decide_eq_true_eq]
  exact ⟨congrArg _, GF.ext⟩

theorem eccConsistent (D : Domain K) (P : Pair (ecc D)) :
    P.Consistent ↔ Sp80056a.ECC.consistent D P.secret (Point.val (some P.key)) := by
  simp only [Pair.Consistent, Sp80056a.ECC.consistent, decide_eq_true_eq, Point.val_injective.eq_iff]

theorem toOption_eq {α : Type} {x : Except Error α} {y : Option α} (h : ∀ a, x = .ok a ↔ y = some a) : x.toOption = y := by
  cases x with
  | ok a => exact ((h a).1 rfl).symm
  | error => exact (Option.eq_none_iff_forall_ne_some.2 fun a e => nomatch (h a).2 e).symm

theorem ffcPartial (D : Sp80056a.FFC) (y : ℕ) (h h') : ((up D).partialValidation h y).toOption = D.partialValidation y h' :=
  toOption_eq fun z => by
    have := z.val_lt
    refine (FFC.partialValidation_iff h).trans ?_
    simp only [Sp80056a.FFC.partialValidation, guard, bind, Option.bind_eq_some_iff, pure, failure,
      Option.ite_none_right_eq_some, Option.some.injEq, and_true, exists_const, Nat.cast_inj]
    exact ⟨fun ⟨e, _⟩ => ⟨by omega, e ▸ GF.ofNat_val z⟩,
      fun ⟨_, e⟩ => ⟨by rw [← e, GF.val_ofNat, Nat.mod_eq_of_lt (by omega)], by omega⟩⟩

theorem ffcFull (D : Sp80056a.FFC) (y : ℕ) : ((up D).fullValidation y).toOption = D.fullValidation y :=
  toOption_eq fun z => by
    have := z.val_lt
    rw [FFC.fullValidation, Setting.validate_full, FFC.read_eq_some]
    simp only [Sp80056a.FFC.fullValidation, guard, bind, Option.bind_eq_some_iff, pure, failure,
      Option.ite_none_right_eq_some, Option.some.injEq, and_true, exists_const, Nat.cast_inj]
    exact ⟨fun ⟨⟨e, _⟩, h⟩ => by rw [e, GF.ofNat_val]; exact ⟨by omega, h.symm, rfl⟩,
      fun ⟨_, h, e⟩ => ⟨⟨by rw [← e, GF.val_ofNat, Nat.mod_eq_of_lt (by omega)], by omega⟩, e ▸ h.symm⟩⟩

/-- A number as a coordinate. Over a binary field these are its binary digits, at least `m` of them. -/
def coordinate : (K : Fq) → ℕ → ECC.Coordinate K
  | Fq.prime _, x => x
  | .binary m .., x => bitsMsb (.ofNat (max m (Sp80056aSecond.len x)) x)

def candidate (Q : Option (ℕ × ℕ)) : Option (ECC.Coordinate K × ECC.Coordinate K) :=
  Q.map fun (x, y) => (coordinate K x, coordinate K y)

theorem coordinate? (K : Fq) (x : ℕ) : ECC.coordinate? K (coordinate K x) = K.ofNat? x := by
  cases K with
  | prime => rfl
  | binary m =>
    refine Option.ext fun α => ECC.coordinate?_binary.trans (Iff.trans ?_ Fq.ofNat?_eq_some.symm)
    have lt := len_le_iff.1 (le_max_right m (Sp80056aSecond.len x))
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := congrArg natOfBitsMsb e
      rw [coordinate, ← bitsToInteger_eq, ← bitsToInteger_eq, bitsToInteger_bitsMsb, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt lt] at this
      exact this.trans (bitsToInteger_bitsMsb α)
    · rw [coordinate, max_eq_left (len_le_iff.2 (e ▸ BitVec.isLt α)), e]
      exact congrArg (bitsMsb · |>.toList) ((BitVec.ofNat_toNat ..).trans (BitVec.setWidth_eq α))

theorem read (D : Domain K) (Q) : (ecc D).read (candidate Q) = Sp80056a.ECC.partialValidation D Q := by
  rcases Q with _ | ⟨x, y⟩
  · rfl
  · simp only [candidate, Sp80056a.ECC.partialValidation, Option.map_some, bind, Option.bind_some, coordinate?, guard]
    congr; funext; congr; funext; split <;> rfl

theorem eccPartial (D : Domain K) (Q) :
    (ECC.partialValidation D (candidate Q)).toOption = Sp80056a.ECC.partialValidation D Q :=
  toOption_eq fun _ => Setting.validate_part.trans (by rw [read])

theorem eccFull (D : Domain K) (Q) : (ECC.fullValidation D (candidate Q)).toOption = Sp80056a.ECC.fullValidation D Q :=
  toOption_eq fun _ => Setting.validate_full.trans <| by
    rw [read]
    simp only [Sp80056a.ECC.partialValidation, Sp80056a.ECC.fullValidation, guard, bind, Option.bind_eq_some_iff, pure, failure,
      Option.ite_none_right_eq_some, Option.some.injEq, and_true, exists_const]
    exact ⟨fun ⟨⟨a, b, c, d, e, f, g, h⟩, i⟩ => ⟨a, b, c, d, e, f, g, h ▸ i, h⟩,
      fun ⟨a, b, c, d, e, f, g, i, h⟩ => ⟨⟨a, b, c, d, e, f, g, h⟩, h ▸ i⟩⟩

def ffcMethod {D : Sp80056a.FFC} : D.Method → {v // (ffc (up D)).Suffices v}
  | .partially h => ⟨.part, fun _ => (listed D).2 h⟩
  | .fully => ⟨.full, nofun⟩

def eccMethod {D : Domain K} : Sp80056a.ECC.Method D → {v // (ecc D).Suffices v}
  | .partially h => ⟨.part, fun _ => by simpa [← eccStrength] using h⟩
  | .fully => ⟨.full, nofun⟩

theorem methods (D : Sp80056a.FFC) (E : Domain K) :
    Function.Surjective (ffcMethod (D := D)) ∧ Function.Surjective (eccMethod (D := E)) :=
  ⟨fun | ⟨.full, _⟩ => ⟨.fully, rfl⟩ | ⟨.part, h⟩ => ⟨.partially ((listed D).1 (h rfl)), rfl⟩,
   fun | ⟨.full, _⟩ => ⟨.fully, rfl⟩ | ⟨.part, h⟩ => ⟨.partially (by simpa [← eccStrength] using h rfl), rfl⟩⟩

theorem ffcValidate {D : Sp80056a.FFC} (m : D.Method) (y : ℕ) :
    ((ffc (up D)).validate (ffcMethod m) y).toOption = m.validate y := by
  cases m
  exacts [ffcPartial D y ((listed D).2 ‹_›) ‹_›, ffcFull D y]

theorem eccValidate {D : Domain K} (m : Sp80056a.ECC.Method D) (Q) :
    ((ecc D).validate (eccMethod m) (candidate Q)).toOption = m.validate Q := by
  cases m
  exacts [eccPartial D Q, eccFull D Q]

/-! ## 5.7 Primitives -/

/-- A shared secret as a list, since the two texts compute its length in different ways. -/
def list {S : Setting} (Z : Except Error S.Secret) : Option Bytes := Z.toOption.map (·.toList)

theorem byteString (D : Sp80056a.FFC) (z : GF D.p) :
    (Sp80056aSecond.elementToBytes (size := D.p) z).toList = (D.byteString z).toList := toList_integerToBytes (byteLength _) ..

theorem ffcSecret (D : Sp80056a.FFC) (z : GF D.p) : list ((ffc (up D)).secret z) =
    (if z.val ≤ 1 ∨ z.val = D.p - 1 then none else some (D.byteString z)).map (·.toList) := by
  rw [FFC.secret_eq, FFC.output]
  split
  exacts [rfl, congrArg some (byteString D z)]

theorem eccSecret (D : Domain K) (P : Point K) : list ((ecc D).secret P) =
    (P >>= fun (x, _) => pure (Sp80056a.fieldElementToByteString x)).map (·.toList) := by
  cases P
  exacts [rfl, congrArg some (elementToBytes _)]

theorem ffcDH (D : Sp80056a.FFC) (x y) : list ((ffc (up D)).DH x.val y) = (D.DH x y).map (·.toList) := by
  rw [Setting.DH, ffcSecret, one_mul]; rfl

theorem eccCDH (D : Domain K) (d Q) : list ((ecc D).DH d.val Q) = (Sp80056a.ECC.CDH D d Q).map (·.toList) := eccSecret ..

theorem associate (S : Setting) (Q) : S.associate Q =
    (S.coordinates Q).1 % 2 ^ ceilDiv (Sec1.clog2 S.order) 2 + 2 ^ ceilDiv (Sec1.clog2 S.order) 2 := by rw [← half]; rfl

theorem ffcMQV (D : Sp80056a.FFC) (x y r t t') :
    list ((ffc (up D)).MQV x.val y ⟨r.val, t⟩ t') = (D.MQV x y r t t').map (·.toList) := by
  simp only [Setting.MQV, ffcSecret, one_mul, Setting.implicitKey, Setting.implicitSecret, associate]; rfl

theorem avf (D : Domain K) (Q) : (ecc D).associate Q = Sp80056a.ECC.avf D Q := by
  simp only [associate, Sp80056a.ECC.avf, ← elementToInteger]

theorem eccMQV (D : Domain K) (s Q e R R') :
    list ((ecc D).MQV s.val Q ⟨e.val, R⟩ R') = (Sp80056a.ECC.MQV D s Q e R R').map (·.toList) := by
  simp only [Setting.MQV, eccSecret, Setting.implicitKey, Setting.implicitSecret, avf]; rfl

/-! ## 5.8 Key derivation -/

theorem oneStep (A : Auxiliary L) (info Z E) : oneStep A info Z E = Sp80056a.oneStep A (info E) Z := rfl

theorem twoStep (X o) {mode : Mode} (salt) (IV : mode.IV) (info h Z E) :
    twoStep (L := L) X o salt IV info h Z E = Sp80056a.twoStep X o ⟨L, IV, info E, h⟩ salt Z := rfl

def counted (x : Sp80056a.Counted) : Item := .counted x.w x.Data x.fits

def item : Sp80056a.Item → Item
  | .fixed x => .fixed x
  | .counted x => counted x

def subfields (c : Sp80056a.Concatenation) : Subfields (List Item) :=
  ⟨c.AlgorithmID.map item, c.PartyUInfo.map item, c.PartyVInfo.map item, c.SuppPubInfo.map counted, c.SuppPrivInfo.map counted⟩

theorem bits_item (x : Sp80056a.Item) : (item x).bits = x.bits := by cases x <;> rfl

theorem concatenation (c : Sp80056a.Concatenation) : concatenation (subfields c) = c.FixedInfo := by
  simp only [concatenation_eq, subfields, concat, Option.elim, List.flatMap_map, bits_item]; rfl

/-- The first text has the requirements on the form in its types. -/
theorem conforms (c : Sp80056a.Concatenation) (ID : Party → Sp80056a.Item) (N : Party → Option Sp80056a.Item) :
    Conforms (subfields c) (fun P => (ID P :: (N P).toList).map item) ↔ c.includes (ID U) (ID V) (N U) (N V) := by
  have := c.required
  have inj : Function.Injective item := by rintro (_ | ⟨_, _, _⟩) (_ | ⟨_, _, _⟩) <;> simp [item, counted]
  have info (P) : (subfields c).info P = (match P with | U => c.PartyUInfo | V => c.PartyVInfo).map item := by cases P <;> rfl
  simp only [Conforms, info, List.map_subset_iff _ inj, Sp80056a.Concatenation.includes, decide_eq_true_eq]
  simp only [subfields, concat, List.flatMap_map, bits_item]
  refine ⟨fun h => ⟨(h.2.1 U).2, (h.2.1 V).2⟩, fun h => ⟨this _ (by simp), fun P => ?_, by simp [counted, Item.format]⟩⟩
  cases P
  exacts [⟨this _ (by simp), h.1⟩, ⟨this _ (by simp), h.2⟩]

theorem asn1 (F : Subfields X690.Value) :
    asn1 F = Sp80056a.ASN1.FixedInfo F.AlgorithmID F.PartyUInfo F.PartyVInfo F.SuppPubInfo F.SuppPrivInfo := rfl

/-! ## 5.2 and 5.9 Key confirmation -/

/-- `M` computes what `M'` does with keys of `μ` bits, and refuses the data that `M'` does not take. -/
structure Same (M : MAC) (M' : Sp80056a.MACAlgorithm μ) : Prop where
  bits : M.MacOutputBits = M'.MacOutputBits
  run : ∀ (K : Vector Bool μ) X h, (M.run K X).map (·.toList) = some (M'.MAC K X h).toList
  takes : ∀ (K : Vector Bool μ) X, (M.run K X).isSome → ∀ m ∈ M'.limit, X.length ≤ m
  supports : ∀ s, Supports M.max s ∧ M.keyLength s μ ↔ M'.supports s

theorem HMAC (hash : ApprovedHash) (h) : Same (HMAC hash) (Sp80056a.HMAC hash μ h) where
  bits := rfl
  run K X hX := by
    have := hash.room
    have := Nat.pow_le_pow_right (n := 2) two_pos hash.sizes.2.2.1
    have := hX _ rfl
    exact congrArg _ (dif_yes (by simp; omega) ..)
  takes K X hX m e := by
    cases e
    simp [Sp80056aSecond.HMAC] at hX; omega
  supports s := by simp [Sp80056aSecond.HMAC, Sp80056a.HMAC, Supports, Sp80056a.supports, upTo, h]; omega

theorem KMAC (v n S h h') : Same (KMAC v n S h) (Sp80056a.KMAC v μ n S h') where
  bits := rfl
  run K X _ := congrArg _ (dif_yes (by simp; omega) ..)
  takes _ _ _ := nofun
  supports s := by cases v <;> simp [Sp80056aSecond.KMAC, Sp80056a.KMAC, Supports, Sp80056a.supports, upTo, h'] <;> omega

theorem CMAC {n} (AES h) : Same (CMAC (n := n) AES h) (Sp80056a.CMAC AES) where
  bits := rfl
  run K X _ := by
    have : first (8 * n) K.toList = K := Vector.toList_inj.1 (by simp)
    simp [Sp80056aSecond.CMAC, Sp80056a.CMAC, this]
  takes _ _ _ := nofun
  supports s := by simp [Sp80056aSecond.CMAC, Sp80056a.CMAC, Supports, Sp80056a.supports, upTo]

theorem AES_CMAC : Same Sp80056aSecond.AES_128_CMAC Sp80056a.AES_128_CMAC ∧ Same Sp80056aSecond.AES_192_CMAC Sp80056a.AES_192_CMAC ∧
    Same Sp80056aSecond.AES_256_CMAC Sp80056a.AES_256_CMAC := ⟨CMAC .., CMAC .., CMAC ..⟩

theorem Same.tag {M} {M' : Sp80056a.MACAlgorithm μ} (s : Same M M') {t X} (K : Vector Bool μ) (h : M'.Admits t X) :
    M.tag t K X = some (Sp80056a.MacTag M' t K X h).toList := by
  have := congrArg (Option.map (Sp80056aSecond.T t)) (s.run K X h.2.2)
  rwa [Option.map_map, Option.map_some, T] at this

theorem Same.verifies {M} {M' : Sp80056a.MACAlgorithm μ} (s : Same M M') {t X Y} (K : Vector Bool μ) (h : M'.Admits t X) :
    M.Verifies t K X Y ↔ Sp80056a.verifyMacTag M' t K X Y h := by simp [MAC.Verifies, s.tag K h, Sp80056a.verifyMacTag]

theorem Same.approved {C : Confirmation} {M' : Sp80056a.MACAlgorithm C.μ} (s : Same C.mac M')
    (h : ∀ s, M'.supports s → s ≤ C.μ) (t) :
    C.Approved t ↔ M'.selectable t ∧ 64 ≤ C.MacTagBits ∧ C.MacTagBits ≤ M'.MacOutputBits := by
  have := s.supports
  simp only [Confirmation.Approved, Sp80056a.MACAlgorithm.selectable, decide_eq_true_eq, s.bits, Supports] at *
  grind

def party : Party → Sp80056a.Party
  | U => .U
  | V => .V

def subcategory : Subcategory → Sp80056a.Subcategory
  | .C2e2s => .C2e2s | .C2e0s => .C2e0s | .C1e2s => .C1e2s | .C1e1s => .C1e1s | .C0e2s => .C0e2s

theorem roles (c : Subcategory) (P : Party) :
    c.ephemeral P = (subcategory c).ephemeral (party P) ∧ c.static P = (subcategory c).static (party P) ∧
    ((Direction.from P).Allowed c ↔ (subcategory c).unilateral (party P)) ∧
    (Direction.both.Allowed c ↔ (subcategory c).bilateral) ∧
    givesNonce c (.from P.other) P = (subcategory c).nonce (party P) := by
  unfold Direction.Allowed
  cases c <;> cases P <;> decide

theorem parse (C : Confirmation) (X : Vector Bool (C.μ + L)) : (C.MacKey X, C.KeyData X) = Sp80056a.parse X := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [Confirmation.MacKey, Confirmation.KeyData, Sp80056a.parse, MSB, LSB, first]

section
variable {C : Confirmation} {M' : Sp80056a.MACAlgorithm C.μ} (s : Same C.mac M') (d : Direction)
  (X : Vector Bool (C.μ + L)) (E : Party → Bits) (P : Party)
include s

theorem provide (h) : C.MacTag d X E P = some (Sp80056a.provide M' C.MacTagBits X (MacData d C.ID E C.Text P) h).toList := by
  rw [Sp80056a.provide, ← parse]; exact s.tag _ h

theorem receive (tag) (hP : d.provides P.other) (h) : (C.accept d X E P fun _ => tag).toOption =
    Sp80056a.receive M' C.MacTagBits X (MacData d C.ID E C.Text P.other) tag h :=
  toOption_eq fun _ => by
    rw [accept_eq_ok, Sp80056a.receive, ← parse, eq_comm]
    simp [s.verifies _ h, hP, and_comm]

end

theorem strings : message_string (.from U) U = bits Sp80056a.KC_1_U ∧ message_string (.from V) V = bits Sp80056a.KC_1_V ∧
    message_string .both U = bits Sp80056a.KC_2_U ∧ message_string .both V = bits Sp80056a.KC_2_V := by decide +kernel

theorem macData {d P} {m : Vector Byte 6} (h : message_string d P = bits m) (ID E Text) :
    MacData d ID E Text P = Sp80056a.MacData m (ID P) (ID P.other) (E P) (E P.other) (Text P) := by rw [MacData_eq, h]; rfl

theorem ephemPubKey (D : Sp80056a.FFC) (E : Domain K) (t Q) :
    (ffc (up D)).EphemPubKey t = bits (D.EphemPubKey t) ∧ (ecc E).EphemPubKey Q = bits (Sp80056a.ECC.EphemPubKey Q) := by
  rw [EphemPubKey_ffc, EphemPubKey_ecc, byteString, elementToBytes, elementToBytes]
  simp [Sp80056a.FFC.EphemPubKey, Sp80056a.ECC.EphemPubKey, bitsOfBytesMsb]

open Sp80056a in
/-- The formats of section 6, with the ephemeral data that `data` lists. -/
theorem formats (ID : Party → Bits) (T : Party → Bytes) (u v : Bytes) (m n : Bits) :
    let F d P (U V : Bits) := Sp80056aSecond.MacData d ID (fun | .U => U | .V => V) T P
    (F (.from U) U (bits u) (bits v) = C2e2s.unilateralU (ID U) (ID V) u v (T U) ∧
      F (.from V) V (bits u) (bits v) = C2e2s.unilateralV (ID U) (ID V) u v (T V) ∧
      F .both V (bits u) (bits v) = C2e2s.bilateralV (ID U) (ID V) u v (T V) ∧
      F .both U (bits u) (bits v) = C2e2s.bilateralU (ID U) (ID V) u v (T U)) ∧
    (F (.from U) U (bits u) n = C1e2s.unilateralU (ID U) (ID V) u n (T U) ∧
      F (.from V) V (bits u) [] = C1e2s.unilateralV (ID U) (ID V) u (T V) ∧
      F .both V (bits u) n = C1e2s.bilateralV (ID U) (ID V) u n (T V) ∧
      F .both U (bits u) n = C1e2s.bilateralU (ID U) (ID V) u n (T U)) ∧
    F (.from V) V (bits u) [] = C1e1s.unilateralV (ID U) (ID V) u (T V) ∧
    F (.from U) U m n = C0e2s.unilateralU (ID U) (ID V) m n (T U) ∧
      F (.from V) V m [] = C0e2s.unilateralV (ID U) (ID V) m (T V) ∧
      F .both V m n = C0e2s.bilateralV (ID U) (ID V) m n (T V) ∧
      F .both U m n = C0e2s.bilateralU (ID U) (ID V) m n (T U) := by
  simp only [MacData_eq, strings]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

end Standards.Sp80056aSecond.Agree
