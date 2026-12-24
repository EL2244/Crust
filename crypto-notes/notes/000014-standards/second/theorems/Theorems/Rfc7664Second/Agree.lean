import Theorems.Rfc7664
import Theorems.Rfc7664Second.Mathematics

/-! The two texts of RFC 7664 agree. Names without a prefix are those of the second text. -/
namespace Standards.Rfc7664Second
open Rfc9382Second Rfc9382Second.Process
open Rfc7664 (First Functions Encodings FFCDomain Range)

variable {G : Type} {Γ : Rfc7664.Group} {x : ℕ} (P : Profile x)

abbrev Profile.functions : Functions := ⟨x, P.H, fun n k label => P.KDF n k (string label)⟩

abbrev Profile.encodings (list : Γ.Numbers → List ℕ) : Encodings Γ := ⟨P.secret, P.scalar, fun X => P.element (list X)⟩

abbrev Commit.of (list : Γ.Numbers → List ℕ) (c : Rfc7664.Commit Γ) : Commit := ⟨c.scalar, list c.Element⟩

/-- `ι` carries the elements of `D` to those of `Γ`, and `list` writes what is sent as a list. -/
structure Group.Matches [Add G] [Neg G] [SMul ℕ G] (D : Group G) (Γ : Rfc7664.Group) (ι : G → Γ.Element)
    (list : Γ.Numbers → List ℕ) : Prop where
  p : D.p = Γ.p ∧ D.p ≠ 0
  q : D.q = Γ.q
  add : ∀ X Y, ι (X + Y) = Γ.element_op (ι X) (ι Y)
  neg : ∀ X, ι (-X) = Γ.inverse (ι X)
  smul : ∀ (k : ℕ) X, ι (k • X) = Γ.scalar_op k (ι X)
  F : ∀ X, D.F X = Γ.F (ι X)
  injective : list.Injective
  coordinates : ∀ X, D.coordinates X = list (Γ.numbers (ι X))
  valid : ∀ n, (D.valid (list n)).map ι = Γ.validate n

namespace Agree

theorem len {p : ℕ} (h : p ≠ 0) : len p = Rfc7664.len p := (if_no h ..).symm

theorem len_differs : Rfc7664Second.len 0 = 1 ∧ Rfc7664.len 0 = 0 := ⟨rfl, rfl⟩

theorem lsb (a : Bits) : lsb a = (Rfc7664.lsbBits a).toNat := by
  unfold Rfc7664Second.lsb Rfc7664.lsbBits Rfc7664.lsb
  obtain e | e := Nat.mod_two_eq_zero_or_one (natOfBitsMsb a) <;> simp [e]

theorem min_max (a b : Bits) : min a b = Rfc7664.min a b ∧ max a b = Rfc7664.max a b := by
  obtain h | rfl | h := lt_trichotomy a b <;>
    simp [Rfc7664Second.min, Rfc7664Second.max, Rfc7664.min, Rfc7664.max, *, not_lt_of_gt, ne_of_lt, ne_of_gt]

theorem firstValue {α : Type} {f : ℕ → Option α} {i a} : firstValue f i = some a ↔ First f i a :=
  ⟨firstValue.partial_correctness f (First f) (fun _ ih i a e => First.step.2 (by split at e <;> simp_all)) i a,
    First.found fun i => by rw [Rfc9382Second.firstValue]; cases f i <;> rfl⟩

private theorem map {α β : Type} {f : ℕ → Option α} {g : α → β} {i b} :
    First (fun c => (f c).map g) i b ↔ ∃ a, First f i a ∧ g a = b := by
  simp only [First, Option.map_eq_some_iff, Option.map_eq_none_iff]; grind

/-- A search among values with the period 256. -/
private theorem periodic {f : ℕ → Option G} (h : ∀ c, f (c + 256) = f c) {X} :
    First f 1 X ↔ ((List.range' 1 255).findSome? f).or (f 256) = some X := by
  have : (List.range' 1 (255 + 1)).findSome? f = ((List.range' 1 255).findSome? f).or (f 256) := by
    rw [List.range'_1_concat, List.findSome?_append, List.findSome?_singleton]
  rw [← this, findSome?_range', ← firstValue, firstValue_eq_some]
  refine exists_congr fun c => ⟨fun ⟨a, b⟩ => ⟨not_le.1 fun l => ?_, a, b⟩, (·.2)⟩
  have : c ≤ c - 256 := a.2 ⟨by omega, by rw [← h, Nat.sub_add_cancel (by omega)]; exact a.1.2⟩
  omega

theorem iterated [AddCommGroup G] {D : Group G} {ι list} (m : D.Matches Γ ι list) (Y x) :
    ι ((x + 1) • Y) = Γ.iterated (ι Y) x := by
  induction x with
  | zero => rw [one_nsmul]; rfl
  | succ x ih => rw [succ_nsmul', m.add, ih]; rfl

variable (a b password : Bits) {label : String} (hl : P.hunting = string label)

theorem labels (H KDF scalar element secret) : let P : Profile x := {H, KDF, scalar, element, secret}
    P.hunting = string Rfc7664.huntingLabelFigures ∧ P.derivation = string "Dragonfly Key Derivation" := ⟨rfl, rfl⟩

theorem base (c : ℕ) : base P a b password (.ofNat 8 c) = Rfc7664.base P.functions a b password c := by
  simp only [Rfc7664Second.base, Rfc7664.base, min_max]

include hl in
theorem seed (D : Group G) {p} [NeZero (p - 1)] (e : D.p = p) (X) : seed D P X = Rfc7664.seed P.functions label p X := by
  have := NeZero.ne (p - 1)
  rw [Rfc7664Second.seed, e, Rfc7664.seed, hl, len (by omega), Rfc7664.val_mod_nat]

variable {p : ℕ} [NeZero p]

theorem ecc [GF.OddPrime p] (D : Domain (.prime p)) (h) :
    (ecc D h).Matches (Rfc7664.ECC D h) (fun X => X) fun n => Option.elim n [] fun (x, y) => [x, y] where
  p := ⟨rfl, NeZero.ne p⟩
  q := rfl
  add _ _ := rfl
  neg _ := rfl
  smul _ _ := rfl
  F X := by cases X <;> rfl
  injective := by rintro (_ | ⟨_, _⟩) (_ | ⟨_, _⟩) ⟨⟩ <;> rfl
  coordinates X := by cases X <;> rfl
  valid := by
    rintro (_ | ⟨x, y⟩); · rfl
    have lift (z) : GF.ofNat? p z = if z < p then some (GF.ofNat p z) else none := by
      split
      · exact GF.ofNat?_eq_some.2 (Nat.mod_eq_of_lt ‹_›).symm
      · exact dif_no ‹_› ..
    have (x y : GF p) : y ^ 2 - x ^ 3 - D.a * x - D.b = 0 ↔ y ^ 2 = cubic D.toCurve x := by unfold cubic; grind
    refine Option.map_id_apply.trans ?_
    change (ite .. : Option (Point (.prime p))) = Rfc7664.ECC.validate D (some (x, y))
    simp only [Rfc7664.ECC.validate, lift, guard, this]
    by_cases x < p <;> by_cases y < p <;> by_cases 0 < x <;> by_cases 0 < y <;>
      by_cases GF.ofNat p y ^ 2 = cubic D.toCurve (.ofNat p x) <;> simp [*] <;> rfl

theorem ffc [GF.OddPrime p] (D : FFCDomain p) : (ffc p D.q).Matches (Rfc7664.FFC D) (fun X => X) fun n => [n] where
  p := ⟨rfl, NeZero.ne p⟩
  q := rfl
  add _ _ := rfl
  neg _ := rfl
  smul _ _ := rfl
  F _ := rfl
  injective := List.singleton_injective
  coordinates _ := rfl
  valid (n : ℕ) := by
    have : powMod n D.q p = 1 ↔ GF.ofNat p n ^ D.q = 1 :=
      have one : (1 : GF p).val = 1 := Nat.mod_eq_of_lt (GF.OddPrime.prime (p := p)).one_lt
      ⟨fun e => GF.ext (e.trans one.symm), fun e => (congrArg GF.val e).trans one⟩
    refine Option.map_id_apply.trans ?_
    change (ite .. : Option (GF p)) = Rfc7664.FFC.validate D n
    simp only [Rfc7664.FFC.validate, guard, this]
    by_cases 1 < n ∧ n + 1 < p <;> by_cases GF.ofNat p n ^ D.q = 1 <;> simp [*] <;> rfl

variable [GF.OddPrime p]

theorem lgr (a : ℕ) : lgr (GF.ofNat p a) = Rfc7664.lgr a p := by rw [lgr_eq_legendreSym, Rfc7664.lgr_eq]

theorem withSymbol (random) : (withSymbol p 1 random).map GF.val = Rfc7664.qr p random ∧
    (withSymbol p (-1) random).map GF.val = Rfc7664.qnr p random := by
  have (s : ℤ) (a) : (Rfc7664Second.withSymbol p s random).map GF.val = some a ↔
      First (fun i => if Rfc7664.lgr (random i % p) p = s then some (random i % p) else none) 0 a := by
    simp only [Rfc7664Second.withSymbol, Option.map_eq_some_iff, firstValue, ← map, ← GF.val_ofNat, ← lgr, GF.ofNat_val]
    simp [Option.filter_some, apply_ite (Option.map _)]
  constructor <;> ext a <;> simp only [this, Rfc7664.qr_eq_some, Rfc7664.qnr_eq_some]

variable [NeZero (p - 1)]

theorem is_quadratic_residue (qr qnr val random : ℕ) :
    is_quadratic_residue (.ofNat p qr) (.ofNat p qnr) (.ofNat p val) random =
      Rfc7664.is_quadratic_residue val p qr qnr random := by
  have reduce (n : ℕ) : GF.ofNat p (n % p) = (n : GF p) := GF.ext (Nat.mod_mod ..)
  have cast (n : ℕ) : GF.ofNat p n = (n : GF p) := rfl
  rw [Bool.eq_iff_iff, Rfc7664.is_quadratic_residue_blinded, Rfc7664.blinded, ← lgr, reduce, Nat.cast_mul, ← cast, reduce]
  simp only [Rfc7664Second.is_quadratic_residue, Rfc7664.lsb, cast, sq, mul_assoc, Nat.cast_mul, decide_eq_true_eq]
  split <;> rfl

include hl

/-- The first text lets the counter wrap, so that it tries the value 0 after 255. -/
theorem PE_ecc (D : Domain (.prime p)) (h) {sqrt : GF p → GF p} (hs : ∀ v, IsSquare v → sqrt v ^ 2 = v) (k) :
    (Rfc7664.ECC.PE P.functions a b password label sqrt D k).map some =
      (PE (Rfc7664Second.ecc D h) P a b password).or (attempt P (Rfc7664Second.ecc D h) a b password 256) := by
  let finish : GF p × Vector Bool x → Point (.prime p) := fun (u, save) =>
    let y := sqrt (cubic D.toCurve u); some (if Rfc7664.lsb y.val = Rfc7664.lsbBits save then (u, y) else (u, -y))
  have step : attempt P (Rfc7664Second.ecc D h) a b password =
      fun c => (Rfc7664.ECC.attempt P.functions a b password label D c).map finish := by
    funext c
    rw [attempt, seed P hl (p := p) _ rfl, base]
    simp only [Rfc7664.ECC.attempt, Rfc7664.lgr_eq_one_iff]
    generalize Rfc7664.base .. = save
    generalize Rfc7664.seed _ _ p _ = u
    split_ifs with r
    · have e := hs _ r.2
      have ne : sqrt (cubic D.toCurve (.ofNat p u)) ≠ 0 :=
        fun z => r.1 (by rw [← e]; exact pow_eq_zero_iff two_ne_zero |>.2 z)
      have := Rfc8032.val_neg_mod_two ne
      have := lsb save
      refine (ecc_peck_iff D h).2 ?_
      simp only [finish]
      split
      · exact ⟨_, ne, e, by unfold Rfc7664.lsb at *; grind, rfl⟩
      · exact ⟨_, neg_ne_zero.2 ne, (neg_sq _).trans e, by unfold Rfc7664.lsb at *; grind, rfl⟩
    · refine Option.eq_none_iff_forall_ne_some.2 fun Y e => r ?_
      obtain ⟨y, ne, (on : y ^ 2 = _), -⟩ := (ecc_peck_iff D h).1 e
      exact on ▸ ⟨pow_ne_zero _ ne, IsSquare.sq y⟩
  ext Y
  refine .trans ?_ (periodic (f := attempt P _ a b password) fun c => by
    rw [attempt, attempt, base, base, Rfc7664.base_add])
  rw [step]
  refine .trans ?_ map.symm
  have loop (r) := Rfc7664.ECC.loop_eq_some P.functions a b password label D k 1 none r
  simp only [Rfc7664.Hunted, reduceCtorEq, false_or, true_and] at loop
  simp only [← loop, Rfc7664.ECC.PE]
  cases Rfc7664.ECC.loop P.functions a b password label D k 1 none with
  | none => simp
  | some r => simp [finish, cubic, ← apply_ite some]; rfl

omit [GF.OddPrime p] in
theorem PE_ffc (D : FFCDomain p) (k) : Rfc7664.FFC.PE P.functions a b password label D k =
    (PE (Rfc7664Second.ffc p D.q) P a b password).or (attempt P (Rfc7664Second.ffc p D.q) a b password 256) := by
  have step : Rfc7664.FFC.attempt P.functions a b password label D = attempt P (Rfc7664Second.ffc p D.q) a b password := by
    funext c
    rw [attempt, seed P hl (p := p) _ rfl, base]
    change _ = (some (GF.ofNat p _ ^ ((p - 1) / D.q))).filter (1 < ·.val)
    simp only [Rfc7664.FFC.attempt, Option.filter_some, decide_eq_true_eq]
  ext X
  rw [Rfc7664.FFC.PE_eq_some, step]
  exact periodic fun c => by rw [attempt, attempt, base, base, Rfc7664.base_add]

end Agree

variable [Add G] [Neg G] [SMul ℕ G] {D : Group G} {ι : G → Γ.Element} {list : Γ.Numbers → List ℕ}

def Group.Matches.ranges (m : D.Matches Γ ι list) (d : Draw D.q) : Range Γ.q × Range Γ.q :=
  (⟨d.private, m.q ▸ d.range.1⟩, ⟨d.mask, m.q ▸ d.range.2⟩)

namespace Agree
variable (m : D.Matches Γ ι list) (E : G)
include m

theorem commit (draws : ℕ → Draw D.q) : (keep draws).map (fun d => (d.val.private, commit D E d)) =
    (Rfc7664.commit Γ (ι E) fun i => m.ranges (draws i)).map fun (a, c) => (a.val, .of list c) := by
  ext r
  simp only [keep, Option.map_eq_some_iff, firstValue, Rfc7664.commit_eq_some, ← map]
  congr! with i
  simp only [Rfc7664.commitOf, Group.Matches.ranges, Rfc7664Second.commit, m.coordinates, m.neg, m.smul, ← m.q]
  by_cases c : 2 ≤ (draws i).scalar
  · rw [dif_yes c, if_no (c := _ % _ < 2) c.not_gt]; rfl
  · rw [dif_no c, if_yes (c := _ % _ < 2) (not_le.1 c)]; rfl

variable {E} {d : Kept D.q} {own : Rfc7664.Commit Γ} (ho : .of list own = Rfc7664Second.commit D E d)

include ho in
theorem ss (peer) :
    (ss D E d (.of list peer)).toOption = Rfc7664.sharedSecret Γ (ι E) (m.ranges d).1 own peer := by
  simp only [Rfc7664Second.ss, Rfc7664.sharedSecret, ← ho, ← m.valid, Commit.mk.injEq, m.injective.eq_iff, m.q, guard,
    eq_comm (a := peer.scalar), eq_comm (a := peer.Element)]
  split_ifs <;> try rfl
  cases D.valid (list peer.Element); · rfl
  simp only [m.F, m.smul, m.add]
  exact (by rintro (_ | _) <;> rfl : ∀ o : Option ℕ, (o.elim (throw Failure.identity) pure : Except _ _).toOption = o) _

variable (hd : P.derivation = string "Dragonfly Key Derivation")

include hd in
theorem subkeys (s) : (subkeys D P s).1.toList = (Rfc7664.subkeys P.functions (P.encodings list) s).1 ∧
    (subkeys D P s).2.toList = (Rfc7664.subkeys P.functions (P.encodings list) s).2 := by
  have l : Rfc7664Second.len D.p = Rfc7664.len Γ.p := m.p.1 ▸ len m.p.2
  refine List.append_inj ?_ (by simp [l])
  rw [← Vector.toList_append, subkeys_append, Rfc7664.subkeys_append, hd, l]

omit m in
theorem confirm (kck own peer id) : confirm P kck (.of list own) (.of list peer) id =
    Rfc7664.confirm P.functions (P.encodings list) kck own peer id := rfl

include ho hd in
/-- What a peer sends and exports, when a commit and a confirmation arrive. -/
theorem peer (a b other c) :
    let (sent, result) := (peer D P a b E d).run [.commit (.of list other), .confirm c]
    let s := Rfc7664.sharedSecret Γ (ι E) (m.ranges d).1 own other
    let e := P.encodings list
    sent = .commit (.of list own) :: s.toList.map (fun s =>
      .confirm (Rfc7664.confirm P.functions e (Rfc7664.subkeys P.functions e s).1 own other a)) ∧
    (result.bind Except.toOption).map (·.toList) =
      s.bind fun s => (Rfc7664.accept P.functions e s own other b c).map (·.toList) := by
  simp only [Rfc7664Second.peer, ← ss m ho, ← ho]; steps
  simp only [run]
  cases Rfc7664Second.ss D E d (.of list other) with
  | error e => exact ⟨rfl, rfl⟩
  | ok s =>
    steps
    simp only [run, confirm, subkeys P m hd, Message.confirm.injEq, Except.toOption, Option.bind_some,
      Rfc7664.accept, guard]
    split <;> simp [andThen, run, subkeys P m hd]

end Agree
end Standards.Rfc7664Second
