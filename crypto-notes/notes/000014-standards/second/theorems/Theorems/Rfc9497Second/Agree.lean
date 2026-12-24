import Standards.Rfc9497
import Theorems.Rfc8017
import Theorems.Rfc9497Second.Mathematics

/-!
The two texts of RFC 9497 define the same protocols. An element `A` of the first text stands for the element `φ A` of the
second. The first text may refuse to serialize an element, and then fails where the second goes on. `ok` holds for the
elements that it serializes.
-/
namespace Standards.Rfc9497Second
open Rfc8017 (I2OSP)
open Rfc8032 (ascii)
open Rfc9497 (Ciphersuite)
open Context

@[simp] private theorem val_append {m n} (x : Upto m) (y : Upto n) : (x ++ y).val = x.val ++ y.val := rfl
@[simp] private theorem val_within {m n} (x : Upto m) (h : m ≤ n) : (x.within h).val = x.val := rfl
@[simp] private theorem val_exactly {n} (x : Vector Byte n) : (exactly x).val = x.toList := rfl
@[simp] private theorem val_literal (s) : (literal s).val = ascii s := rfl

theorem Agree.twoBytes {i} (h : i < 2 ^ 16) : (I2OSP i 2).map (·.toList) = some (twoBytes i h).val := by
  rw [(Rfc8017.I2OSP_eq_some (X := #v[.ofNatLT (i / 256) (by omega), .ofNatLT (i % 256) (by omega)])).2
    (by simp [Rfc8017.OS2IP_eq]; omega)]; rfl

private def two (i : ℕ) : Vector Byte 2 := #v[.ofNat 8 (i / 256), .ofNat 8 i]

private theorem I2OSP_two {i} (h : i < 2 ^ 16) : I2OSP i 2 = some (two i) :=
  Rfc8017.I2OSP_eq_some.2 (by simp [two, Rfc8017.OS2IP_eq]; omega)

@[simp] private theorem val_twoBytes {i} (h) : (twoBytes i h).val = (two i).toList :=
  Option.some.inj ((Agree.twoBytes h).symm.trans (by rw [I2OSP_two h]; rfl))

@[simp] private theorem val_framed (x) : (framed x).val = (two x.val.length).toList ++ x.val := by simp [framed]

private theorem lt (x : Input) : x.val.length < 2 ^ 16 := Nat.lt_succ_of_le x.property

private theorem bind_ite {α β} (c : Prop) [Decidable c] (a : α) (f : α → Option β) :
    (if c then some a else none).bind f = if c then f a else none := by split <;> rfl

private theorem toList_mapM {α β : Type} {m} (v : Vector α m) (f : α → Option β) :
    (v.mapM f).map Vector.toList = v.toList.mapM f := by
  have := congrArg (Option.map Array.toList) (Vector.toArray_mapM (xs := v) (f := f))
  rw [Option.map_eq_map, Option.map_map] at this
  exact this.trans (Array.toList_mapM (xs := v.toArray) (f := f))

private theorem mapM_ite {β : Type} {m} (c : Fin m → Prop) [DecidablePred c] (f : Fin m → β) :
    (Vector.finRange m).mapM (fun i => if c i then some (f i) else none) = if ∀ i, c i then some (.ofFn f) else none := by
  have (l : List (Fin m)) : l.mapM (fun i => if c i then some (f i) else none) =
      if ∀ i ∈ l, c i then some (l.map f) else none := by
    induction l with
    | nil => simp
    | cons i l ih => by_cases c i <;> simp [*]; split <;> simp [*]
  refine Option.map_injective (f := Vector.toList) (fun _ _ => Vector.toList_inj.1) ?_
  rw [toList_mapM, this]
  simp [apply_ite (Option.map _), Vector.finRange, Vector.toList_ofFn, List.ofFn_eq_map]

private theorem forIn_ite {α β} (l : List α) (c : α → Prop) [DecidablePred c] (g : β → α → β) (b : β) :
    forIn l b (fun i s => if c i then some (.yield (g s i)) else none) = if ∀ i ∈ l, c i then some (l.foldl g b) else none := by
  induction l generalizing b with
  | nil => simp
  | cons i l ih => by_cases c i <;> simp [*]

variable {G : Ciphersuite} {E : Type} [Zero E] [Add E] [SMul G.Scalar E] [DecidableEq E]

/-- The operations of the two suites correspond on the elements in `V`. -/
structure Agrees (G : Ciphersuite) {E : Type} [Zero E] [Add E] [SMul G.Scalar E] [DecidableEq E] (X : Suite G.Scalar E)
    (V : G.Element → Prop) (φ : G.Element → E) (ok : E → Prop) [DecidablePred ok] : Prop where
  identifier : G.identifier = X.identifier
  Ne : X.Ne = G.Ne
  Ns : X.Ns = G.Ns
  Nh : X.Nh = G.Nh
  identity : V G.Identity ∧ φ G.Identity = 0
  generator : V G.Generator ∧ φ G.Generator = X.generator
  add {A B} : V A → V B → V (A + B) ∧ φ (A + B) = φ A + φ B
  mul (k : G.Scalar) {A} : V A → V (k * A) ∧ φ (k * A) = k • φ A
  left_comm {A B C} : V A → V B → V C → φ A + (φ B + φ C) = φ B + (φ A + φ C)
  equal {A B} : V A → V B → (A == B ↔ φ A = φ B)
  toGroup (tag : Tag) (x : Message) : ∃ A, G.hashToGroup x tag = some A ∧ V A ∧ φ A = X.hashToGroup tag x
  toScalar (tag : Tag) (x : Message) : G.hashToScalar x tag = some (X.hashToScalar tag x)
  hash (x : Message) : G.Hash x = some ((X.hash x).cast Nh)
  serialize {A} : V A →
    (G.SerializeElement A).map (·.toList) = if ok (φ A) then some (X.serializeElement (φ A)).val else none
  deserialize (buf) : (G.DeserializeElement buf).map φ = (X.deserializeElement buf).toOption ∧
    ∀ A ∈ G.DeserializeElement buf, V A
  serializeScalar (s) : G.SerializeScalar s = (X.serializeScalar s).cast Ns
  deserializeScalar (buf) : G.DeserializeScalar buf = X.scalar? (buf.cast Ns.symm)

section
variable (Γ : Context G.Scalar E) (ok : E → Prop) {m : ℕ} [Batch m]

/-- The first text serializes all that goes into the weights, into a proof and into its check. -/
abbrev Weighs (x : Statement E m) : Prop := ok x.B ∧ ∀ i : Fin m, ok x.C[i] ∧ ok x.D[i]

abbrev Proves (k : G.Scalar) (x : Statement E m) (r : G.Scalar) : Prop :=
  let MZ := Γ.compositesFast k x
  Weighs ok x ∧ ok MZ.1 ∧ ok MZ.2 ∧ ok (r • x.A) ∧ ok (r • MZ.1)

abbrev Checks (x : Statement E m) (π : Proof G.Scalar) : Prop :=
  let MZ := Γ.composites x
  Weighs ok x ∧ ok MZ.1 ∧ ok MZ.2 ∧ ok (π.s • x.A + π.c • x.B) ∧ ok (π.s • MZ.1 + π.c • MZ.2)

end

instance {m} [b : Batch m] : NeZero m := ⟨b.nonempty.ne'⟩

namespace Agree
variable {Γ : Context G.Scalar E} {V φ ok} [DecidablePred ok] (h : Agrees G Γ.toSuite V φ ok) {m : ℕ} [b : Batch m]
include h

omit b in
theorem contextString : Rfc9497.CreateContextString Γ.mode.value G.identifier = Γ.string := by
  rw [h.identifier]; rfl

private theorem length_eq {A} (hA : V A) (o : ok (φ A)) : (Γ.serializeElement (φ A)).val.length = G.Ne := by
  have := h.serialize hA
  cases e : G.SerializeElement A <;> simp [e, o] at this; simp [← this]

private theorem serialize {α A} (hA : V A) (f : Vector Byte G.Ne → Option α) : (G.SerializeElement A).bind f =
    if o : ok (φ A) then f ⟨(Γ.serializeElement (φ A)).val.toArray, length_eq h hA o⟩ else none := by
  have := h.serialize hA
  split <;> cases e : G.SerializeElement A <;> simp [*] at this ⊢
  simp only [← this]; rfl

private theorem toScalar (x : Message) {y} (e : y = x.val) : G.HashToScalar Γ.string y = some (Γ.toScalar x) :=
  e ▸ h.toScalar (literal "HashToScalar-" ++ Γ.string).within x

private theorem hash (x : Message) {y} (e : y = x.val) : G.Hash y = some ((Γ.hash x).cast h.Nh) := e ▸ h.hash x

omit b in
private theorem sum (d : Vector G.Scalar m) {P : Vector G.Element m} (hP : ∀ i : Fin m, V P[i]) :
    let M := (List.finRange m).foldl (fun M i => d[i] * P[i] + M) G.Identity
    V M ∧ φ M = combination d (P.map φ) := by
  have move (l : List (Fin m)) {A} (hA : V A) : ∃ B, V B ∧ φ B = (l.map fun i => d[i] • φ P[i]).foldr (· + ·) (φ A) := by
    induction l with
    | nil => exact ⟨A, hA, rfl⟩
    | cons i l ih =>
      obtain ⟨B, hB, e⟩ := ih
      exact ⟨_, (h.add (h.mul d[i] (hP i)).1 hB).1, by rw [(h.add (h.mul _ (hP i)).1 hB).2, (h.mul _ (hP i)).2, e]; rfl⟩
  have out (l : List (Fin m)) {A B} (hA : V A) (hB : V B) : (l.map fun i => d[i] • φ P[i]).foldr (· + ·) (φ A + φ B) =
      φ A + (l.map fun i => d[i] • φ P[i]).foldr (· + ·) (φ B) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      obtain ⟨C, hC, e⟩ := move l hB
      simp only [List.map_cons, List.foldr_cons, ih, ← e, ← (h.mul _ (hP i)).2]
      exact h.left_comm (h.mul _ (hP i)).1 hA hC
  have (l : List (Fin m)) {A} (hA : V A) : let M := l.foldl (fun M i => d[i] * P[i] + M) A
      V M ∧ φ M = (l.map fun i => d[i] • φ P[i]).foldr (· + ·) (φ A) := by
    induction l generalizing A with
    | nil => exact ⟨hA, rfl⟩
    | cons i l ih =>
      have s := h.add (h.mul d[i] (hP i)).1 hA
      exact ⟨(ih s.1).1, (ih s.1).2.trans (by rw [s.2, out l (h.mul _ (hP i)).1 hA, (h.mul _ (hP i)).2]; rfl)⟩
  refine ⟨(this _ h.identity.1).1, (this _ h.identity.1).2.trans ?_⟩
  rw [h.identity.2, combination, ← Vector.sum_toList, Vector.toList_ofFn, List.ofFn_eq_map]
  simp [List.sum]

omit b in
private theorem seed {B} : ∃ v, G.Hash ((two (Γ.serializeElement B).val.length).toList ++ Γ.serializeElement B ++
      (two (ascii "Seed-" ++ Γ.string.val).length).toList ++ (ascii "Seed-" ++ Γ.string.val)) = some v ∧
    v.toList = Γ.seed B :=
  ⟨_, hash h (Γ.framedElement B ++ framed (literal "Seed-" ++ Γ.string).within).within (by simp [framedElement]), rfl⟩

private theorem weight (x : Statement E m) (i : Fin m) {C D} (eC : C = x.C[i]) (eD : D = x.D[i]) :
    G.HashToScalar Γ.string ((two (Γ.seed x.B).val.length).toList ++ Γ.seed x.B ++ (two i).toList ++
      (two (Γ.serializeElement C).val.length).toList ++ Γ.serializeElement C ++
      (two (Γ.serializeElement D).val.length).toList ++ Γ.serializeElement D ++ ascii "Composite") =
    some (Γ.weights x)[i] := by
  simp only [weights, Fin.getElem_fin, Vector.getElem_ofFn, eC, eD]
  exact toScalar h _ (by simp [framedElement])

omit b in
private theorem challenge (B M Z t₂ t₃ : E) :
    G.HashToScalar Γ.string ((two (Γ.serializeElement B).val.length).toList ++ Γ.serializeElement B ++
      (two (Γ.serializeElement M).val.length).toList ++ Γ.serializeElement M ++
      (two (Γ.serializeElement Z).val.length).toList ++ Γ.serializeElement Z ++
      (two (Γ.serializeElement t₂).val.length).toList ++ Γ.serializeElement t₂ ++
      (two (Γ.serializeElement t₃).val.length).toList ++ Γ.serializeElement t₃ ++ ascii "Challenge") =
    some (Γ.challenge B M Z t₂ t₃) :=
  toScalar h _ (by simp [framedElement])

section
variable {A B : G.Element} {C D : Vector G.Element m} (hA : V A) (hB : V B) (hC : ∀ i : Fin m, V C[i])
  (hD : ∀ i : Fin m, V D[i])
include hB hC hD

theorem composites : let x : Statement E m := ⟨φ A, φ B, C.map φ, D.map φ⟩
    ∃ M Z, V M ∧ V Z ∧ (φ M, φ Z) = Γ.composites x ∧
      Rfc9497.ComputeComposites G Γ.string B C D = if Weighs ok x then some (M, Z) else none := by
  intro x
  have sC := sum h (Γ.weights x) hC; have sD := sum h (Γ.weights x) hD
  refine ⟨_, _, sC.1, sD.1, Prod.ext sC.2 sD.2, ?_⟩
  have w (i : Fin m) := weight h x i (C := φ C[i]) (D := φ D[i]) (by simp [x]) (by simp [x])
  obtain ⟨v, e, ev⟩ := seed h (B := x.B)
  simp only [x] at e ev w
  simp only [Rfc9497.ComputeComposites, Option.bind_eq_bind, Option.pure_def, Option.bind_some,
    serialize h hB, serialize h (hC _), serialize h (hD _), Vector.toList_mk, dite_eq_ite, bind_ite,
    I2OSP_two (lt (Γ.serializeElement _)), I2OSP_two (lt (Γ.seed _)), I2OSP_two (Nat.lt_of_lt_of_le (Fin.isLt _) b.indexed),
    I2OSP_two (i := (ascii "Seed-" ++ Γ.string.val).length) (lt (literal "Seed-" ++ Γ.string).within), e, ev, w, ← ite_and]
  rw [forIn_ite _ _ fun (s : _ × _) i => ((Γ.weights x)[i] * C[i] + s.1, (Γ.weights x)[i] * D[i] + s.2), bind_ite,
    List.foldl_hom₂ _ Prod.mk (fun M i => (Γ.weights x)[i] * C[i] + M) (fun Z i => (Γ.weights x)[i] * D[i] + Z) _ _ _
      fun _ _ _ => rfl]
  simp [Weighs, x, ite_and]

theorem compositesFast (k) : let x : Statement E m := ⟨φ A, φ B, C.map φ, D.map φ⟩
    ∃ M Z, V M ∧ V Z ∧ (φ M, φ Z) = Γ.compositesFast k x ∧
      Rfc9497.ComputeCompositesFast G Γ.string k B C D = if Weighs ok x then some (M, Z) else none := by
  intro x
  have sC := sum h (Γ.weights x) hC
  refine ⟨_, _, sC.1, (h.mul k sC.1).1, Prod.ext sC.2 ((h.mul k sC.1).2.trans (congrArg _ sC.2)), ?_⟩
  have w (i : Fin m) := weight h x i (C := φ C[i]) (D := φ D[i]) (by simp [x]) (by simp [x])
  obtain ⟨v, e, ev⟩ := seed h (B := x.B)
  simp only [x] at e ev w
  simp only [Rfc9497.ComputeCompositesFast, Option.bind_eq_bind, Option.pure_def, Option.bind_some,
    serialize h hB, serialize h (hC _), serialize h (hD _), Vector.toList_mk, dite_eq_ite, bind_ite,
    I2OSP_two (lt (Γ.serializeElement _)), I2OSP_two (lt (Γ.seed _)), I2OSP_two (Nat.lt_of_lt_of_le (Fin.isLt _) b.indexed),
    I2OSP_two (i := (ascii "Seed-" ++ Γ.string.val).length) (lt (literal "Seed-" ++ Γ.string).within), e, ev, w, ← ite_and]
  rw [forIn_ite _ _ fun s i => (Γ.weights x)[i] * C[i] + s, bind_ite]
  simp [Weighs, x, ite_and]

include hA

theorem prove (k r) : let x : Statement E m := ⟨φ A, φ B, C.map φ, D.map φ⟩
    Rfc9497.GenerateProof G Γ.string k A B C D r =
      if Proves Γ ok k x r then some ((Γ.prove k x r).c, (Γ.prove k x r).s) else none := by
  intro x
  obtain ⟨M, Z, hM, hZ, e, e'⟩ := compositesFast h (A := A) hB hC hD k
  simp only [Rfc9497.GenerateProof, e', Option.bind_eq_bind, Option.pure_def, Option.bind_some, serialize h hB,
    serialize h hM, serialize h hZ, serialize h (h.mul _ hA).1, serialize h (h.mul _ hM).1, Vector.toList_mk, dite_eq_ite,
    bind_ite, I2OSP_two (lt (Γ.serializeElement _)), challenge h, (h.mul _ hA).2, (h.mul _ hM).2, ← ite_and, Context.prove,
    Proves, ← e, x]
  exact if_congr ⟨fun c => ⟨c.1, c.2.2⟩, fun c => ⟨c.1, c.1.1, c.2⟩⟩ rfl rfl

theorem accepts (π : Proof G.Scalar) : let x : Statement E m := ⟨φ A, φ B, C.map φ, D.map φ⟩
    Rfc9497.VerifyProof G Γ.string A B C D (π.c, π.s) =
      if Checks Γ ok x π then some (decide (Γ.Accepts x π)) else none := by
  intro x
  obtain ⟨M, Z, hM, hZ, e, e'⟩ := composites h (A := A) hB hC hD
  have t₂ := h.add (h.mul π.s hA).1 (h.mul π.c hB).1; have t₃ := h.add (h.mul π.s hM).1 (h.mul π.c hZ).1
  simp only [Rfc9497.VerifyProof, e', Option.bind_eq_bind, Option.pure_def, Option.bind_some, serialize h hB,
    serialize h hM, serialize h hZ, serialize h t₂.1, serialize h t₃.1, Vector.toList_mk, dite_eq_ite,
    bind_ite, I2OSP_two (lt (Γ.serializeElement _)), challenge h, t₂.2, t₃.2, (h.mul _ hA).2, (h.mul _ hM).2, (h.mul _ hB).2,
    (h.mul _ hZ).2, ← ite_and, Accepts, Checks, ← e, x]
  exact if_congr ⟨fun c => ⟨c.1, c.2.2⟩, fun c => ⟨c.1, c.1.1, c.2⟩⟩ rfl rfl

end

omit b

theorem generateKeyPair (r) : let (skS, pkS) := Rfc9497.GenerateKeyPair G r
    V pkS ∧ ⟨skS, φ pkS⟩ = Γ.generateKeyPair r :=
  ⟨(h.mul _ h.generator.1).1, congrArg _ ((h.mul _ h.generator.1).2.trans (congrArg _ h.generator.2))⟩

theorem setup (k : G.Scalar) (P : G.Element) :
    [Rfc9497.SetupOPRFServer G k, Rfc9497.SetupVOPRFServer G k, Rfc9497.SetupPOPRFServer G k] =
      [Mode.oprf, .voprf, .poprf].map (fun mode => let s := Γ.setupServer mode k; ⟨s.string, s.skS⟩) ∧
    Rfc9497.SetupOPRFClient G = ⟨(Γ.setupClient .oprf ()).string, ()⟩ ∧
    Rfc9497.SetupVOPRFClient G P = ⟨(Γ.setupClient .voprf (φ P)).string, P⟩ ∧
    Rfc9497.SetupPOPRFClient G P = ⟨(Γ.setupClient .poprf (φ P)).string, P⟩ := by
  simp only [Rfc9497.SetupOPRFServer, Rfc9497.SetupVOPRFServer, Rfc9497.SetupPOPRFServer, Rfc9497.SetupOPRFClient,
    Rfc9497.SetupVOPRFClient, Rfc9497.SetupPOPRFClient, h.identifier]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem deriveFrom (seed : Upto 255) (info) :
    (Rfc9497.deriveKeyPair G Γ.string seed info).map (fun key => ⟨key.1, φ key.2⟩) = (Γ.deriveFrom seed info).toOption := by
  let f (c : Fin 256) := if Γ.candidate seed info (.ofFin c) = 0 then none else some (Γ.candidate seed info (.ofFin c))
  have loop (c) (hc : c ≤ 256) : Rfc9497.deriveScalar G Γ.string (seed.val ++ (two info.val.length).toList ++ info.val) c 0 =
      ((List.finRange 256).drop c).findSome? f := by
    induction hc using Nat.decreasingInduction with
    | self => rw [Rfc9497.deriveScalar]; rfl
    | of_succ c lt ih =>
      have one : I2OSP c 1 = some #v[.ofFin ⟨c, lt⟩] := Rfc8017.I2OSP_eq_some.2 (by simp [Rfc8017.OS2IP_eq])
      have e := h.toScalar (literal "DeriveKeyPair" ++ Γ.string).within
        (seed ++ framed info ++ exactly #v[.ofFin ⟨c, lt⟩]).within
      simp only [val_within, val_append, val_framed, val_exactly, val_literal, ← List.append_assoc] at e
      rw [Rfc9497.deriveScalar, if_yes rfl, if_no (by omega), one, List.drop_eq_getElem_cons (by simpa), List.findSome?_cons]
      simp only [Option.bind_eq_bind, Option.bind_some, Rfc9497.Group.HashToScalar, e, List.getElem_finRange, f, Fin.cast_mk]
      change Rfc9497.deriveScalar _ _ _ _ (Γ.candidate seed info (.ofFin ⟨c, lt⟩)) = _
      split
      · rename_i e; split at e <;> cases e
        rw [Rfc9497.deriveScalar, if_no ‹_›]
      · rename_i e; split at e <;> cases e
        rwa [‹Γ.candidate .. = 0›]
  simp only [Rfc9497.deriveKeyPair, I2OSP_two (lt info), Option.bind_eq_bind, Option.bind_some, loop 0 (by omega),
    List.drop_zero, Context.deriveFrom, f]
  cases List.findSome? _ _
  · rfl
  · exact congrArg (some <| KeyPair.mk _ ·) ((h.mul _ h.generator.1).2.trans (congrArg _ h.generator.2))

theorem deriveKeyPair (seed info) :
    (Rfc9497.DeriveKeyPair G Γ.string seed info).map (fun key => ⟨key.1, φ key.2⟩) = (Γ.deriveKeyPair seed info).toOption :=
  deriveFrom h (exactly seed).within info

theorem deserializeScalar (buf) : G.DeserializeScalar buf = (Γ.deserializeScalar buf).toOption := by
  rw [h.deserializeScalar, Suite.deserializeScalar, dif_yes (by simp [h.Ns])]
  have : first Γ.Ns buf.toList (by simp [h.Ns]) = buf.cast h.Ns.symm := by ext; simp
  rw [this]; cases Γ.scalar? _ <;> rfl

theorem serializeProof (π : Proof G.Scalar) : (Rfc9497.SerializeProof G (π.c, π.s)).toList = Γ.serializeProof π := by
  simp [Rfc9497.SerializeProof, Context.serializeProof, h.serializeScalar, Vector.toList_cast]

theorem deserializeProof (buf) :
    Rfc9497.DeserializeProof G buf = (Γ.deserializeProof buf).toOption.map fun π => (π.c, π.s) := by
  have : (buf.toList.drop G.Ns).take G.Ns = buf.toList.drop G.Ns := List.take_of_length_le (by simp)
  rw [Context.deserializeProof, dif_yes (by simp [h.Ns])]
  simp only [Rfc9497.DeserializeProof, deserializeScalar h, toList_first, h.Ns, this]
  cases Γ.deserializeScalar (buf.toList.take _) <;> cases Γ.deserializeScalar (buf.toList.drop _) <;> rfl

private theorem input (x : Input) : ∃ P, G.HashToGroup Γ.string x = some P ∧ V P ∧ φ P = Γ.toGroup x.within ∧
    (P == G.Identity) = decide (Γ.toGroup x.within = 0) := by
  obtain ⟨P, e, hP, e'⟩ := h.toGroup (literal "HashToGroup-" ++ Γ.string).within x.within
  exact ⟨P, e, hP, e', by rw [Bool.eq_iff_iff, h.equal hP h.identity.1, h.identity.2, e', decide_eq_true_iff]; rfl⟩

theorem blind (x r) : (Rfc9497.OPRF.Blind G Γ.string x r).map (fun y => ⟨x, y.1, φ y.2⟩) = (Γ.blind x r).toOption ∧
    ∀ y ∈ Rfc9497.OPRF.Blind G Γ.string x r, V y.2 := by
  obtain ⟨P, e, hP, e', z⟩ := input h x
  simp only [Rfc9497.OPRF.Blind, e, z, Option.bind_eq_bind, Option.bind_some, Context.blind, inputElement, decide_eq_true_eq]
  split
  · exact ⟨rfl, nofun⟩
  · exact ⟨congrArg (some <| Blinded.mk _ _ ·) ((h.mul _ hP).2.trans (congrArg _ e')), by rintro _ ⟨⟩; exact (h.mul _ hP).1⟩

private theorem output (x : Input) (N) : G.Hash ((two x.val.length).toList ++ x.val ++
      (two (Γ.serializeElement N).val.length).toList ++ Γ.serializeElement N ++ ascii "Finalize") =
    some ((Γ.output x none N).cast h.Nh) := hash h _ (by simp [framedElement])

private theorem output' (x info : Input) (N) : G.Hash ((two x.val.length).toList ++ x.val ++
      (two info.val.length).toList ++ info.val ++
      (two (Γ.serializeElement N).val.length).toList ++ Γ.serializeElement N ++ ascii "Finalize") =
    some ((Γ.output x (some info) N).cast h.Nh) := hash h _ (by simp [framedElement])

theorem OPRF.blindEvaluate (k) {A} (hA : V A) : let B := Rfc9497.OPRF.BlindEvaluate G k A
    V B ∧ φ B = OPRF.blindEvaluate k (φ A) := h.mul k hA

theorem OPRF.finalize (x : Blinded G.Scalar E) {A} (hA : V A) : Rfc9497.OPRF.Finalize G x.input x.blind A =
    if ok (x.blind.val⁻¹ • φ A) then some ((OPRF.finalize Γ x (φ A)).cast h.Nh) else none := by
  simp only [Rfc9497.OPRF.Finalize, Option.bind_eq_bind, Option.pure_def, Option.bind_some, serialize h (h.mul _ hA).1,
    Vector.toList_mk, dite_eq_ite, bind_ite, I2OSP_two (lt _), output h, (h.mul _ hA).2]
  rfl

theorem OPRF.evaluate (k) (x : Input) : Rfc9497.OPRF.Evaluate G Γ.string k x =
    if ok (k • Γ.toGroup x.within) then (OPRF.evaluate Γ k x).toOption.map (·.cast h.Nh) else none := by
  obtain ⟨P, e, hP, e', z⟩ := input h x
  simp only [Rfc9497.OPRF.Evaluate, e, z, Option.bind_eq_bind, Option.pure_def, Option.bind_some, serialize h (h.mul _ hP).1,
    Vector.toList_mk, dite_eq_ite, bind_ite, I2OSP_two (lt _), output h, (h.mul _ hP).2, e', Context.OPRF.evaluate,
    inputElement, decide_eq_true_eq]
  split <;> split <;> rfl

theorem unblind (info) (x : Blinded G.Scalar E) {A} (hA : V A) : Rfc9497.POPRF.unblind G x.input x.blind A info =
    if ok (x.blind.val⁻¹ • φ A) then some ((Γ.unblind (some info) x (φ A)).cast h.Nh) else none := by
  simp only [Rfc9497.POPRF.unblind, Option.bind_eq_bind, Option.pure_def, Option.bind_some, serialize h (h.mul _ hA).1,
    Vector.toList_mk, dite_eq_ite, bind_ite, I2OSP_two (lt _), output' h, (h.mul _ hA).2]
  rfl

private theorem tweak (info : Input) : G.HashToScalar Γ.string (ascii "Info" ++ (two info.val.length).toList ++ info.val) =
    some (POPRF.tweak Γ info) := toScalar h _ (by simp)

theorem POPRF.blind (x info r) {P} (hP : V P) :
    (Rfc9497.POPRF.Blind G Γ.string x info P r).map (fun y => (⟨x, y.1, φ y.2.1⟩, φ y.2.2)) =
      (POPRF.blind Γ x info (φ P) r).toOption ∧
    ∀ y ∈ Rfc9497.POPRF.Blind G Γ.string x info P r, V y.2.1 ∧ V y.2.2 := by
  obtain ⟨Q, e, hQ, e', z⟩ := input h x
  have T := h.mul (POPRF.tweak Γ info) h.generator.1
  have key := h.add T.1 hP
  rw [T.2, h.generator.2] at key
  simp only [Rfc9497.POPRF.Blind, I2OSP_two (lt _), tweak h, e, z, Option.bind_eq_bind, Option.bind_some, Context.POPRF.blind,
    Context.blind, inputElement, decide_eq_true_eq, Rfc9497.Group.ScalarMultGen, h.equal key.1 h.identity.1, key.2,
    h.identity.2, POPRF.tweakedKey]
  split
  · exact ⟨rfl, nofun⟩
  split
  · exact ⟨rfl, nofun⟩
  · exact ⟨congrArg₂ (fun a b => some (Blinded.mk x r a, b)) ((h.mul _ hQ).2.trans (congrArg _ e')) key.2,
      by rintro _ ⟨⟩; exact ⟨(h.mul _ hQ).1, key.1⟩⟩

theorem POPRF.evaluate (k) (x info : Input) : Rfc9497.POPRF.Evaluate G Γ.string k x info =
    if ok ((k + POPRF.tweak Γ info)⁻¹ • Γ.toGroup x.within) then (POPRF.evaluate Γ k x info).toOption.map (·.cast h.Nh)
    else none := by
  obtain ⟨P, e, hP, e', z⟩ := input h x
  simp only [Rfc9497.POPRF.Evaluate, e, z, Option.bind_eq_bind, Option.pure_def, Option.bind_some, serialize h (h.mul _ hP).1,
    Vector.toList_mk, dite_eq_ite, bind_ite, I2OSP_two (lt _), tweak h, output' h, (h.mul _ hP).2, e', Context.POPRF.evaluate,
    inputElement, decide_eq_true_eq, POPRF.tweakedSecret, Rfc9497.Group.ScalarInverse]
  split <;> split <;> split <;> rfl

section
variable [Batch m] {xs : Vector (Blinded G.Scalar E) m} {P : G.Element} {B D : Vector G.Element m} (hP : V P)
  (hB : ∀ i : Fin m, V B[i]) (hD : ∀ i : Fin m, V D[i])
include hB

omit hP [Batch m] in
private theorem multiples (k : G.Scalar) :
    (∀ i : Fin m, V (B.map fun A : G.Element => k * A)[i]) ∧ (B.map fun A : G.Element => k * A).map φ = (B.map φ).map (k • ·) :=
  ⟨fun i => by simpa using (h.mul k (hB i)).1, Vector.ext fun i hi => by simpa using (h.mul k (hB ⟨i, hi⟩)).2⟩

theorem POPRF.blindEvaluate (k info r) : let t := k + POPRF.tweak Γ info
    (Rfc9497.POPRF.Batch.BlindEvaluate G Γ.string k B info r).map (fun y => (y.1.map φ, ⟨y.2.1, y.2.2⟩)) =
      if Proves Γ ok t ⟨Γ.generator, t • Γ.generator, (B.map φ).map (t⁻¹ • ·), B.map φ⟩ r then
        (POPRF.blindEvaluate Γ k (B.map φ) info r).toOption else none := by
  intro t
  have key := h.mul t h.generator.1
  have := prove h h.generator.1 key.1 (multiples h hB t⁻¹).1 hB t r
  simp only [key.2, h.generator.2, (multiples h hB _).2, t] at this
  simp only [Rfc9497.POPRF.Batch.BlindEvaluate, I2OSP_two (lt _), tweak h, Option.bind_eq_bind, Option.bind_some,
    Context.POPRF.blindEvaluate, POPRF.tweakedSecret, Rfc9497.Group.ScalarInverse, Rfc9497.Group.ScalarMultGen, this, t]
  split <;> split <;> first | rfl | exact congrArg some (Prod.ext (multiples h hB _).2 rfl)

include hP

theorem VOPRF.blindEvaluate (k r) :
    (Rfc9497.VOPRF.Batch.BlindEvaluate G Γ.string k P B r).map (fun y => (y.1.map φ, ⟨y.2.1, y.2.2⟩)) =
      if Proves Γ ok k ⟨Γ.generator, φ P, B.map φ, (B.map φ).map (k • ·)⟩ r then
        some (VOPRF.blindEvaluate Γ ⟨k, φ P⟩ (B.map φ) r) else none := by
  have := prove h h.generator.1 hP hB (multiples h hB k).1 k r
  simp only [h.generator.2, (multiples h hB _).2] at this
  change Option.map _ ((Rfc9497.GenerateProof G _ k _ P B (B.map fun A : G.Element => k * A) r).bind _) = _
  rw [this]
  split <;> first | rfl | exact congrArg some (Prod.ext (multiples h hB _).2 rfl)

include hD

theorem VOPRF.finalize (e : B.map φ = xs.map (·.element)) (π : Proof G.Scalar) :
    Rfc9497.VOPRF.Batch.Finalize G Γ.string (xs.map (·.input)) (xs.map (·.blind)) D B P (π.c, π.s) =
      if Checks Γ ok ⟨Γ.generator, φ P, xs.map (·.element), D.map φ⟩ π ∧ ∀ i : Fin m, ok (xs[i].blind.val⁻¹ • φ D[i]) then
        (VOPRF.finalize Γ xs (D.map φ) (φ P) π).toOption.map (·.map (·.cast h.Nh)) else none := by
  have := accepts h h.generator.1 hP hB hD π
  simp only [h.generator.2, e] at this
  have each (i : Fin m) := OPRF.finalize h xs[i] (hD i)
  simp only [Fin.getElem_fin] at each
  simp only [Rfc9497.VOPRF.Batch.Finalize, this, Option.bind_eq_bind, bind_ite, Fin.getElem_fin, Vector.getElem_map, each,
    mapM_ite, Context.VOPRF.finalize, unblindAll, beq_false, Bool.not_eq_true', decide_eq_false_iff_not, ite_not]
  split <;> [simp only [and_iff_right ‹Checks ..›]; rw [if_no fun c => absurd c.1 ‹_›]]
  split <;> split <;> first | rfl | exact congrArg some (Vector.ext fun i _ => by simp [Context.OPRF.finalize])

theorem POPRF.finalize (e : B.map φ = xs.map (·.element)) (π : Proof G.Scalar) (info) :
    Rfc9497.POPRF.Batch.Finalize G Γ.string (xs.map (·.input)) (xs.map (·.blind)) D B (π.c, π.s) info P =
      if Checks Γ ok ⟨Γ.generator, φ P, D.map φ, xs.map (·.element)⟩ π ∧ ∀ i : Fin m, ok (xs[i].blind.val⁻¹ • φ D[i]) then
        (POPRF.finalize Γ xs (D.map φ) π info (φ P)).toOption.map (·.map (·.cast h.Nh)) else none := by
  have := accepts h h.generator.1 hP hD hB π
  simp only [h.generator.2, e] at this
  have each (i : Fin m) := unblind h info xs[i] (hD i)
  simp only [Fin.getElem_fin] at each
  simp only [Rfc9497.POPRF.Batch.Finalize, this, Option.bind_eq_bind, bind_ite, Fin.getElem_fin, Vector.getElem_map, each,
    mapM_ite, Context.POPRF.finalize, unblindAll, beq_false, Bool.not_eq_true', decide_eq_false_iff_not, ite_not]
  split <;> [simp only [and_iff_right ‹Checks ..›]; rw [if_no fun c => absurd c.1 ‹_›]]
  split <;> split <;> first | rfl | exact congrArg some (Vector.ext fun i _ => by simp)

end

omit h in
/-- The functions that the first text transcribes from the pseudocode are its batches of one. -/
private theorem one (s k P A B x info r π) :
    Rfc9497.VOPRF.BlindEvaluate G s k P A r =
      (Rfc9497.VOPRF.Batch.BlindEvaluate G s k P #v[A] r).map (fun y => (y.1[0], y.2)) ∧
    Rfc9497.VOPRF.Finalize G s x r A B P π = (Rfc9497.VOPRF.Batch.Finalize G s #v[x] #v[r] #v[A] #v[B] P π).map (·[0]) ∧
    Rfc9497.POPRF.BlindEvaluate G s k A info r =
      (Rfc9497.POPRF.Batch.BlindEvaluate G s k #v[A] info r).map (fun y => (y.1[0], y.2)) ∧
    Rfc9497.POPRF.Finalize G s x r A B π info P =
      (Rfc9497.POPRF.Batch.Finalize G s #v[x] #v[r] #v[A] #v[B] π info P).map (·[0]) := by
  have one {β : Type} (f : Fin 1 → Option β) : ((Vector.finRange 1).mapM f).map (·[0]) = f 0 := by
    have := toList_mapM (Vector.finRange 1) f
    rw [show (Vector.finRange 1).toList = [0] from rfl] at this
    rcases e : (Vector.finRange 1).mapM f with _ | ⟨⟨l⟩, hl⟩ <;> cases e' : f 0 <;> simp [e, e'] at this ⊢
    simp [this]
  simp only [Rfc9497.VOPRF.BlindEvaluate, Rfc9497.VOPRF.Batch.BlindEvaluate, Rfc9497.VOPRF.Finalize,
    Rfc9497.VOPRF.Batch.Finalize, Rfc9497.POPRF.BlindEvaluate, Rfc9497.POPRF.Batch.BlindEvaluate, Rfc9497.POPRF.Finalize,
    Rfc9497.POPRF.Batch.Finalize, Option.bind_eq_bind, Option.map_bind, Function.comp_def, apply_ite (Option.map _),
    apply_dite (Option.map _), one, Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil]
  exact ⟨rfl, rfl, rfl, rfl⟩

section
variable {x : Blinded G.Scalar E} {P B D : G.Element} (hP : V P) (hB : V B) (hD : V D)
include hB

theorem POPRF.blindEvaluate_one (k info r) : let t := k + POPRF.tweak Γ info
    (Rfc9497.POPRF.BlindEvaluate G Γ.string k B info r).map (fun y => (φ y.1, ⟨y.2.1, y.2.2⟩)) =
      if Proves Γ ok t ⟨Γ.generator, t • Γ.generator, #v[t⁻¹ • φ B], #v[φ B]⟩ r then
        (Context.POPRF.blindEvaluate Γ k #v[φ B] info r).toOption.map fun y => (y.1[0], y.2) else none := by
  have := congrArg (Option.map fun y => (y.1[0], y.2)) (POPRF.blindEvaluate h (B := #v[B]) (by simpa) k info r)
  rw [(one _ _ B _ B info _ _ (0, 0)).2.2.1]
  simpa [apply_ite (Option.map _), Function.comp_def] using this

include hP

theorem VOPRF.blindEvaluate_one (k r) :
    (Rfc9497.VOPRF.BlindEvaluate G Γ.string k P B r).map (fun y => (φ y.1, ⟨y.2.1, y.2.2⟩)) =
      if Proves Γ ok k ⟨Γ.generator, φ P, #v[φ B], #v[k • φ B]⟩ r then
        let y := Context.VOPRF.blindEvaluate Γ ⟨k, φ P⟩ #v[φ B] r; some (y.1[0], y.2) else none := by
  have := congrArg (Option.map fun y => (y.1[0], y.2)) (VOPRF.blindEvaluate h (B := #v[B]) hP (by simpa) k r)
  rw [(one _ _ _ _ B ⟨[], by simp⟩ ⟨[], by simp⟩ _ (0, 0)).1]
  simpa [apply_ite (Option.map _), Function.comp_def] using this

include hD

theorem VOPRF.finalize_one (e : φ B = x.element) (π : Proof G.Scalar) :
    Rfc9497.VOPRF.Finalize G Γ.string x.input x.blind D B P (π.c, π.s) =
      if Checks Γ ok ⟨Γ.generator, φ P, #v[x.element], #v[φ D]⟩ π ∧ ok (x.blind.val⁻¹ • φ D) then
        (Context.VOPRF.finalize Γ #v[x] #v[φ D] (φ P) π).toOption.map (·[0].cast h.Nh) else none := by
  have := congrArg (Option.map (·[0])) (VOPRF.finalize h (xs := #v[x]) (B := #v[B]) (D := #v[D]) hP (by simpa) (by simpa) (by simpa) π)
  rw [(one _ 0 _ _ _ _ x.input _ _).2.1]
  simpa [apply_ite (Option.map _), Function.comp_def] using this

theorem POPRF.finalize_one (e : φ B = x.element) (π : Proof G.Scalar) (info) :
    Rfc9497.POPRF.Finalize G Γ.string x.input x.blind D B (π.c, π.s) info P =
      if Checks Γ ok ⟨Γ.generator, φ P, #v[φ D], #v[x.element]⟩ π ∧ ok (x.blind.val⁻¹ • φ D) then
        (Context.POPRF.finalize Γ #v[x] #v[φ D] π info (φ P)).toOption.map (·[0].cast h.Nh) else none := by
  have := congrArg (Option.map (·[0])) (POPRF.finalize h (xs := #v[x]) (B := #v[B]) (D := #v[D]) hP (by simpa) (by simpa) (by simpa) π info)
  rw [(one _ 0 _ _ _ _ _ _ _).2.2.2]
  simpa [apply_ite (Option.map _), Function.comp_def] using this

end

theorem rejectionSampling (draws i) : (Rfc9497.rejectionSampling G draws i).map (·.map (·.val)) =
    Γ.rejectionSampling .fromOne (fun j => (draws j).map (·.cast h.Ns.symm)) i := by
  refine Option.ext fun y => ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
    clear e; revert i y
    apply Rfc9497.rejectionSampling.partial_correctness
    intro f ih i y e
    rw [Suite.rejectionSampling]
    rcases d : draws i with _ | buf <;> simp only [d] at e
    · cases e; rfl
    simp only [Option.map_some, ← h.deserializeScalar]
    rcases s : G.DeserializeScalar buf with _ | s <;> simp only [s] at e
    · exact ih _ _ e
    · split at e
      · cases e; simp [Option.filter, Range.Contains, *]
      · have := ih _ _ e; simp [Option.filter, Range.Contains, *]
  · revert i y
    apply Suite.rejectionSampling.partial_correctness
    intro f ih i y e
    rw [Rfc9497.rejectionSampling]
    rcases d : draws i with _ | buf <;> simp only [d, Option.map_some, Option.map_none, ← h.deserializeScalar] at e ⊢
    · exact e
    rcases s : G.DeserializeScalar buf with _ | s <;> simp only [s] at e ⊢
    · exact ih _ _ e
    · split <;> simp [Option.filter, Range.Contains, *] at e
      · exact e ▸ rfl
      · exact ih _ _ e

omit h

theorem modes : (Rfc9497.modeOPRF, Rfc9497.modeVOPRF, Rfc9497.modePOPRF) =
    (Mode.oprf.value, Mode.voprf.value, Mode.poprf.value) := rfl

theorem nearPower (p b) : Rfc9497.CloseToPower p b ↔ NearPower p b := by rw [Rfc9497.CloseToPower, sq]

theorem withoutRejection {b} (x : BitVec b) (h) :
    Rfc9497.withoutRejection G b x h = withoutRejection G.Order x.toFin ((nearPower ..).1 h) := rfl

theorem extraLength (h : 1 < G.Order) : Rfc9497.L G = extraLength G.Order := by
  rw [Rfc9497.L, Rfc9497Second.extraLength, Sec1.clog2, if_no (by omega)]; rfl

theorem withExtraBits (h : 1 < G.Order) (random) : let random' := random.map (·.cast (extraLength h))
    Rfc9497.extraRandomBits G random = withExtraBits _ .fromZero natOfBytesBE random' ∧
    (Rfc9497.extraRandomBitsNonzero G random h).map (·.val) = withExtraBits _ .fromOne natOfBytesBE random' := by
  rcases random with _ | buf
  · exact ⟨rfl, rfl⟩
  · have := Nat.mod_lt (natOfBytesBE buf) (show 0 < G.Order - 1 by omega)
    refine ⟨rfl, congrArg some (GF.ext ?_)⟩
    rw [GF.val_ofNat, Nat.mod_eq_of_lt (by exact Nat.add_lt_of_lt_sub this)]; rfl

theorem withinLimit (x : Input) : Rfc9497.WithinLimit x ↔ WithinLimit x := .rfl

end Agree
end Standards.Rfc9497Second
