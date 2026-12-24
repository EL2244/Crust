import NoAdvice.Method.FastTime
import NoAdvice.PublicKeys.Setup

/-! # Key encapsulation with a puncturable secret key

The secret key can be punctured at a capsule. The punctured key opens all other capsules, and the session key of that
one still looks uniform. So a reduction can answer the adversary's queries itself, and no oracles are needed.

This file has the notion and two ways of changing such a scheme: writing everything as strings of one length, and
letting the keys carry a random public string on which the scheme depends. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
open scoped NoAdvice.ContextFirst
namespace NoAdvice
open Fast Pke Unif

/-- Secret keys Ω, public keys PK, the sender's coins R, capsules C, punctured keys L and session keys K. -/
structure Puncturable (Ω PK R C L K : Type) : Type where
  key : Ω → PK
  encap : PK × R → C × K
  decap : Ω × C → K
  puncture : Ω × C → L
  decapOff : L × C → K
  off : ∀ ω c q, q ≠ c → decapOff (puncture (ω, c), q) = decap (ω, q)

/-- A way of writing the elements of X as strings of B bits. -/
structure Spelling (X : Type) (B : ℕ) : Type where
  write : X → V B
  read : V B → X
  back : ∀ x, read (write x) = x

namespace Puncturable

/-- Keys, coins and capsules are strings of B bits, and punctured keys have one bit more. -/
abbrev OnStrings (B : ℕ) (K : Type) : Type := Puncturable (V B) (V B) (V B) (V B) (F2 × V B) K

section One
variable {Ω PK R C L K : Type} (E : Puncturable Ω PK R C L K)

/-- The public key, the capsule, and the secret key punctured at it. -/
def shown (p : Ω × R) : PK × C × L :=
  (E.key p.1, (E.encap (E.key p.1, p.2)).1, E.puncture (p.1, (E.encap (E.key p.1, p.2)).1))

/-- The sender's session key. -/
def session (p : Ω × R) : K := (E.encap (E.key p.1, p.2)).2

/-- The secret key ω opens some honest capsule wrongly. -/
def Fails (ω : Ω) : Prop := ∃ r, E.decap (ω, (E.encap (E.key ω, r)).1) ≠ E.session (ω, r)

/-- Everything is written as strings of B bits. A string that is not the spelling of a capsule has the session key 0,
and puncturing at it keeps the whole secret key. -/
def onStrings [Zero K] {B : ℕ} (secret : V B → Ω) (coins : V B → R) (pk : Spelling PK B) (c : Spelling C B)
    (l : Spelling L B) : OnStrings B K where
  key ω := pk.write (E.key (secret ω))
  encap p := (c.write (E.encap (pk.read p.1, coins p.2)).1, (E.encap (pk.read p.1, coins p.2)).2)
  decap p := if c.write (c.read p.2) = p.2 then E.decap (secret p.1, c.read p.2) else 0
  puncture p := if c.write (c.read p.2) = p.2 then (0, l.write (E.puncture (secret p.1, c.read p.2))) else (1, p.1)
  decapOff p := if c.write (c.read p.2) = p.2 then
    if p.1.1 = 0 then E.decapOff (l.read p.1.2, c.read p.2) else E.decap (secret p.1.2, c.read p.2) else 0
  off ω x q ne := ite_congr rfl (fun hq => by
    by_cases hx : c.write (c.read x) = x
    · simpa [hx, l.back] using
        E.off (secret ω) (c.read x) (c.read q) fun eq => ne (hq.symm.trans ((congrArg _ eq).trans hx))
    · simp [hx]) fun _ => rfl

/-- All the keys carry a string y, and the scheme `E y` is used. -/
def publish {Y : Type} (E : Y → Puncturable Ω PK R C L K) : Puncturable (Y × Ω) (Y × PK) R C (Y × L) K where
  key ω := (ω.1, (E ω.1).key ω.2)
  encap p := (E p.1.1).encap (p.1.2, p.2)
  decap p := (E p.1.1).decap (p.1.2, p.2)
  puncture p := (p.1.1, (E p.1.1).puncture (p.1.2, p.2))
  decapOff p := (E p.1.1).decapOff (p.1.2, p.2)
  off ω := (E ω.1).off ω.2

end One

variable {α : Type} {e : α → Unif.Tree} {Ω PK R C L K : α → Type} [∀ a, Coded (Ω a)] [∀ a, Coded (PK a)]
  [∀ a, Coded (R a)] [∀ a, Coded (C a)] [∀ a, Coded (L a)] [∀ a, Coded (K a)]
  {E : ∀ a, Puncturable (Ω a) (PK a) (R a) (C a) (L a) (K a)}

/-! ## Running time -/

variable (e E) in
/-- The five algorithms run in polynomial time. -/
structure Runs : Prop where
  key : PTime (ext e Ω) fun p => (E p.1).key p.2
  encap : PTime (ext e fun a => PK a × R a) fun p => (E p.1).encap p.2
  decap : PTime (ext e fun a => Ω a × C a) fun p => (E p.1).decap p.2
  puncture : PTime (ext e fun a => Ω a × C a) fun p => (E p.1).puncture p.2
  decapOff : PTime (ext e fun a => L a × C a) fun p => (E p.1).decapOff p.2

theorem Runs.pull {α' : Type} {e' : α' → Unif.Tree} (h : Runs e E) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Runs e' fun a => E (φ a) :=
  ⟨ptime_along h.key φ hφ, ptime_along h.encap φ hφ, ptime_along h.decap φ hφ, ptime_along h.puncture φ hφ,
    ptime_along h.decapOff φ hφ⟩

/-- A scheme that is defined where a test passes extends to all parameters. Elsewhere it outputs zeros. -/
theorem Runs.exists_extension {Q : α → Prop} [∀ a, Zero (PK a)] [∀ a, Zero (C a)] [∀ a, Zero (L a)] [∀ a, Zero (K a)]
    {E : ∀ a : {a // Q a}, Puncturable (Ω a) (PK a) (R a) (C a) (L a) (K a)} (h : Runs (sub e Q) E) (hQ : PDec e Q)
    (zero : PTime e fun a => ((0 : PK a), (0 : L a), (0 : C a), (0 : K a))) :
    ∃ E' : ∀ a, Puncturable (Ω a) (PK a) (R a) (C a) (L a) (K a), Runs e E' ∧ ∀ a : {a // Q a}, E' a = E a := by
  classical
  obtain ⟨key, h₁, key_eq, -⟩ := ptime_or_zero (X := Ω) (Y := PK) (fun a => (E a).key) hQ h.key zero.fst
  obtain ⟨encap, h₂, encap_eq, -⟩ := ptime_or_zero (X := fun a => PK a × R a) (Y := fun a => C a × K a)
    (fun a => (E a).encap) hQ h.encap zero.snd.snd
  obtain ⟨decap, h₃, decap_eq, decap_zero⟩ := ptime_or_zero (X := fun a => Ω a × C a) (Y := K)
    (fun a => (E a).decap) hQ h.decap zero.snd.snd.snd
  obtain ⟨puncture, h₄, puncture_eq, -⟩ := ptime_or_zero (X := fun a => Ω a × C a) (Y := L)
    (fun a => (E a).puncture) hQ h.puncture zero.snd.fst
  obtain ⟨off, h₅, off_eq, off_zero⟩ := ptime_or_zero (X := fun a => L a × C a) (Y := K)
    (fun a => (E a).decapOff) hQ h.decapOff zero.snd.snd.snd
  refine ⟨fun a => ⟨key a, encap a, decap a, puncture a, off a, ?_⟩, ⟨h₁, h₂, h₃, h₄, h₅⟩, fun ⟨a, pass⟩ => ?_⟩
  · by_cases pass : Q a
    · rw [off_eq a pass, puncture_eq a pass, decap_eq a pass]
      exact (E ⟨a, pass⟩).off
    · rw [off_zero a pass, decap_zero a pass]
      exact fun _ _ _ _ => rfl
  · simp only [key_eq a pass, encap_eq a pass, decap_eq a pass, puncture_eq a pass, off_eq a pass]

theorem Runs.publish {Y : α → Type} [∀ a, Coded (Y a)] {E : ∀ a, Y a → Puncturable (Ω a) (PK a) (R a) (C a) (L a) (K a)}
    (h : Runs (ext e Y) fun p => E p.1 p.2) : Runs e fun a => publish (E a) := by
  obtain ⟨_, _, _, _, _⟩ := h
  unfold Puncturable.publish
  constructor <;> ptime

/-! ## Correctness and security -/

variable [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] [∀ a, Finite (R a)] [∀ a, Nonempty (R a)]
  [∀ a, Finite (K a)] [∀ a, Nonempty (K a)]

variable (e E) in
/-- Keys that fail are negligible, and to algorithms the session key looks uniform beside what is shown. -/
structure Works [HasInput α] : Prop where
  correct : Negligible e fun a => (unif (Ω a)).pr (E a).Fails
  secure : Secure e (fun a => law fun p => ((E a).shown p, (E a).session p))
    fun a => law fun p : (Ω a × R a) × K a => ((E a).shown p.1, p.2)

omit [∀ a, Coded (Ω a)] [∀ a, Coded (R a)] in
/-- If the scheme works for the good public strings, and nearly all are good, then it works with a random one. The
reduction draws the string, and does not check that it is good. -/
theorem Works.publish [HasInput α] {Y : α → Type} [∀ a, Coded (Y a)] [∀ a, Finite (Y a)] [∀ a, Nonempty (Y a)]
    (E : ∀ a, Y a → Puncturable (Ω a) (PK a) (R a) (C a) (L a) (K a)) {good : (Σ a, Y a) → Prop}
    (h : Works (sub (ext e Y) good) fun p => E p.1.1 p.1.2)
    (rare : Negligible e fun a => (unif (Y a)).pr fun y => ¬good ⟨a, y⟩) (hY : Coins e Y) :
    Works e fun a => publish (E a) where
  correct := (Negligible.pr_unless (E := fun a ω => (E a ω.1).Fails ω.2) good rare h.correct hY).mono fun _ =>
    Law.pr_mono _ fun _ fails _ => fails
  secure := by
    have drawn := Secure.bind_unless (e := e)
      (μ := fun a y => law fun p : Ω a × R a =>
        ((Puncturable.publish (E a)).shown ((y, p.1), p.2), (E a y).session p))
      (ν := fun a y => law fun p : (Ω a × R a) × K a => ((Puncturable.publish (E a)).shown ((y, p.1.1), p.1.2), p.2))
      good rare (h.secure.map fun p v => (((p.1.2, v.1.1), v.1.2.1, p.1.2, v.1.2.2), v.2)) hY
    refine drawn.congr (fun a => ?_) fun a => ?_
    · exact (law_equiv (Equiv.prodAssoc ..).symm _).symm.trans (law_prod _)
    · let regroup : Y a × (Ω a × R a) × K a ≃ ((Y a × Ω a) × R a) × K a :=
        ⟨fun (y, (ω, r), k) => (((y, ω), r), k), fun (((y, ω), r), k) => (y, (ω, r), k), fun _ => rfl, fun _ => rfl⟩
      exact (law_equiv regroup _).symm.trans (law_prod _)

/-- The elements of X are written as strings of B bits, and read back, in polynomial time. A uniform string is read as a
uniform element. -/
def FitsIn (e : α → Unif.Tree) (X : α → Type) [∀ a, Coded (X a)] [∀ a, Finite (X a)] [∀ a, Nonempty (X a)] (B : α → ℕ) :
    Prop :=
  ∃ (write : ∀ a, X a → V (B a)) (read : ∀ a, V (B a) → X a),
    PTime (ext e X) (fun p => write p.1 p.2) ∧ PTime (ext e fun a => V (B a)) (fun p => read p.1 p.2) ∧
    (∀ a x, read a (write a x) = x) ∧ ∀ a, law (read a) = unif _

/-- A scheme whose keys, coins and capsules fit in B bits gives one on strings, which works wherever the first does. -/
theorem Runs.exists_onStrings [∀ a, Finite (PK a)] [∀ a, Nonempty (PK a)] [∀ a, Finite (C a)] [∀ a, Nonempty (C a)]
    [∀ a, Finite (L a)] [∀ a, Nonempty (L a)] [∀ a, Zero (K a)] {B : α → ℕ} (runs : Runs e E) (hΩ : FitsIn e Ω B)
    (hPK : FitsIn e PK B) (hR : FitsIn e R B) (hC : FitsIn e C B) (hL : FitsIn e L B)
    (zero : PTime e fun a => (0 : K a)) :
    ∃ E' : ∀ a, OnStrings (B a) (K a), Runs e E' ∧
      ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) →
        (Works e' fun x => E (ψ x)) → Works e' fun x => E' (ψ x) := by
  obtain ⟨_, secret, -, _, -, secrets⟩ := hΩ
  obtain ⟨_, coin, -, _, -, coins⟩ := hR
  obtain ⟨pk, pk', hpk, _, pk_back, -⟩ := hPK
  obtain ⟨c, c', hc, _, c_back, -⟩ := hC
  obtain ⟨l, l', hl, _, l_back, -⟩ := hL
  refine ⟨fun a => (E a).onStrings (secret a) (coin a) ⟨pk a, pk' a, pk_back a⟩ ⟨c a, c' a, c_back a⟩
    ⟨l a, l' a, l_back a⟩, ?_, fun {γ _ e'} ψ hψ works => ⟨works.correct.mono fun x => ?_, ?_⟩⟩
  · obtain ⟨_, _, _, _, _⟩ := runs
    unfold onStrings
    constructor <;> ptime
  · rw [← pr_of_unif (secrets (ψ x))]
    refine Law.pr_mono _ fun ω ⟨r, wrong⟩ => ⟨coin _ r, ?_⟩
    simpa only [onStrings, session, pk_back, c_back, ite_true] using wrong
  have := ptime_along hpk ψ hψ
  have := ptime_along hc ψ hψ
  have := ptime_along hl ψ hψ
  have both (x) := law_pair_unif (secrets (ψ x)) fun _ => coins (ψ x)
  refine (works.secure.map fun x v => ((pk (ψ x) v.1.1, c (ψ x) v.1.2.1, (0 : F2), l (ψ x) v.1.2.2), v.2)).congr
    (fun x => ?_) fun x => ?_
  · rw [law_map, ← law_comp (both x)]
    simp only [onStrings, session, shown, pk_back, c_back, ite_true]
  · rw [law_map, ← law_comp_fst fun _ => both x]
    simp only [onStrings, shown, pk_back, c_back, ite_true]

end Puncturable
end NoAdvice
