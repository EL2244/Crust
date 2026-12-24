import EitherKEM.Circuits.HashCircuits
import EitherKEM.Definitions.Assumptions
import Shared.Cryptography.Definitions.Attackers
/-!
# Routines

A reduction prepares a *state* once. After that it answers each query of the attacker by a *routine*: a circuit that
reads the state and the query, asks the reduction's own oracles, and looks things up in tables that are part of the
state. This file has the rules for writing routines and counting their costs. `Staging.lean` turns them into programs.
-/
noncomputable section
namespace EitherKEM
open Classical ShannonKEM.KEM
open ShannonKEM (Bits)
open Complexity (HasCirc IsProj Faithful Idx bit len)

/-! ## Costs -/

/-- What a routine costs. `simp` turns an inequality between costs into four inequalities between numbers. -/
structure Cost where
  /-- Gates and memory accesses. -/
  steps : ℕ := 0
  /-- Queries to the hash function. -/
  hashes : ℕ := 0
  /-- Queries of any other kind. -/
  decaps : ℕ := 0
  /-- The steps that put its tables into memory. They are taken once, however often the routine runs. -/
  stored : ℕ := 0

namespace Cost

instance : Zero Cost := ⟨{}⟩

instance : Add Cost := ⟨fun a b => ⟨a.steps + b.steps, a.hashes + b.hashes, a.decaps + b.decaps, a.stored + b.stored⟩⟩

instance : SMul ℕ Cost := ⟨fun n a => ⟨n * a.steps, n * a.hashes, n * a.decaps, n * a.stored⟩⟩

instance : Preorder Cost where
  le a b := a.steps ≤ b.steps ∧ a.hashes ≤ b.hashes ∧ a.decaps ≤ b.decaps ∧ a.stored ≤ b.stored
  le_refl _ := by omega
  le_trans _ _ _ := by omega

variable (a b : Cost)

@[simp] theorem zero_def : (0 : Cost) = ⟨0, 0, 0, 0⟩ := rfl

@[simp] theorem add_def :
    a + b = ⟨a.steps + b.steps, a.hashes + b.hashes, a.decaps + b.decaps, a.stored + b.stored⟩ := rfl

@[simp] theorem smul_def (n : ℕ) : n • a = ⟨n * a.steps, n * a.hashes, n * a.decaps, n * a.stored⟩ := rfl

@[simp] theorem le_iff {a b : Cost} :
    a ≤ b ↔ a.steps ≤ b.steps ∧ a.hashes ≤ b.hashes ∧ a.decaps ≤ b.decaps ∧ a.stored ≤ b.stored := Iff.rfl

/-- The cost of `n` gates. -/
@[simp] def gates (n : ℕ) : Cost := { steps := n }

/-- The cost of one query. -/
def query (I : QuantumInterface) (k : I.Kind) : Cost := if k = I.hash then { hashes := 1 } else { decaps := 1 }

/-- The cost of a table with `n` entries, in which an address and a word have `width` bits together. -/
@[simp] def table (n width : ℕ) : Cost := { steps := width + 2, stored := n * (width + 2) }

end Cost

/-! ## Tables -/

section
variable {ι X Y : Type} {l : List ι} {address : ι → X} {word : ι → Y} {x : X}

/-- The word of the first entry with the address `x`, if there is one. -/
def lookup (entries : List ι) (address : ι → X) (word : ι → Y) (x : X) : Option Y :=
  (entries.find? fun i => address i = x).map word

@[simp] theorem lookup_nil : lookup [] address word x = none := rfl

theorem lookup_cons (i : ι) [Decidable (address i = x)] :
    lookup (i :: l) address word x = if address i = x then some (word i) else lookup l address word x := by
  by_cases found : address i = x <;> simp [lookup, found]

theorem lookup_eq_none : lookup l address word x = none ↔ ∀ i ∈ l, address i ≠ x := by simp [lookup]

theorem lookup_isSome : (lookup l address word x).isSome ↔ ∃ i ∈ l, address i = x := by simp [lookup]

theorem exists_of_lookup_eq_some {y : Y} (h : lookup l address word x = some y) :
    ∃ i ∈ l, address i = x ∧ word i = y := by
  obtain ⟨i, found, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨i, List.mem_of_find?_eq_some found, by simpa using List.find?_some found, rfl⟩

end

variable {I : QuantumInterface} {S S' A B X Y Z : Type} [Wired S] [Wired S'] [Wired A] [Wired B] [Wired X] [Wired Y]
  [Wired Z] {c d e : Cost} {n : ℕ}

/-- The first bit of an optional value says whether it is there. -/
@[fun_prop] theorem isProj_isSome {f : X → Option Y} (h : IsProj f) : IsProj fun x => (f x).isSome := fun j => by
  have same (x) : bit j (f x).isSome = bit (α := Option Y) (Sum.inl ()) (f x) := by cases f x <;> rfl
  rw [funext same]
  exact h _

theorem hasCirc_getD : HasCirc (fun p : Option Y × Y => p.1.getD p.2) (len Y * 2) := by
  refine .of_bits fun j => ?_
  have first (i : Idx (Option Y)) : IsProj fun p : Option Y × Y => bit i p.1 := IsProj.id.fst.bit i
  have absent := (first (Sum.inl ())).op (fun there b => if there = 1 then 0 else b) (IsProj.id.snd.bit j)
  refine (((first (Sum.inr j)).hasCirc (s := 0)).op (· + ·) absent).congr ?_
  rintro ⟨_ | y, y'⟩
  exacts [(zero_add (bit j y')).symm, (add_zero (bit j y)).symm]

/-! ## Routines -/

/-- `Routine I f c`: at the cost `c`, a reduction with the oracles `O` and the state `s` computes `f O s x` from `x`. -/
inductive Routine (I : QuantumInterface) : ∀ {X Y : Type} [Wired X] [Wired Y], (I.Oracles → S → X → Y) → Cost → Prop
  | circuit {X Y : Type} [Wired X] [Wired Y] {f : S → X → Y} {n : ℕ} :
    HasCirc (fun p : S × X => f p.1 p.2) n → Routine I (fun _ => f) (.gates n)
  | query (k : I.Kind) [Finite (I.Query k)] [Finite (I.Answer k)] : Routine I (fun O _ => O k) (.query I k)
  | table {ι X Y : Type} [Wired X] [Faithful X] [Wired Y] (entries : List ι) {address : S → ι → X} {word : S → ι → Y} :
    (∀ i, IsProj (address · i)) → (∀ i, IsProj (word · i)) →
    Routine I (fun _ s => lookup entries (address s) (word s)) (.table entries.length (len X + len Y))
  | comp {X Y Z : Type} [Wired X] [Wired Y] [Wired Z] {g : I.Oracles → S → Y → Z} {f : I.Oracles → S → X → Y}
    {c d : Cost} : Routine I g d → Routine I f c → Routine I (fun O s x => g O s (f O s x)) (c + d)
  | prodMk {X Y Z : Type} [Wired X] [Wired Y] [Wired Z] {f : I.Oracles → S → X → Y} {g : I.Oracles → S → X → Z}
    {c d : Cost} : Routine I f c → Routine I g d → Routine I (fun O s x => (f O s x, g O s x)) (c + d)
  | mono {X Y : Type} [Wired X] [Wired Y] {f : I.Oracles → S → X → Y} {c d : Cost} :
    Routine I f c → c ≤ d → Routine I f d

namespace Routine
variable {f f' : I.Oracles → S → X → Y}

theorem congr (h : Routine I f c) (same : ∀ O s x, f' O s x = f O s x) : Routine I f' c := by
  rwa [funext fun O => funext fun s => funext (same O s)]

/-- Wiring is free. -/
theorem wires {f : S → X → Y} (h : IsProj fun p : S × X => f p.1 p.2) : Routine I (fun _ => f) 0 :=
  circuit (h.hasCirc (s := 0))

theorem input : Routine I (fun _ (_ : S) (x : X) => x) 0 := wires IsProj.id.snd

theorem state {w : S → Y} (h : IsProj w) : Routine I (fun _ s (_ : X) => w s) 0 := wires (h.comp IsProj.id.fst)

/-- A circuit after a routine. -/
theorem map (h : Routine I f c) {g : Y → Z} (hg : HasCirc g n) :
    Routine I (fun O s x => g (f O s x)) (c + .gates n) :=
  (circuit (f := fun _ => g) (hg.comp_proj IsProj.id.snd)).comp h

/-- Wiring after a routine. -/
theorem proj (h : Routine I f c) {g : Y → Z} (hg : IsProj g) : Routine I (fun O s x => g (f O s x)) c :=
  (h.map (hg.hasCirc (s := 0))).mono (by simp)

/-- Wiring before a routine. -/
theorem comp_proj {g : I.Oracles → S → Y → Z} (h : Routine I g c) {w : S → X → Y}
    (hw : IsProj fun p : S × X => w p.1 p.2) : Routine I (fun O s x => g O s (w s x)) c :=
  (h.comp (wires hw)).mono (by simp)

/-- Compute `f` once, and go on with the input and the result. -/
theorem share {g : I.Oracles → S → X × Y → Z} (hf : Routine I f c) (hg : Routine I g d) :
    Routine I (fun O s x => g O s (x, f O s x)) (c + d) := (hg.comp (input.prodMk hf)).mono (by simp)

/-- Both branches are computed, and one is selected. -/
theorem ite {p : I.Oracles → S → X → Prop} [∀ O s x, Decidable (p O s x)]
    (hp : Routine I (fun O s x => decide (p O s x)) c) (hf : Routine I f d) (hf' : Routine I f' e) :
    Routine I (fun O s x => if p O s x then f O s x else f' O s x) (c + (d + e) + .gates (3 * len Y)) := by
  have select : HasCirc (fun q : Bool × Y × Y => if q.1 = true then q.2.1 else q.2.2) (3 * len Y) :=
    (HasCirc.ifThenElse (u := 0) (s := 0) (t := 0) (IsProj.id.fst.hasCirc.congr (by simp)) IsProj.id.snd.fst.hasCirc
      IsProj.id.snd.snd.hasCirc).mono (by omega)
  exact ((hp.prodMk (hf.prodMk hf')).map select).congr (by simp)

/-- An optional value, or else `f`. -/
theorem getD {g : I.Oracles → S → X → Option Y} (hg : Routine I g c) (hf : Routine I f d) :
    Routine I (fun O s x => (g O s x).getD (f O s x)) (c + d + .gates (len Y * 2)) := (hg.prodMk hf).map hasCirc_getD

/-- One look-up decides whether `x` is one of the strings `address s i`. -/
theorem member {ι : Type} [Fintype ι] [Faithful X] {address : S → ι → X} [∀ s x, Decidable (∃ i, address s i = x)]
    (h : ∀ i, IsProj (address · i)) :
    Routine I (fun _ s x => decide (∃ i, address s i = x)) (.table (Fintype.card ι) (len X)) :=
  (((table Finset.univ.toList (word := fun _ _ => ()) h fun _ => .const ()).proj (isProj_isSome .id)).congr
    fun _ _ _ => Bool.eq_iff_iff.2 (by simp [lookup_isSome])).mono (by simp)

/-- A routine for a part of the state. -/
theorem comap (h : Routine I f c) {part : S' → S} (wired : IsProj part) : Routine I (fun O s => f O (part s)) c := by
  induction h with
  | circuit h => exact circuit (h.comp_proj ((wired.comp IsProj.id.fst).prodMk IsProj.id.snd))
  | query k => exact query k
  | table entries address word => exact table entries (fun i => (address i).comp wired) fun i => (word i).comp wired
  | comp _ _ second first => exact second.comp first
  | prodMk _ _ first second => exact first.prodMk second
  | mono _ le h => exact h.mono le

/-! ## The queries of the reductions -/

variable {P : Params} {CT V : Type} {h price : ℕ}

theorem hash : Routine (queries P CT V h price) (X := Bits P.HashInput) (Y := Bits (Fin 1088))
    (fun O (_ : S) => O .hash) { hashes := 1 } :=
  (@query S _ (queries P CT V h price) .hash (inferInstanceAs (Finite P.HashInput))
    (inferInstanceAs (Finite (Fin 1088)))).mono (le_of_eq (ite_eq_left rfl))

theorem decaps [Finite CT] [Finite V] : Routine (queries P CT V h price) (X := Bits CT)
    (Y := Bits (V ⊕ Fin P.keyLength)) (fun O (_ : S) => O .decaps) { decaps := 1 } :=
  (@query S _ (queries P CT V h price) .decaps (inferInstanceAs (Finite CT))
    (inferInstanceAs (Finite (V ⊕ Fin P.keyLength)))).mono (le_of_eq (ite_eq_right Request.noConfusion))

/-- A query of a solver to its own random function. -/
theorem random : Routine randomFunction (X := Bits (Fin (3 * 1088))) (Y := Bits (Fin 1088))
    (fun O (_ : S) => O ()) { hashes := 1 } := (query (I := randomFunction) ()).mono (le_of_eq (ite_eq_left rfl))

end Routine

/-- A circuit that calls a routine is a routine. -/
theorem HashCircuit.routine {f : (A → B) → X → Y} {gates calls : ℕ} (h : HashCircuit f gates calls)
    {H : I.Oracles → S → A → B} (hH : Routine I H c) : Routine I (fun O s => f (H O s)) (.gates gates + calls • c) := by
  induction h with
  | circuit h => exact (Routine.input.map h).mono (by simp)
  | call h => exact (hH.comp (Routine.input.proj h)).mono (by simp)
  | share _ _ first second => exact (first.share second).mono (by simp [Nat.add_mul]; omega)
  | mono _ gates calls h =>
    have more (k) := Nat.mul_le_mul_right k calls
    exact h.mono ⟨Nat.add_le_add gates (more _), Nat.add_le_add le_rfl (more _), Nat.add_le_add le_rfl (more _),
      Nat.add_le_add le_rfl (more _)⟩

end EitherKEM
