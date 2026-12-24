import Isa.AbiExtract
import Isa.AbiPublic
import Isa.ReachTables
/-! # The comparison of an entry's contracts with the calling convention, by tables -/
namespace Isa.Kernel
open Isa Isa.Sym Isa.Core Isa.X86

def Places := Trie Val × Trie (Trie Val)

def Places.get (t : Places) : Place → Option Val
  | .reg l => t.1.get l
  | .cell b k => (t.2.get b).bind (·.get k)

def Places.set (t : Places) (v : Val) : Place → Places
  | .reg l => (t.1.set l v, t.2)
  | .cell b k => (t.1, t.2.set b (((t.2.get b).getD .nil).set k v))

def placeTable : List (Place × Val) → Places
  | [] => (.nil, .nil)
  | e :: r => (placeTable r).set e.2 e.1

theorem get_placeTable : ∀ (l : List (Place × Val)) (P : Place), (placeTable l).get P = l.lookup P
  | [], P => by cases P <;> simp [placeTable, Places.get]
  | (Q, v) :: r, P => by
    rw [placeTable, List.lookup_cons, ← get_placeTable r P]
    generalize placeTable r = t
    cases P <;> cases Q <;> simp only [Places.get, Places.set, Trie.get_set]
    · rename_i a b; by_cases h : a = b <;> simp [h, beq_false_of_ne]
    · rfl
    · rfl
    · rename_i a k b j
      by_cases h : a = b
      · subst h
        by_cases e : k = j
        · simp [e]
        · cases t.2.get a <;> simp [e, beq_false_of_ne]
      · simp [h, beq_false_of_ne]

def knownT (c : Contract) (before : Place → Known) : Val → Known
  | .c v => .c v
  | .ptr b o => .ptr b o
  | .code i => .code i
  | .inp i => match c.inTable.get i with
    | some P => before P
    | none => .unknown
  | .low i hi => match (c.inTable.get i).map before with
    | some (.init P) | some (.low P _) => .low P hi
    | _ => .unknown
  | _ => .unknown

theorem knownT_eq : knownT = Contract.known := by
  funext c b v; cases v <;> simp only [knownT, Contract.known, Contract.get_inTable] <;> rfl

def afterT (c : Contract) (before : Place → Known) (P : Place) : Known :=
  match (placeTable c.post).get P with
  | some v => knownT c before v
  | none => before P

theorem afterT_eq : afterT = Contract.after := by
  funext c b P; simp only [afterT, Contract.after, get_placeTable, knownT_eq]; rfl

def fresh : List Nat → Trie Unit → Bool
  | [], _ => true
  | i :: r, t => (t.get i).isNone && fresh r (t.set i ())

theorem fresh_iff : ∀ (l : List Nat) (t : Trie Unit), fresh l t = true ↔ l.Nodup ∧ ∀ i ∈ l, t.get i = none
  | [], _ => by simp [fresh]
  | i :: r, t => by
    simp only [fresh, Bool.and_eq_true, Option.isNone_iff_eq_none, fresh_iff r, Trie.get_set, List.nodup_cons, List.forall_mem_cons]
    constructor
    · rintro ⟨a, b, c⟩
      refine ⟨⟨fun h => by simpa using c i h, b⟩, a, fun j hj => ?_⟩
      have := c j hj
      split at this
      · cases this
      · exact this
    · rintro ⟨⟨a, b⟩, c, d⟩
      exact ⟨c, b, fun j hj => by rw [if_neg (fun (e : j = i) => a (e ▸ hj))]; exact d j hj⟩

def distinctT (l : List (Place × Val)) : Bool := fresh (l.filterMap (·.2.inp?)) .nil

theorem distinctT_eq : distinctT = inpsDistinct := by
  funext l; rw [Bool.eq_iff_iff, distinctT, fresh_iff]; simp [inpsDistinct]

open Lean Elab in
/-- The value of a definition, with the functions above in the places of those that search lists. -/
elab "by_tables% " n:ident : term => do
  let d ← getConstInfoDefn (← realizeGlobalConstNoOverload n)
  return d.value.replace fun
    | .const c _ => ([(``Contract.after, ``afterT), (``Contract.known, ``knownT), (``inpsDistinct, ``distinctT)].lookup c).map mkConst
    | _ => none

def abiByTables : Sig → Nat → Nat → Nat → Contract → Contract → Bool := by_tables% abiCheck

def publicByTables : Sig → Nat → Nat → Nat → Contract → Contract → Bool := by_tables% abiCheckP

theorem abi_eq : abiByTables = abiCheck := by unfold abiByTables; rw [afterT_eq, knownT_eq, distinctT_eq]; rfl
theorem public_eq : publicByTables = abiCheckP := by unfold publicByTables; rw [afterT_eq, knownT_eq, distinctT_eq]; rfl

def wireT (g : Sig) (nD : Nat) (c1 c2 : Contract) (i : Nat) : Val :=
  match c2.inTable.get i with
  | none => .any
  | some P =>
    if P.own nD || (!g.alias && c1.pre.any (·.1 == P)) then
      match (placeTable c1.post).get P with
      | some v => v
      | none => ((placeTable c1.pre).get P).getD .any
    else .any

def wiringT (g : Sig) (nD : Nat) (c1 c2 : Contract) (n : Nat) : Wiring :=
  ⟨(List.range n).map fun i => (wireT g nD c1 c2 i).data, g.cells nD false c1.pre, g.cells nD true c2.post,
    ((c2.post.lookup (.reg Isa.rax)).getD .any).data⟩

theorem wiringT_eq : wiringT = wiring := by
  have b : wireT = wire := by
    funext g nD c1 c2 i; simp only [wireT, wire, get_placeTable, Contract.get_inTable]; rfl
  funext g nD c1 c2 n; simp only [wiringT, wiring, b]

def restT (p : Program) (e : Entry) (f2 : Fn) (w : Wiring) (r : Nat) (c1 c2 : Contract) : Bool :=
  abiByTables e.sig p.data.length e.m r c1 c2 && decide (wiringT e.sig p.data.length c1 c2 f2.nIn = w)

theorem restT_eq : restT = Entry.rest := by
  unfold restT; rw [abi_eq, wiringT_eq]; rfl

set_option maxRecDepth 100000 in
kernelize restT

kernelize wiringT
noncomputable def _root_.Isa.abiCheck.k2 := abiByTables.k
theorem _root_.Isa.abiCheck.k2_eq : abiCheck.k2 = abiCheck := abiByTables.k_eq.trans abi_eq
noncomputable def _root_.Isa.wiring.k2 := wiringT.k
theorem _root_.Isa.wiring.k2_eq : wiring.k2 = wiring := wiringT.k_eq.trans wiringT_eq

set_option maxRecDepth 100000 in
kernelize publicByTables
noncomputable def _root_.Isa.abiCheckP.k := publicByTables.k
theorem _root_.Isa.abiCheckP.k_eq : abiCheckP.k = abiCheckP := publicByTables.k_eq.trans public_eq

theorem checkAt_of {p : Program} {e : Entry} {f1 f2 w r c1 c2}
    (h1 : Sym.check p (e.jobs p.data.length r).1 = some (c1, f1)) (h2 : Sym.check p (e.jobs p.data.length r).2 = some (c2, f2))
    (h : restT.k p e f2 w r c1 c2 = true) : e.checkAt p f1 f2 w r = true :=
  Entry.checkAt_of h1 h2 (by rwa [restT.k_eq, restT_eq, ← Entry.rest.k_eq] at h)

end Isa.Kernel
