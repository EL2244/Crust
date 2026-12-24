import Isa.Realizable
import Isa.AbiLemmas
import Isa.Sym.MemSound
/-!
# The premises of a contract can be met

Base `b` lies at `2^33 (b + 1)` plus its residue, instruction `i` at address `i`; registers and cells hold what the
precondition names.
-/
namespace Isa.Witness
open Isa Isa.Core Isa.X86 Isa.Sym

def bases (p : Program) (c : Contract) (b : Nat) : W := BitVec.ofNat 64 (2 ^ 33 * (b + 1) + residue p.data.length c.aligns b)

def envOf (p : Program) (c : Contract) : Env :=
  ⟨fun a => (p.code[a.toNat]?).map (·, a + 1), fun | .code i => BitVec.ofNat 64 i | .data j => bases p c j⟩

def wordOf (env : Env) (β : Nat → W) (x : List W) : Val → W
  | .c v => v
  | .ptr b o => β b + o
  | .code i => env.sym (.code i)
  | .inp i => x.getD i 0
  | .low i hi => lowWith (x.getD i 0) hi
  | _ => 0

def at' (p : Program) (c : Contract) (x : List W) (pl : Place) : W :=
  wordOf (envOf p c) (bases p c) x ((c.pre.lookup pl).getD .any)

def memOf (p : Program) (c : Contract) (x : List W) : Mem := fun a =>
  let b := a.toNat / 2 ^ 33 - 1
  let o := a.toNat - (bases p c b).toNat
  if b < p.data.length then byteOf (p.data.getD b default).words o else byteOf [at' p c x (.cell b (o / 8))] (o % 8)

def stateOf (p : Program) (c : Contract) (x : List W) : State :=
  ⟨fun l => at' p c x (.reg l), memOf p c x, BitVec.ofNat 64 c.entry⟩

theorem wordOf_is (env β x) (v : Val) : v.Is env β x [] (wordOf env β x v) := by
  cases v <;> simp [Val.Is, wordOf]

theorem residue_lt (nD aligns b) : residue nD aligns b < 2 ^ 32 := by
  unfold residue; split
  · decide
  · exact Nat.mod_lt _ (by decide)

theorem distinct_spec : ∀ {l : List Nat} {t : Trie Unit}, distinct l t = true → (∀ k ∈ l, t.get k = none) ∧ l.Nodup
  | [], _, _ => ⟨fun _ h => (nomatch h), List.nodup_nil⟩
  | k :: r, t, h => by
    simp only [distinct, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨a, b⟩ := distinct_spec h.2
    have ne : ∀ j ∈ r, j ≠ k ∧ t.get j = none := fun j hj => by
      have := a j hj
      rw [Trie.get_set] at this
      split at this
      · cases this
      · rename_i c; exact ⟨c, this⟩
    refine ⟨fun j hj => ?_, List.nodup_cons.2 ⟨fun m => (ne k m).1 rfl, b⟩⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact h.1
    · exact (ne j hj).2

theorem lookup_of_distinct : ∀ {l : List (Place × Val)} {e}, ((l.map (·.1)).map (·.key)).Nodup → e ∈ l → l.lookup e.1 = some e.2
  | (a, v) :: r, e, n, m => by
    simp only [List.map_cons, List.nodup_cons] at n
    rw [List.lookup_cons]
    rcases List.mem_cons.1 m with rfl | m
    · simp
    · have : (e.1 == a) = false := by
        rw [beq_eq_false_iff_ne]
        intro q
        exact n.1 (q ▸ List.mem_map_of_mem (List.mem_map_of_mem m))
      rw [this]
      exact lookup_of_distinct n.2 m

/-- A contract that passes the test `realizable` has an environment in which the program is loaded, addresses that meet its
layout, and for every list of inputs a state that meets its precondition. -/
theorem realizable_met {p : Program} {c : Contract} (h : realizable p c = true) :
    ∃ env β, Loaded env p ∧ Layout env p c β ∧ ∀ x, ∃ s, c.Pre env p β x s := by
  simp only [realizable, realizableParts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hc, hd⟩, hD⟩, hr⟩, ha⟩, hp⟩, hn⟩ := h
  have base : ∀ b, b < 2 ^ 30 → (bases p c b).toNat = 2 ^ 33 * (b + 1) + residue p.data.length c.aligns b := fun b hb => by
    have := residue_lt p.data.length c.aligns b
    rw [bases, BitVec.toNat_ofNat]; omega
  have data : ∀ j d, p.data[j]? = some d → j < p.data.length ∧ 2 ^ 33 % d.align = 0 ∧ d.size ≤ 2 ^ 32 := fun j d e =>
    ⟨(List.getElem?_eq_some_iff.1 e).1, hD d (List.mem_of_getElem? e)⟩
  have small : ∀ r ∈ c.all p, r.base < 2 ^ 30 ∧ r.hi ≤ 2 ^ 32 := fun r m => by
    rcases List.mem_append.1 m with m | m
    · obtain ⟨i, d, e, rfl⟩ := Sym.dataRegions_mem m
      have := data i d e
      exact ⟨by show 0 + i < _; omega, this.2.2⟩
    · exact hr r m
  have spot : ∀ b o, b < 2 ^ 30 → o < 2 ^ 32 →
      (addr (bases p c) b o).toNat / 2 ^ 33 - 1 = b ∧ (addr (bases p c) b o).toNat - (bases p c b).toNat = o := fun b o hb ho => by
    have := residue_lt p.data.length c.aligns b
    rw [addr, BitVec.toNat_add, base b hb, BitVec.toNat_ofNat]; omega
  have multiple : ∀ m b r, 2 ^ 33 % m = 0 → (2 ^ 33 * (b + 1) + r) % m = r % m := fun m b r e => by
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero e
    rw [ht, Nat.mul_assoc, Nat.mul_add_mod]
  refine ⟨envOf p c, bases p c, fun i ins hi => ?_, ⟨fun j d e => ⟨rfl, ?_⟩, fun r m => ?_, fun a m => ?_, fun r m r' m' _ ne => ?_⟩,
    fun x => ⟨stateOf p c x, rfl, fun j d e o ho => ?_, fun e m => ?_⟩⟩
  · have : i < p.code.length := (List.getElem?_eq_some_iff.1 hi).1
    simp [envOf, Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega), hi, BitVec.ofNat_add]
  · have := data j d e
    rw [base j (by omega), multiple _ _ _ this.2.1, residue, if_pos this.1, Nat.zero_mod]
  · have := residue_lt p.data.length c.aligns r.base
    have := small r m
    rw [base _ this.1]; omega
  · obtain ⟨⟨a1, a2⟩, a3⟩ := ha a m
    rw [base _ a1, multiple _ _ _ a2, a3]
  · have := residue_lt p.data.length c.aligns r.base
    have := residue_lt p.data.length c.aligns r'.base
    have s1 := small r m
    have s2 := small r' m'
    rw [base _ s1.1, base _ s2.1]; omega
  · have k := data j d e
    have := spot j o (by omega) (by omega)
    show memOf p c x _ = _
    simp only [memOf, this.1, this.2, if_pos k.1, List.getD_eq_getElem?_getD, e, Option.getD_some]
  · have look := lookup_of_distinct (distinct_spec hn).2 m
    obtain ⟨pl, v⟩ := e
    cases pl with
    | reg l =>
      show v.Is _ _ x [] (at' p c x (.reg l))
      rw [at', look]; exact wordOf_is ..
    | cell b k =>
      refine ⟨_, wordOf_is _ _ x v, fun r mr j hj has => ?_⟩
      have nb : p.data.length ≤ b := by simpa using hp _ (List.mem_map_of_mem m)
      have s := small r mr
      obtain ⟨rfl, -, lt⟩ := has
      have := spot r.base (8 * k + j) s.1 (by omega)
      show memOf p c x _ = _
      simp only [memOf, this.1, this.2, if_neg (Nat.not_lt.2 nb)]
      rw [show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega, at', look]; rfl

/-! ## Control: a place that is named twice -/

def twice : Contract := ⟨0, [], [], [(.reg 0, .inp 0), (.reg 0, .inp 1)], [], .any, []⟩

example : realizable ⟨[], [], []⟩ twice = false := by decide
example : realizable ⟨[], [], []⟩ { twice with pre := twice.pre.tail } = true := by decide

theorem twice_unmet (env p β s) : ¬ twice.Pre env p β [0, 1] s := fun h => by
  have a : s.reg 0 = 0 := h.places (.reg 0, .inp 0) (by simp [twice])
  have b : s.reg 0 = 1 := h.places (.reg 0, .inp 1) (by simp [twice])
  rw [a] at b; cases b

end Isa.Witness
