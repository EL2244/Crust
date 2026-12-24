import RecursiveGate.InterfaceRegistry
import RecursiveGate.Shape
/-! THE REGISTRY OF A KEY: block file, rows and circuit files as hashed, shapes read off the hashed words. -/
namespace RecursiveGate
open RecursiveVerifier RecursiveVerifier.ProductDecider LedgerRules.BackendDecider LedgerRules.ChainCircuits
def memo {α β} [DecidableEq α] (t : List (α × β)) (f : α → β) (a : α) : β := match t.find? (·.1 = a) with | some y => y.2 | none => f a
theorem memo_eq {α β} [DecidableEq α] (l : List α) (f : α → β) : memo (l.map fun a => (a, f a)) f = f := funext fun a => by
  unfold memo; split; swap; rfl
  next y e => obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e); exact congrArg f (by simpa using List.find?_some e)
variable (key : W4) (k : ByteArray) (S : Array Sp) (kids : ℕ → List (List ℕ))
def rgOf : Rg := Rg.of key k S kids shOf
/-- THE TEST of R.Ok; the hashed constants are those of the wide verifier -/
def okR : Bool := let l := (S.toList.map (·.e)).eraseDups; let t := l.map fun a => (a, shOf a); let u := l.map fun a => (a, shB a)
  okB key k S kids (memo t shOf) (memo u shB) && (cst k).toList.map (·.toBitVec) = Rn 4 rvK ++ Rn 4 thK
variable {key k S kids} {s : Sp} (h : okR key k S kids = true)
local notation "R" => rgOf key k S kids
include h
attribute [local irreducible] addR shOf Sz
theorem okR_b : okB key k S kids shOf shB = true := by simpa only [memo_eq] using (Bool.and_eq_true_iff.1 h).1
theorem okR_ok : (R).Ok := okB_ok (okR_b h) fun _ t => (shB_ok t).2.1
theorem okR_sz {i} (m : i ∈ (R).ids) : Sz ((R).sh i) := by obtain ⟨s, n, rfl⟩ := ids_mem.1 m; have a := (okB_rg (okR_b h) n).2; exact if z : s.ib = 0 then (a.1 z).2.2.1 else (congrArg Sz (a.2 z).1).mpr (shB_ok (okB_id (okR_b h) n).1.2.2.2.2.2).2.2
theorem okR_rg (m : s ∈ S) : (R).rg s.id = true ↔ s.ib = 0 := have a := (okB_rg (okR_b h) m).2; ⟨fun y => by_contra fun n => Bool.eq_false_iff.1 (a.2 n).2 y, fun z => (a.1 z).1⟩
theorem okR_sh (m : s ∈ S) (n : s.ib ≠ 0) : (R).sh s.id = shOf s.e := ((okB_rg (okR_b h) m).2.2 n).1
#print axioms okR_ok
end RecursiveGate
