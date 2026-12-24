import Mathlib.Data.List.Nodup
/-! Pairwise relations by index. -/
namespace LedgerRules.Safe
open List
theorem pw_get {α} {R : α → α → Prop} {X : List α} (h : X.Pairwise R) {i j : Nat} {a b} (x : X[i]? = some a) (y : X[j]? = some b) (l : i < j) : R a b := by
  obtain ⟨p, rfl⟩ := List.getElem?_eq_some_iff.1 x; obtain ⟨q, rfl⟩ := List.getElem?_eq_some_iff.1 y
  exact pairwise_iff_getElem.1 h i j p q l
end LedgerRules.Safe
