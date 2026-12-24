import Gen.Keys
import Spec.Portable
import Spec.Cost
/-! # Names as numbers, which the kernel compares faster -/
namespace HashToGroup.Program
open Code

def encode (s : String) : ℕ := s.toByteArray.data.toList.foldl (fun a c => a * 256 + c.toNat) 0

/-- The place of `s` in `l`, found among the numbers. -/
def place (l : List String) (c : List ℕ) (s : String) : ℕ :=
  if l.getD (c.idxOf (encode s)) s = s then c.idxOf (encode s) else l.idxOf s

theorem idxOf_eq : ∀ {l : List String} {c : List ℕ}, l.map encode = c → ∀ s, l.idxOf s = place l c s
  | [], _, rfl, _ => by simp [place]
  | a :: l, _, rfl, s => by
    have ih := idxOf_eq (l := l) rfl s
    by_cases e : encode a = encode s
    · rw [place, List.map_cons, e, List.idxOf_cons_self, List.getD_cons_zero]
      split
      · subst a; exact List.idxOf_cons_self
      · rfl
    · have : a ≠ s := fun h => e (h ▸ rfl)
      simp only [place, List.map_cons, List.idxOf_cons_ne _ e, List.idxOf_cons_ne _ this, List.getD_cons_succ] at ih ⊢
      split <;> simp_all

theorem coded384 : B384.names.map encode = codes384 := by decide +kernel
theorem coded521 : B521.names.map encode = codes521 := by decide +kernel
theorem coded384Lanes : B384Lanes.names.map encode = codes384Lanes := by decide +kernel
theorem coded521Lanes : B521Lanes.names.map encode = codes521Lanes := by decide +kernel
theorem coded384Runs : R384.names.map encode = codes384Runs := by decide +kernel
theorem coded521Runs : R521.names.map encode = codes521Runs := by decide +kernel

theorem nodup_of {l : List String} {c : List ℕ} (h : l.map encode = c) (n : c.Nodup) : l.Nodup := (h ▸ n : (l.map encode).Nodup).of_map

/-- Splits a statement on builds and finds names by number. -/
macro "by_names" : tactic => `(tactic| (
  simp only [List.forall_mem_cons (a := B384), List.forall_mem_cons (a := B521), List.forall_mem_cons (a := B384Lanes),
    List.forall_mem_cons (a := B521Lanes), List.forall_mem_nil, Build.id, Build.libId, idxOf_eq coded384, idxOf_eq coded521,
    idxOf_eq coded384Lanes, idxOf_eq coded521Lanes]
  decide +kernel))

end HashToGroup.Program
