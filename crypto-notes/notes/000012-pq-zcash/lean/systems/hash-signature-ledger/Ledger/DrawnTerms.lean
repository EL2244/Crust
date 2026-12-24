import Ledger.NodeKeyTable
/-! The terms that Game 1 draws or tests -/
namespace PrunedLedger
open Hide KeyedHops Classical
variable {U : Nat} (P : Params) (S : Scheme Nat) (rs : List Nat)
local notation "ET" => envT (U := U) S rs
local notation "tt" => tm P (envT (U := U) S rs)
/-- G: all plans; G1: those with an order; G0: those whose openings are over -/
inductive Top (G G1 G0 : Entry U T → Prop) (V : List T) (M : T → T → Prop) : T → Prop
  | w v : Top G G1 G0 V M (.w v)
  | z i : Top G G1 G0 V M (.atom (2 * i + 1))
  | r a : Top G G1 G0 V M (tt (.r a))
  | ord e i : G e → Top G G1 G0 V M (tt (.co e 0 i))
  | mask e : G e → Top G G1 G0 V M (tt (.co e 7 0))
  | pk a k : Top G G1 G0 V M (tt (.pk a k))
  | A e j : G1 e → Top G G1 G0 V M (tt (.A e j))
  | pad e i : G1 e → Top G G1 G0 V M (tt (.pad e i))
  | rc e i : G1 e → Top G G1 G0 V M (tt (rcId e i))
  | nf a k r p f : M r p → Top G G1 G0 V M (tt (.nf a k r p f))
  | cm e i y v : G0 e → Src e i y v → tt (rcId e i) ∉ V → Top G G1 G0 V M (tt (.cm e i y v))
/-- watched arguments -/
def Wt (G0 : Entry U T → Prop) (u : T) : Prop :=
  u.IsW ∨ (∃ i, u = .atom (2 * i + 1)) ∨ ∃ e i, G0 e ∧ u = tt (rcId e i)
structure StFixed (G G1 G0 : Entry U T → Prop) (D V W : List T) (C : List (T × T)) : Prop where
  s0 : ∀ e, G0 e → G1 e
  s1 : ∀ e, G1 e → G e
  ok : ∀ e, G e → EOkFixed P S rs G0 e
  inj : ∀ e e', G e → G e' → e.z = e'.z → e = e'
  zs : ∀ e, G e → e.z ∈ D
  top : ∀ x ∈ V ++ W, Top P S rs G G1 G0 V (fun r p => r ∈ D ∧ Mk P S rs G0 r p) x
  vk : ∀ x ∈ V, kindT x = 0 ∨ kindT x = 11 ∧ x ∉ W ∧ x ∉ D
  wk : ∀ x ∈ W, kindT x = 11 → Wt P S rs G0 x
  dw : ∀ u ∈ D, Wt P S rs G0 u
  prs : ∀ u ∈ D, ∀ u' ∈ D, u = u' ∨ (u.IsW ∧ u'.IsW) ∨ (u, u') ∈ C ∨ (u', u) ∈ C
end PrunedLedger
