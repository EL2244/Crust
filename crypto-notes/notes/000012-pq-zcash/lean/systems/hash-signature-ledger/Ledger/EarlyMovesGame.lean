import Ledger.EarlyKeyDiscipline
/-! Early adversaries keep the key discipline: the order coins (each_co) and the mask coin (co_sec) -/
namespace PrunedLedger
open Hide KeyedHops Classical
variable {U : Nat} {P : Params} {S : Scheme Nat} {rs : List Nat} {ω : K Tag Nat → Nat}
  {G G1 G0 : Entry U T → Prop} {L : List (T × Nat)} {σ : SFixed} {g : Past U} {h : Hon U T} {B : Box}
local notation "ET" => envT (U := U) S rs
local notation "tt" => tm P (envT (U := U) S rs)
theorem each_co (hP : P.Ok) {e} (a : G e) (l : List Nat) :
    OkFixed (ZFixed P S rs ω G G1 G0) ω L (each (fun i => dec (e.co ET 0 i)) l) tru :=
  .each' _ fun i _ => OkFixed.shw' hP (.inr ⟨.ord e i a, by rw [kind_co]; split_ifs <;> omega⟩)
theorem ZFixed.co_sec (z : ZFixed P S rs ω G G1 G0 σ) {e : Entry U T} {i} (ez : e.z = .atom i) (n : ∀ e', G e' → e'.z ≠ e.z) :
    Sec σ.n (e.co ET 7 0) := by
  have at' : ∀ i, σ.n (.atom i) = .atom i := fun i => z.F.atom i fun y m s => by
    obtain ⟨_, _, b⟩ := (z.dr y m).2; rw [b] at s; exact s
  refine z.F.sec' (fun y m s => ?_) (fun o => by have := o _ (.tail _ (.head _)); rw [ez, at'] at this; exact this) id
  have q : ∀ e' r j, G e' → ¬ Same σ.n (e.co ET 7 0) (e'.co ET r j) := fun e' r j a s => n e' a (by
    have := (List.cons.inj (List.cons.inj s.2).2).1
    obtain ⟨j, b⟩ := (z.st.ok e' a).z
    rw [ez, b, at', at'] at this; rw [ez, b, this])
  have t := (z.dr y m).1
  generalize y.1 = x at t s
  cases t with
  | w => exact s
  | z => exact s
  | ord e' j a => exact q e' _ _ a s
  | mask e' a => exact q e' _ _ a s
  | rc e' j a => cases j <;> exact q e' _ _ (z.st.s1 _ a) s
  | _ => exact Tag.noConfusion s.1
end PrunedLedger
