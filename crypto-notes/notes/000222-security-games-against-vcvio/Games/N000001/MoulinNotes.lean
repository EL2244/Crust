import Games.N000001.Delivery
import MoulinUnaided.Statement.Wire
/-! A step of unaided Moulin that notes a signature notes nothing else. -/
open Sylvanite Common Common.Threshold Classical MoulinUnaided Moulin
namespace Games.N000001

theorem leaves_then {Q α β} {R : Q → Type} {P : β → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (h : ∀ a, Leaves P (k a)) : Leaves P (p >>= k) := by
  induction p with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih

theorem leaves_host {Q Q' α β σ} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} (h : Leaves P p) (g : ∀ x, σ → Prog Q' R' (R x × σ)) (s)
    {k : α × σ → Prog Q' R' β} (hk : ∀ a, P a.1 → Leaves P' (k a)) : Leaves P' (p.serve g s >>= k) := by
  induction p generalizing s with
  | ret a => exact hk _ h
  | draw _ _ ih => exact fun b => ih b (h b) s
  | ask _ _ ih => exact (LawfulMonad.bind_assoc (m := Prog Q' R') ..).symm ▸ leaves_then fun _ => ih _ (h _) _

theorem leaves_via {Q Q' α} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (g : ∀ x, Prog Q' R' (R x)) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact leaves_then fun r => ih r (h r)

namespace Notes
def Lone {A B : Type} (o : (A × List (Note τ)) × B) : Prop := ∀ σ, .signature σ ∈ o.1.2 → o.1.2 = [.signature σ]
variable {m : Machine} {i n : ℕ}

theorem done {o l s} (h : ∀ σ, .signature σ ∈ l → l = [.signature σ]) : Leaves Lone (pure ((o, l), s) : Machine.Result) := h
theorem quiet : Leaves Lone m.quiet := done nofun
theorem given {x k} (h : Leaves Lone k) : Leaves Lone (m.given x k) := leaves_then fun _ => by split; exacts [h, quiet]
theorem elim {β} {o : Option β} {a : Machine.Result} {k} (h : Leaves Lone a) (hk : ∀ b, Leaves Lone (k b)) : Leaves Lone (o.elim a k) := by cases o; exacts [h, hk _]

local macro "walk" t:tactic : tactic => `(tactic| repeat' first
  | with_reducible exact quiet | with_reducible refine given ?_ | with_reducible refine leaves_then fun _ => ?_ | (with_reducible refine done ?_; simp; done)
  | with_reducible refine elim ?_ fun _ => ?_ | $t:tactic | split)

theorem keying {s t L} : Leaves Lone (m.keying i n s t L) := by unfold Machine.keying; dsimp only; walk split
theorem join {s t h b L} : Leaves Lone (m.join n s t h b L) := by unfold Machine.join; walk split
theorem batch {s t o h L} : Leaves Lone (m.batch i n s t o h L) := by unfold Machine.batch; dsimp only; walk split
theorem online {s a g c L} : Leaves Lone (m.online i n s a g c L) := by unfold Machine.online; dsimp only; walk split
theorem gather {k g s p W Z} : Leaves Lone (m.gather n k g s p W Z) := by
  have last (σ : Option Sig) {o s} : Leaves Lone (pure ((o, σ.toList.map .signature), s) : Machine.Result) := done <| by
    cases σ <;> simp
  unfold Machine.gather; dsimp only; walk (with_reducible exact last _)
theorem start {c} : Leaves Lone (m.start i n c) := by
  unfold MoulinUnaided.Machine.start; walk (with_reducible first | exact keying | exact batch | exact online)
end Notes

theorem moulin_notes (m : Machine) (i n x) : Leaves Notes.Lone (m.step i n x) := by
  unfold MoulinUnaided.Machine.step
  repeat' split
  all_goals with_reducible first
    | exact Notes.start | exact Notes.keying | exact Notes.join | exact Notes.batch | exact Notes.online | exact Notes.gather | exact Notes.quiet

theorem moulin_single (Q) : Single (MoulinUnaided.scheme Q) ∧ ∀ f, Single (Channels.Real (protocol Q) (suite f)) := by
  exact ⟨fun _ _ _ _ _ => Games.N000001.leaves_via (moulin_notes ..) _, fun _ _ _ _ _ _ => leaves_then fun _ => leaves_host (moulin_notes ..) _ _ fun _ h => leaves_then fun _ => h⟩

end Games.N000001
