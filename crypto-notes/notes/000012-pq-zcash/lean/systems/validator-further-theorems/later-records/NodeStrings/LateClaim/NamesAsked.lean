import NodeStrings.LateClaim.BranchNames
/-! Plain, with the two answers that meet found among the points that the two runs ask. -/
open Classical
namespace ByteValidator
/-- The points that t asks on the log g. -/
def Q.asked {α : Type} (g : Log) : Q α → List Pt
  | .done _ => []
  | .ask p _ k => p :: (g p).elim [] fun a => (k a).asked g
theorem Q.run_cut {α : Type} (g : Log) (S : List Pt) : ∀ t : Q α, t.asked g ⊆ S → t.run (fun p => if p ∈ S then g p else none) = t.run g
  | .done _, _ => rfl
  | .ask p _ k, h => by
    rw [Q.run, Q.run, if_pos (h (.head _))]
    cases e : g p with
    | none => rfl
    | some a => exact run_cut g S (k a) fun x m => h (.tail _ (by rw [e]; exact m))
/-- q and q' are the two runs as trees (Reals gives them). -/
theorem names_asked {c f r bs c' f' r' bs' t t'} {q q' : Q (Option Report)} (e : ∀ g, theN.run c f r g bs = (q.run g).join)
    (e' : ∀ g, theN.run c' f' r' g bs' = (q'.run g).join) (g : Log) (n : theN.run c f r g bs ≠ none) (n' : theN.run c' f' r' g bs' ≠ none)
    (d : (c.br t).bd = (c'.br t').bd) : let S := q.asked g ++ q'.asked g
    (∃ p ∈ S, ∃ p' ∈ S, p ≠ p' ∧ ∃ a ∈ g p, ∃ a' ∈ g p', a.out 31 0 = a'.out 31 0) ∨
    ({c with brs := c.brs.filter (Br.t0 · ≤ t), stop := 0} : Cfg) = {c' with brs := c'.brs.filter (Br.t0 · ≤ t'), stop := 0} := by
  intro S
  have k : ∀ {p a}, a ∈ (if p ∈ S then g p else none) → p ∈ S ∧ a ∈ g p := fun {p a} m => by split at m <;> [exact ⟨‹_›, m⟩; cases m]
  refine ((plainN c f r (fun p => if p ∈ S then g p else none) bs
    (fun z => n ((e g).trans ((congrArg Option.join (Q.run_cut g S q (List.subset_append_left ..))).symm.trans ((e _).symm.trans z))))).2 c' f' r' bs' t t'
    (fun z => n' ((e' g).trans ((congrArg Option.join (Q.run_cut g S q' (List.subset_append_right ..))).symm.trans ((e' _).symm.trans z)))) d).imp_left fun ⟨p, p', x, a, u, a', u', y⟩ => ?_
  exact ⟨p, (k u).1, p', (k u').1, x, a, (k u).2, a', (k u').2, y⟩
end ByteValidator
#print axioms ByteValidator.names_asked
