import Shared.Cryptography.Ideal.Basic
import SemiHonest.Definitions

/-! # A view depends only on the answers in it, and determines the output -/

noncomputable section
namespace SemiHonest.Party
open Classical Cryptography

variable {Z V M X O : Type} (p : Party Z V M X O) (turn : ℕ) (x : X) (r : p.Tape) (t : List M) (H : Z → V)

theorem mem_asked {z : Z} : z ∈ p.asked turn x r t H ↔
    (∃ n < t.length, n % 2 = turn ∧ z ∈ (p.say x r (t.take n)).asked H) ∨ z ∈ (p.output x r t).asked H := by
  simp [asked]

theorem view_congr {H' : Z → V} (same : ∀ z ∈ p.asked turn x r t H, H' z = H z) : p.view turn x r t H' = p.view turn x r t H := by
  have : p.asked turn x r t H' = p.asked turn x r t H := by
    simp only [asked, QueryAlg.asked_congr fun z hz => same z ((p.mem_asked ..).2 (.inr hz))]
    congr 1
    exact List.flatMap_congr fun n hn => ite_congr rfl (fun e => QueryAlg.asked_congr fun z hz =>
      same z ((p.mem_asked ..).2 (.inl ⟨n, List.mem_range.1 hn, e, hz⟩))) fun _ => rfl
  simpa [view, this] using same

/-- The output that goes with a view. -/
def outputOf [Inhabited V] (v : p.View) : O :=
  (p.output v.input v.tape v.transcript).run fun z => (v.answers.lookup z).getD default

theorem outputOf_view [Inhabited V] : p.outputOf (p.view turn x r t H) = (p.output x r t).run H :=
  QueryAlg.run_congr fun z hz => by simp [view, List.lookup_graph H ((p.mem_asked turn x r t H).2 (.inr hz))]

end SemiHonest.Party
