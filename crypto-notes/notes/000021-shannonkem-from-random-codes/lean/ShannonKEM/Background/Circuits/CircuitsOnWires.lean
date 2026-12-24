import ShannonKEM.GeneralForm.Transform
import ShannonKEM.ClassicalSecurity.SimulatedDecapsulation.LongTag
import ShannonKEM.ClassicalSecurity.ManyCiphertexts.SaltTest
/-! This file relates programs that are circuits to the counting of gates on a set of wires. The
main result, `plain`, shows that if the inputs of a circuit `M`, whose hash queries have no input or
output bits, are available from the wires `W`, then its outputs can be computed from `W` at cost at
most `M.cost 1`. The lemma `wider` shows that if every bit available from `W` is a coordinate of a
vector `w`, then this remains true when the bits of a vector `v` are added to both `W` and `w`. -/
noncomputable section
namespace ShannonKEM.Transform
open Classical Sum
variable {X K C J I ι : Type} {lm h d d' c n e U S T : ℕ} {H : X → Hash lm} {D : X → K → (C → Bit) → Option (Fin 320) → Bit} {W V : Wires X} {m : X → Memory} {y : X → Bit}
/-- If every available bit is an entry of `w`, this stays so when the bits `v` are added on both
sides. -/
theorem wider {w : X → ι → Bit} (s : ∀ g, Has W g → vec w g) (v : X → J → Bit) (g) (q : Has (both W (vec v)) g) : vec (fun x => Sum.elim (v x) (w x)) g := by
  rcases q with (q | ⟨i, e⟩) | q
  · exact (s g (.inl q)).elim fun i e => ⟨inr i, e⟩
  · exact ⟨inl i, e⟩
  · exact (s g (.inr q)).elim fun i e => ⟨inr i, e⟩
/-- A circuit can be run on available wires at its own cost. -/
theorem plain {O : Type} (M : Program Empty Empty O J) (μ : Memory) : IsCircuit M → ∀ (W : Wires X) (s : X → J → Bit), HasV W s → Cost (M.cost 1) W (vec fun x => M.run id (s x) μ) := by
  induction M with
  | out σ => exact fun _ W s on => .done (HasV.vec fun i => on (σ i))
  | gate op a b M ih => exact fun p W s on => .gate op _ _ (on a) (on b) (ih p _ (fun x o => o.elim (op (s x a) (s x b)) (s x)) fun | none => .inl (.inr rfl) | some i => (on i).up fun _ q => .inl (.inl q))
  | load _ _ _ _ _ | store _ _ _ _ _ => exact False.elim
  | hash σ M ih => exact fun p W s on => (ih p W (fun x => Sum.elim (s x ∘ σ) (s x)) fun | .inl i => on (σ i) | .inr i => on i).le (Nat.le_succ _)
end ShannonKEM.Transform
