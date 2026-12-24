import ThreeXors.Statements.Quantum

/-! # Lists of gates with and without extra gates

An ordinary oracle circuit is also a circuit of the same cost over any set of extra gates (`oracle_of_plain`). If the
set is empty, then there are no others (`hasOracleCircuit_noGates_iff`, `circuit_iff`). -/

namespace ExtraGates
open ThreeXors

/-- Without extra gates, a circuit is an ordinary oracle circuit, and its cost is its number of gates. -/
theorem exists_ordinary_of_noGates {ι Q R : Type} {s c : Nat} (C : Circuit noGates ι Q R s c) :
    s = c ∧ ∃ D : OracleCircuit ι Q R s, ∀ O x, D.gates O x = C.gates O x := by
  induction C with
  | nil => exact ⟨rfl, .nil, fun _ _ => funext nofun⟩
  | gate C op a b ih =>
    obtain ⟨e, D, h⟩ := ih
    exact ⟨by omega, .gate D op a b, fun O x => by simp only [OracleCircuit.gates, Circuit.gates, h]⟩
  | query C q j ih =>
    obtain ⟨e, D, h⟩ := ih
    exact ⟨by omega, .query D q j, fun O x => by simp only [OracleCircuit.gates, Circuit.gates, h]⟩
  | extra C w k g hg => exact hg.elim

/-- An ordinary oracle circuit with s gates is a circuit of cost s over any gates. -/
theorem exists_circuit_of_ordinary (G : Gates) {ι Q R : Type} {s : Nat} (D : OracleCircuit ι Q R s) :
    ∃ C : Circuit G ι Q R s s, ∀ O x, D.gates O x = C.gates O x := by
  induction D with
  | nil => exact ⟨.nil, fun _ _ => funext nofun⟩
  | gate D op a b ih =>
    obtain ⟨C, h⟩ := ih; exact ⟨.gate C op a b, fun O x => by simp only [OracleCircuit.gates, Circuit.gates, h]⟩
  | query D q j ih =>
    obtain ⟨C, h⟩ := ih; exact ⟨.query C q j, fun O x => by simp only [OracleCircuit.gates, Circuit.gates, h]⟩

/-- For any G, an adversary given by an ordinary oracle circuit is also an adversary with extra gates from G. -/
theorem oracle_of_plain (G : Gates) {ι κ Q R : Type} {A : (Bits Q → Bits R) → Bits ι → Bits κ} {S : Nat}
    (h : ThreeXors.HasOracleCircuit A S) : HasOracleCircuit G A S :=
  let ⟨s, hs, D, out, e⟩ := h
  let ⟨C, hC⟩ := exists_circuit_of_ordinary G D
  ⟨s, s, hs, C, out, fun O x k => hC O x ▸ e O x k⟩

/-- Without extra gates, the cost of an oracle circuit is its ordinary size. -/
theorem hasOracleCircuit_noGates_iff {ι κ Q R : Type} {A : (Bits Q → Bits R) → Bits ι → Bits κ} {S : Nat} :
    HasOracleCircuit noGates A S ↔ ThreeXors.HasOracleCircuit A S :=
  ⟨fun ⟨s, _, hc, C, out, e⟩ =>
    let ⟨h, D, hD⟩ := exists_ordinary_of_noGates C; ⟨s, h ▸ hc, D, out, fun O x k => hD O x ▸ e O x k⟩,
    oracle_of_plain _⟩

/-- An ordinary oracle circuit whose oracle has no output bits is just a circuit. -/
theorem hasOracleCircuit_empty_iff {ι κ : Type} {f : Bits ι → Bits κ} {S : Nat} :
    ThreeXors.HasOracleCircuit (Q := Empty) (R := Empty) (fun _ => f) S ↔ ThreeXors.HasCircuit f S := by
  constructor
  · rintro ⟨s, hs, D, out, e⟩
    have : ∃ C : ThreeXors.Circuit ι s, ∀ O x, C.gates x = D.gates O x := by
      clear e hs out
      induction D with
      | nil => exact ⟨.nil, fun _ _ => funext nofun⟩
      | gate D op a b ih =>
        obtain ⟨C, h⟩ := ih
        exact ⟨.gate C op a b, fun O x => by simp only [OracleCircuit.gates, ThreeXors.Circuit.gates, h O]⟩
      | query D q j => exact j.elim
    obtain ⟨C, h⟩ := this
    exact ⟨s, hs, C, out, fun x k => h (fun _ => nofun) x ▸ e (fun _ => nofun) x k⟩
  · rintro ⟨s, hs, C, out, e⟩
    have : ∃ D : OracleCircuit ι Empty Empty s, ∀ O x, D.gates O x = C.gates x := by
      clear e hs out
      induction C with
      | nil => exact ⟨.nil, fun _ _ => funext nofun⟩
      | gate C op a b ih =>
        obtain ⟨D, h⟩ := ih
        exact ⟨.gate D op a b, fun O x => by simp only [OracleCircuit.gates, ThreeXors.Circuit.gates, h O]⟩
    obtain ⟨D, h⟩ := this
    exact ⟨s, hs, D, out, fun O x k => h O x ▸ e x k⟩

/-- Without extra gates, the cost of a circuit is its ordinary size. -/
theorem circuit_iff {ι κ : Type} {f : Bits ι → Bits κ} {S : Nat} :
    HasCircuit noGates f S ↔ ThreeXors.HasCircuit f S :=
  hasOracleCircuit_noGates_iff.trans hasOracleCircuit_empty_iff

end ExtraGates
