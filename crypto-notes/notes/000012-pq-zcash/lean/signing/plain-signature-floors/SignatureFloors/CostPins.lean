import SignatureFloors.PolynomialCostStatements
/-! A call to the signer uses up one of the N signatures and one of the T calls, and a call to the oracle one of the T calls. -/
namespace PlainSigFloors.Forger
variable {X Y M S : Type} (x : X) (m : M) (N T : ℕ)
theorem sign_costs : (sign m fun _ => .giveup : Forger X Y M S).Cost 1 1 := ⟨le_rfl, le_rfl, fun _ => trivial⟩
theorem query_costs : (query x fun _ => .giveup : Forger X Y M S).Cost 0 1 := ⟨le_rfl, fun _ => trivial⟩
theorem not_free : ¬ (sign m fun _ => .giveup : Forger X Y M S).Cost N 0 ∧ ¬ (sign m fun _ => .giveup : Forger X Y M S).Cost 0 T ∧
    ¬ (query x fun _ => .giveup : Forger X Y M S).Cost N 0 :=
  ⟨fun h => absurd h.2.1 (by decide), fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide)⟩
theorem sign_counts (s : S) : ¬ (sign m fun _ => sign m fun _ => .giveup : Forger X Y M S).Cost 1 T ∧
    ¬ (sign m fun _ => query x fun _ => .giveup : Forger X Y M S).Cost N 1 :=
  ⟨fun h => absurd (h.2.2 s).1 (by decide), fun h => absurd (h.2.2 s).1 (by decide)⟩
theorem query_counts (y : Y) : ¬ (query x fun _ => query x fun _ => .giveup : Forger X Y M S).Cost N 1 :=
  fun h => absurd (h.2 y).1 (by decide)
end PlainSigFloors.Forger
