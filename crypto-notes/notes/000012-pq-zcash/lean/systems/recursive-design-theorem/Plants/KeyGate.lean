import Plants.CipherCounting
/-! Step can be void for a validator that behaves well in every run at the digest of its files. -/
open Classical
set_option linter.deprecated false
namespace ReadStatement.Planted
attribute [local irreducible] real keyOf lits
/-- V, with a verifier that refuses unless 128 bits of its key are those of the digest of the files. -/
def gate (V : Validator) : Validator := {V with acc := fun f κ fl y => if lo κ = lo (keyOf fl.tail) then V.acc f κ fl y else none}
/-- The gated V satisfies MainClaim. At the digest of the files it answers as V does, over any compression, so it passes whatever test V passes there.
In the game of Step it accepts an item for a share of at most 2^-128 of ciphers and keys, whatever the program. -/
theorem gate_meets {V} (d : MainClaim V) : MainClaim (gate V) ∧ (∀ f x fl, (gate V).acc f (keyOf fl) (x :: fl) = V.acc f (keyOf fl) (x :: fl)) ∧
    ∀ (P : Two) (Q : ℕ), (Nat.card {x : Ω // ∃ o ∈ (P.log x.1 Q).2, ∃ f y z, (gate V).acc f x.2 o.1 y = some z} : ℝ) ≤ 1 / 2 ^ 128 * Nat.card Ω := by
  have a : ∀ f x fl, (gate V).acc f (keyOf fl) (x :: fl) = V.acc f (keyOf fl) (x :: fl) := fun _ _ _ => funext fun _ => if_pos rfl
  have k : ∀ {f κ fl y z}, (gate V).acc f κ fl y = some z → lo κ = lo (keyOf fl.tail) ∧ V.acc f κ fl y = some z := fun h => Option.ite_none_right_eq_some.1 h
  have rd : ∀ f C z l, Reads (gate V) f C z l = Reads V f C z l := fun f C z l => by
    induction l with
    | nil => rfl
    | cons _ _ i => funext j v; simp only [Reads, i]; rfl
  have ow : ∀ C fl l L, Owed (gate V) C fl l L → Owed V C fl l L := fun C fl l L h y m z x => h y m z (by simpa only [Acc, a] using x)
  have ex : ∀ fl ad L, Ext (gate V) fl ad L → Ext V fl ad L := fun fl ad L => by
    induction L with
    | nil => exact id
    | cons _ _ i => exact fun h => ⟨h.1, ow _ _ _ _ h.2.1, i h.2.2⟩
  refine ⟨⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, fun P Q => (card_mono fun x ⟨o, m, n⟩ => ⟨o, m, fun g => n ⟨g.1, fun y z h => rd .. ▸ g.2 y z ⟨fun f e => (k (h.1 f e)).2, h.2⟩⟩⟩).trans (d.2.2.2.2.1 P Q), fun c fl ad bs r m => ?_⟩, a, fun P Q => ?_⟩
  · exact (d.2.2.2.2.2 c fl ad bs r m).imp_right (.imp fun _ => .imp_right fun h L N n e o => h L N n (ex _ _ _ e) (ow _ _ _ _ o))
  · exact (card_mono fun x ⟨o, m, _, _, _, h⟩ => by rw [m]; exact (k h).1).trans (rare_key fun E => (((P.log E Q).2).map fun o => lo (keyOf o.1.tail)).getD (0, 0))
#print axioms gate_meets
end ReadStatement.Planted
