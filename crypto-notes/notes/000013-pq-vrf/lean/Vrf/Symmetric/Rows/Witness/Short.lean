import Vrf.Symmetric.Rows.Proof.Ascon
import Vrf.Symmetric.Rows.Proof.Size
import Vrf.Vole.Gadget.Main
/-! # Valid and false statements, a circuit with a part left out, and pins -/
noncomputable section
namespace Vrf.Symmetric.Rows.Witness
open Classical Common Vrf.Core Vole
variable {G K : Type} {RG : G → Type} {ℓ d : ℕ} [Field K] [Algebra F2 K]

/-- Under a public key with one opening, an exact circuit refuses each other value. -/
theorem other_value (R : Row RG ℓ) {C : Circuit K R.St ℓ} (h : R.Exact C d) (s : R.St) (k : R.Key)
    (one : ∀ k', R.opens s.pk s.d k' → k' = k) (hy : s.y ≠ R.fn k s.h) (w) : ¬ C.Meets s w := fun e =>
  have ⟨_, v⟩ := h.forces s w e; hy (one _ v.1 ▸ v.2)
/-- Each key, with any data, has a valid statement in Ascon's 128-bit form. -/
theorem valid_exists : ∀ k d h, ∃ s : (Ascon128.short Unit).St, s.d = d ∧ s.h = h ∧ (Ascon128.short Unit).Valid s k :=
  fun k d h => ⟨⟨(0, Ascon.F (Ascon128.key k) d), (), Ascon.F (Ascon128.key k) h, d, h, ()⟩, rfl, rfl, by with_reducible rfl, by with_reducible rfl⟩
/-- Without the second half of the value's call of Ascon, each value passes. -/
theorem without_half {In : Type} (s : (Ascon128.short In).St) (k : Blk) (o : (Ascon128.short In).opens s.pk s.d k) :
    let x := algebraMap F2 K ∘ (Ascon128.short In).witness s k; let C := Ascon128.shortCircuit In K
    (∀ n, C.quad s n x = 0) ∧ ∀ n, ¬ (n.1 = true ∧ n.2.1 = true) → C.high s n x = 0 := by
  have v := (Ascon128.short_exact (K := K) In).honest { s with y := (Ascon128.short In).fn k s.h } k ⟨o, by with_reducible rfl⟩
  rw [show (Ascon128.short In).witness _ k = (Ascon128.short In).witness s k by with_reducible rfl] at v
  generalize (Ascon128.short In).witness s k = w at v ⊢
  generalize (Ascon128.short In).fn k s.h = y at v
  refine ⟨v.1, fun ⟨a, b, c⟩ hn => ?_⟩
  have := v.2 (a, b, c)
  cases a
  · simp only [Ascon128.shortCircuit, Bool.false_eq_true, if_false] at this ⊢; exact this
  cases b
  · simp only [Ascon128.shortCircuit, if_true, Ascon128.meets, Ascon.call] at this ⊢; exact this
  · exact (hn ⟨rfl, rfl⟩).elim
/-- The 128-bit function is the permutation between two additions of the key, and its two lanes are the whole key. -/
theorem short_pin (k k' : Blk) (h : Ascon128.Block) : (Ascon128.short Unit).fn k h + Ascon.lin (Ascon.put 3 (Ascon128.key k)) =
    Ascon.P (h + Ascon.put 1 (Ascon128.key k)) ∧ (Ascon128.key k = Ascon128.key k' → k = k') := by
  refine ⟨by rw [Ascon.P_apply]; exact (add_assoc ..).trans (by rw [Ascon.add_self, add_zero]), fun e => funext fun i => ?_⟩
  by_cases c : i.val < 64
  · simpa [Ascon128.key, Ascon128.lane, wire, ZMod.val_natCast, Nat.mod_eq_of_lt c] using congrFun (congrArg Prod.fst e) i.val
  · have := congrFun (congrArg Prod.snd e) (i.val - 64 : ℕ)
    simp only [Ascon128.key, Ascon128.lane, ZMod.val_natCast, Nat.mod_eq_of_lt (show i.val - 64 < 64 by omega),
      show 64 + (i.val - 64) = i.val by omega, wire, i.2, dif_pos] at this
    exact this
end Vrf.Symmetric.Rows.Witness
