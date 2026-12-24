import Vrf.Ring.Statement.Instance
import Vrf.Ring.Proof.Circuit
/-! # Without the selector's checks the circuit admits a key that the ring does not list -/
noncomputable section
namespace Vrf.Ring.Witness
open Classical Vrf.Ascon Finset
variable (K : Type) [Field K] [Algebra (ZMod 2) K] (β : Fin 128 → K) (k : KeyBits) (a b : Block)

/-- Three strings other than `v` that sum to `v`. -/
def three (v : Block) : Fin 3 → Block := ![v + fun i _ => if i = 0 then 1 else 0, v + fun i _ => if i = 1 then 1 else 0,
  v + fun i _ => if i = 0 ∨ i = 1 then 1 else 0]
theorem three_ne (v : Block) (j) : three v j ≠ v := fun h => by
  fin_cases j
  · simpa [three] using congrFun₂ h 0 0
  · simpa [three] using congrFun₂ h 1 0
  · simpa [three] using congrFun₂ h 0 0
theorem three_sum (v : Block) : three v 0 + three v 1 + three v 2 = v := by
  funext i j
  simp only [three, Matrix.cons_val, Pi.add_apply]
  generalize v i j = u; revert u; fin_cases i <;> decide
/-- Without the one-hot checks the table admits the sum of three listed keys. -/
theorem table_outsider (hβ : LinearIndependent (ZMod 2) β) : ∃ (g : Fin 3 → Block) (y : Wire (Fin.cons 2 0) → ZMod 2),
    (∀ i, g i ≠ asconF k.key a) ∧ (Wires.read y).k = k.key ∧ ∀ n, (∀ p, n ≠ .inl (.oneHot p)) →
      constraint β ⟨fun i => g (i 0), asconF k.key b, a, b⟩ n (fun i => algebraMap _ K (y i)) = 0 := by
  haveI : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have h := (circuitExact K β hβ (Fin.cons 2 0) ⟨fun _ => asconF k.key a, asconF k.key b, a, b⟩ _).2 ⟨k.key, 0, rfl, rfl, rfl⟩
  have hs : (Wires.honest (c := Fin.cons 2 0) a b k.key 0).s = selector 0 := rfl
  have hk : (Wires.honest (c := Fin.cons 2 0) a b k.key 0).k = k.key := rfl
  dsimp only at h
  generalize Wires.honest (c := Fin.cons 2 0) a b k.key 0 = w at h hs hk
  generalize asconF k.key a = pk at h
  refine ⟨three pk, ({ w with s := fun _ _ => 1 } : Wires _ _).write, three_ne _, hk, fun n hn => ?_⟩
  rcases n with (j | ⟨g, i, j⟩ | p | r) | n
  · exact h (.inl (.product j))
  · exact h (.inl (.gap g i j))
  · exact absurd rfl (hn p)
  · refine Eq.trans (congrArg (_ + ·) ?_) (h (.inl (.key r)))
    show lookUp (fun i : Digits (Fin.cons 2 0 : Fin 9 → ℕ) => pack β (Ascon.map (algebraMap _ K) (three pk (i 0))) r) (fun _ _ => algebraMap _ K (1 : ZMod 2)) =
      lookUp (fun _ => pack β (Ascon.map (algebraMap _ K) pk) r) fun a j => algebraMap _ K (w.s a j)
    have f : ∀ (i : Fin 9) j, full (t := 9) (c := Fin.cons 2 0) (fun _ _ => algebraMap (ZMod 2) K 1) i j = 1 := fun i j => by
      refine Fin.lastCases ?_ (fun j => by simp [full]) j
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [full, CharTwo.two_eq_zero]
    have e : Function.Bijective fun i : Digits (Fin.cons 2 0 : Fin 9 → ℕ) => (i 0 : Fin 3) :=
      ⟨fun i j h => funext fun t => Fin.cases h (fun _ => Subsingleton.elim (α := Fin 1) ..) t, fun i => ⟨Fin.cons i 0, rfl⟩⟩
    rw [hs, show (fun a j => algebraMap (ZMod 2) K (selector (c := (Fin.cons 2 0 : Fin 9 → ℕ)) 0 a j)) = selector 0 from
      funext₂ fun a j => by simp only [selector]; split <;> simp, lookUp_selector]
    simp only [lookUp, f, prod_const_one, mul_one]
    rw [(e.sum_comp fun i : Fin 3 => pack β (Ascon.map (algebraMap _ K) (three pk i)) r).trans (Fin.sum_univ_three _), ← pack_add, ← pack_add,
      ← Ascon.map_add, ← Ascon.map_add, three_sum]
  · show algebraMap _ K _ * algebraMap _ K _ + algebraMap _ K _ = 0
    rw [← map_mul, ← _root_.map_add, map_eq_zero_iff _ (algebraMap (ZMod 2) K).injective]
    generalize Wires.write _ n = b; revert b; decide
end Vrf.Ring.Witness
