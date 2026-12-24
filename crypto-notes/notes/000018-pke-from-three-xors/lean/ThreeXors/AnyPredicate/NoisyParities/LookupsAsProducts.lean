import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps
import ThreeXors.Pads.TwoPartDecomposition.ManyLookups

/-! # A two-part decomposition that names its digest

Given one digest that serves each of K lookups, every function of them is a part for the referee plus a sum of products
over the players (`gameSt`). This is a form of Lemma 17.18(a). The rounds need the digest itself, because it becomes the
address of the next table.

This belongs to step 4 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

noncomputable section
namespace NoisyParity
open Pke Pke.Halving.GameStep Finset Pke.Keys Pke.BiasedNoise.Node

/-- Split each lookup between the referee and the players. Then halve the degree of Φ in the players' shares Q times,
each time with a fresh digest and fresh players. -/
theorem gameSt (S0 : Halving.ExpansionBeforeHalving) (Ha : Halving.OneHalving) (Ro : Halving.RepeatedHalving) :
    DigestDecomposesLookups := fun K f T m a b Q A B hT hK ⟨ζ, c, d, hζ⟩ hA hB => by
  classical
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have one : 1 ≤ T * 2 ^ b := Nat.mul_pos hT (Nat.two_pow_pos b)
  -- The referee's coefficients are monomials in those for single lookups. There are Q + 1 digests, side by side.
  obtain ⟨E, -, ex⟩ :=
    Fil.expand (ζ := ζ) (c := c) (N := Q + 1) (n := Q + 1) ((lists (a := a) (K := K) le_rfl).trans (pw hA))
  let Z (x : Pt K f (Q + 1) T → F2) : Fin (Q + 1) → V m := fun q => vw ζ q x
  refine ⟨Pl (Q + 1) T, inferInstance, Fin (Q + 1) → V m, inferInstance, fun p y => Z (enc p y),
    fun r p y => mon c (E r) (enc p y), by simp, ?_, fun Φ S => ?_⟩
  · simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← pow_mul, mul_comm m]
  -- The first digest splits each lookup into the referee's share v and the players' share.
  choose v hv hη using fun l => Halving.GameStep.round hζ S 0 (e := 0) (Fil.const 1) l
  simp only [one_mul] at hη
  -- Expand Φ as a polynomial in the players' shares, with coefficients for the referee.
  have start := S0 _ _ _ (gH K f) (fun l => v l + leaf S l) v (Fil ζ c 1) Fil.graded hv Φ
  -- Halve its degree Q times. What is left belongs to the referee, up to a sum B' of products over the players.
  obtain ⟨B', hB', fil⟩ := Ro _ _ _ (gH K f) (fun l => v l + leaf S l) (fun q => Fil ζ c (q + 1) ((q + 1) * K)) Q
    (2 ^ ((Q + 1) * K * (a + Q + 1)) * (4 * (T * 2 ^ b)) ^ K) (fun _ => Fil.const 0) (fun _ _ _ h h' => h.add h')
    (fun q hq σ hσ k M hM => by
      have := step hζ S Ha one ⟨q + 1, by omega⟩ (Nat.le_add_left 1 q)
        (lists (Nat.mul_le_mul_right K (show q + 1 ≤ Q + 1 by omega))) hσ hv hη M hM
      rwa [show (q + 1) * K + K = (q + 1 + 1) * K by ring] at this)
    (by rwa [Fintype.card_fin]) _ (by simpa only [Fintype.card_fin, zero_add, one_mul] using start)
  rw [Fintype.card_fin] at hB'
  -- List the products, and write the referee's part as a function of the digests and the blocks.
  obtain ⟨g, free, e⟩ := (hB'.mono (count.trans (pw hB))).exists_fin
  obtain ⟨W₀, det, sum⟩ := ex _ fil
  choose W hW using fun r => factor (fun x : Pt K f (Q + 1) T → F2 => (Z x, gY x)) _ fun x x' e =>
    det r x x' (congrArg Prod.snd e) fun q _ => congrFun (congrArg Prod.fst e) q
  refine ⟨fun r ξ y => W r (ξ, y), fun ι i p y => g ι i (enc p y),
    fun ι i p y y' h => free ι i _ _ fun c hc => ?_, fun p y => ?_⟩
  -- Each factor ignores the block of its player.
  · rcases c with c | ⟨j, b⟩
    · rfl
    · exact congrFun (h j fun e => hc (e ▸ mem_image.2 ⟨b, mem_univ _, rfl⟩)) b
  -- The two parts add up to Φ of the lookups.
  · have h := sum (enc p y)
    rw [e, Pi.add_apply, Finset.sum_apply] at h
    simp only [Finset.prod_apply, hW, Pi.add_apply, add_add_cancel_left] at h
    exact (add_add_cancel_right ..).symm.trans (congrArg (· + _) h)

end NoisyParity
