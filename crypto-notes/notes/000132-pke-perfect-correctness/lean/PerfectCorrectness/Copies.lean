import PerfectCorrectness.SafeCoins
import Shared.Complexity.Circuit.Majority

/-!
# Running many copies of a scheme on safe coins

Two things hold for any scheme: the majority of the copies is right, and the copies together hide whatever one copy hides.
These are parts (b) and (c) of Proposition 8.6.
-/

noncomputable section
namespace PerfectCorrectness.SafeCoins
open Complexity Cryptography Filter Finset Shared

variable {κ m m' : ℕ → ℕ} {X Z V : ℕ → Type} {Fails : ∀ l, X l → Str (m l) → Str (m' l) → Prop} (c : SafeCoins κ Fails)

/-- If every copy that does not fail outputs `v`, then the majority is `v`. -/
theorem majority_right {n : ℕ} (x : X (κ n)) (k k' : Str (κ n)) {output : Fin (c.copies n) → F2} {v : F2}
    (right : ∀ i, ¬Fails (κ n) x (c.sender.coins n k i) (c.receiver.coins n k' i) → output i = v) :
    majority output = v := by
  by_contra wrong
  have few : 2 * #{i | ¬output i = v} < c.copies n := by
    refine (Nat.mul_le_mul_left 2 (card_le_card fun i hi => ?_)).trans_lt (c.minority n x k k')
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact not_not.1 (mt (right i) hi)
  have many := card_le_of_majority_ne wrong
  have total := card_filter_add_card_filter_not (s := univ) fun i => output i = v
  rw [card_univ, Fintype.card_fin] at total
  omega

/-- What an eavesdropper sees of all the copies, if it sees `view (r, r')` of a copy with the coins `r` and `r'`. -/
def views (n : ℕ) {Y : Type} (view : Str (m (κ n)) × Str (m' (κ n)) → Y) : Law (Fin (c.copies n) → Y) :=
  law fun (k : Str (κ n) × Str (κ n)) i => view (c.sender.coins n k.1 i, c.receiver.coins n k.2 i)

variable [∀ l, Coded (Z l)] [∀ l, Nonempty (Z l)] [∀ l, Bits (V l)] [∀ l, Coded (V l)] [∀ l, Coded (Idx (V l))]
  {view : ∀ l, Z l → Str (m l) × Str (m' l) → V l} (efficient : Efficient fun l => Function.uncurry (view l))
  (hκ : PTime enc κ) (hm : PTime enc m) (hm' : PTime enc m') (hZ : Bounded enc Z) (hV : PSpace enc V)
include efficient hκ hm hm' hZ hV

/-- To an eavesdropper the copies look independent. -/
theorem views_look_independent :
    Polynomially fun n S ε => ∀ x, c.views n (view (κ n) x) ≈[S, ε] (law (view (κ n) x)).iid (Fin (c.copies n)) := by
  refine Indistinguishable.forall_of_seq (A := fun n => Z (κ n)) fun x => ?_
  have hN := c.ptime_copies
  replace hm := hm.pull κ hκ
  replace hm' := hm'.pull κ hκ
  have run : PolySize fun n (r : (Fin (c.copies n) → Str (m (κ n))) × (Fin (c.copies n) → Str (m' (κ n)))) i =>
      view (κ n) (x n) (r.1 i, r.2 i) :=
    Efficient.polySize_fix (A := fun n => Z (κ n)) (f := fun n x (r : (_ → _) × (_ → _)) i => view (κ n) x (r.1 i, r.2 i))
      (by efficient [efficient.call₂]) x (hZ.pull κ hκ) (by ptime) (.arrow (by ptime) (hV.pull κ hκ))
  refine ((c.sender.pseudorandom.prod c.receiver.pseudorandom).map run).imp (.of_forall fun n S ε close => ?_)
  rw [← law_pair, unif_prod_unif] at close
  rw [Law.iid, ← law_pi_eq_pi, ← law_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm]
  exact close

/-- If one copy does not tell related inputs apart, then neither do all the copies together. Make the copies independent,
change their inputs one at a time, and tie them together again. -/
theorem views_hide (Related : ∀ l, Z l → Z l → Prop)
    (hides : Polynomially fun n S ε => ∀ x x', Related (κ n) x x' → law (view (κ n) x) ≈[S, ε] law (view (κ n) x')) :
    Polynomially fun n S ε => ∀ x x', Related (κ n) x x' → c.views n (view (κ n) x) ≈[S, ε] c.views n (view (κ n) x') := by
  refine ((c.views_look_independent efficient hκ hm hm' hZ hV).and hides).of_reduces <|
    .linear (by monotonic) (by monotonic) (.const 1) (.const 0)
      ((polyBounded_of_pbound c.ptime_copies.pbound).add (.const 2)) <| .of_forall ?_
  rintro n S ε - ⟨independent, hides⟩ x x' related
  refine (((independent x).trans ((hides x x' related).iid _)).trans (independent x').symm).mono (by omega) ?_
  rw [Fintype.card_fin]
  push_cast
  linarith

end PerfectCorrectness.SafeCoins
