import CostOfPrivacy.Statements
import Shared.Probability.Basic

/-!
# The inner product, and with it every function, from OT

Alice has a vector `a` and Bob a vector `b`. In round `t` she offers him `sₜ` and `sₜ + aₜ` for a random bit `sₜ`, and
he takes `sₜ + aₜ bₜ`. At the end she announces the sum of her random bits, and he the sum of what he got.

Every function is an inner product of length `2ⁿ`: of Alice's row of the truth table with the indicator of Bob's input.
-/

noncomputable section

namespace CostOfPrivacy.InnerProduct

variable {m n : ℕ} (a b : Str n → Str m)

/-- The `t`th bit of a string. -/
def bitAt (s : Str m) (t : ℕ) : Bit := if h : t < m then s ⟨t, h⟩ else 0

abbrev protocol : HybridProtocol n Bit where
  Coins := Str m
  coins _ := unif (Str m)
  rounds := m + 1
  sender messages := if messages.length < m then some 0 else none
  offer _ v choice := bitAt v.coins v.messages.length + bitAt (a v.input) v.messages.length * choice
  choice _ v := bitAt (b v.input) v.messages.length
  send j v := if v.messages.length < m then 0 else if j = 0 then ∑ t, v.coins t else v.transferred.sum
  output _ v := ∑ j, v.messages.headD 0 j

/-- The first `t` bits of a string, latest first. -/
def firstBits (s : Str m) : ℕ → List Bit
  | 0 => []
  | t + 1 => bitAt s t :: firstBits s t

theorem length_firstBits (s : Str m) (t : ℕ) : (firstBits s t).length = t := by
  induction t <;> simp [firstBits, *]

theorem sum_firstBits (s : Str m) : (firstBits s m).sum = ∑ t, s t := by
  have partial_sums (t : ℕ) : (firstBits s t).sum = ∑ i : Fin t, bitAt s i := by
    induction t with
    | zero => rfl
    | succ t ih => rw [firstBits, List.sum_cons, ih, Fin.sum_univ_castSucc, add_comm]; rfl
  simp [partial_sums, bitAt]

variable (x : Inputs 2 n) (c : Fin 2 → Str m)

/-- All that Bob gets from the OTs. -/
def got : Str m := c 0 + a (x 0) * b (x 1)

theorem sum_got : ∑ t, got a b x c t = ∑ t, c 0 t + ∑ t, a (x 0) t * b (x 1) t := Finset.sum_add_distrib

theorem view_of_le {t : ℕ} (ht : t ≤ m) (j : Fin 2) : (protocol a b).view x c t j =
    ⟨x j, c j, List.replicate t fun _ => 0, if j = 0 then [] else firstBits (got a b x c) t⟩ := by
  induction t generalizing j with
  | zero => simp [HybridProtocol.view, firstBits]
  | succ t ih =>
    have lt : t < m := ht
    fin_cases j <;> simp [HybridProtocol.view, ih lt.le, lt, List.replicate_succ, firstBits, bitAt, got]

theorem final_view (j : Fin 2) : (protocol a b).view x c (m + 1) j =
    ⟨x j, c j, (fun i => if i = 0 then ∑ t, c 0 t else ∑ t, got a b x c t) :: List.replicate m fun _ => 0,
      if j = 0 then [] else firstBits (got a b x c) m⟩ := by
  simp +contextual [HybridProtocol.view, view_of_le a b x c le_rfl, sum_firstBits]

theorem computesPrivately : (protocol a b).ComputesPrivately m fun x => ∑ t, a (x 0) t * b (x 1) t where
  correct x j := by
    rw [HybridProtocol.views, Law.pr_map]
    refine Law.pr_eq_one _ fun c => ?_
    simp [final_view, Fin.sum_univ_two, sum_got, CharTwo.add_cancel_left]
  calls x v hv := by
    obtain ⟨c, -, rfl⟩ := Law.mem_support_map.1 hv
    simp [final_view, length_firstBits]
  privacy j x x' input output := by
    simp only [HybridProtocol.views, Law.map_map, final_view, ← unif_pi]
    obtain rfl | rfl := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
    · simp only [sum_got, output, ite_true]
      rw [input]
    -- Bob sees the same if Alice's random bits absorb the change in the products.
    let change : Fin 2 → Str m := ![a (x 0) * b (x 1) - a (x' 0) * b (x' 1), 0]
    refine (law_congr fun c => ?_).trans (law_comp (law_add_right change) _)
    have same : got a b x' (c + change) = got a b x c := by
      simp only [got, change, Pi.add_apply, Matrix.cons_val_zero]; abel
    have sums : ∑ t, (c + change) 0 t = ∑ t, c 0 t := by
      have := sum_got a b x' (c + change)
      rw [same, sum_got, output] at this
      exact (add_right_cancel this).symm
    rw [same, sums, input, show (c + change) 1 = c 1 from add_zero _]

end InnerProduct

theorem inner_product_protocol : InnerProductProtocol := fun _ => ⟨_, _, InnerProduct.computesPrivately id id⟩

theorem ots_suffice : OTsSuffice := by
  intro n f
  have column : Fin (2 ^ n) ≃ Str n := (Fintype.equivFinOfCardEq (by simp [Str])).symm
  let row (x : Str n) : Str (2 ^ n) := fun t => f ![x, column t]
  let indicator (y : Str n) : Str (2 ^ n) := fun t => if t = column.symm y then 1 else 0
  have inner : (fun x : Inputs 2 n => ∑ t, row (x 0) t * indicator (x 1) t) = f := funext fun x => by
    simpa [row, indicator] using congrArg f (show ![x 0, x 1] = x from FinVec.etaExpand_eq x)
  exact ⟨_, _, inner ▸ InnerProduct.computesPrivately row indicator⟩

end CostOfPrivacy
