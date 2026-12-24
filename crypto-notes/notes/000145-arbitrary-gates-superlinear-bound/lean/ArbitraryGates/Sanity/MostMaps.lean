import ArbitraryGates.Bets.WideGates
import ArbitraryGates.Background.Cost
import Shared.Complexity.Boolean.Counting
import Shared.Complexity.Circuit.Bridge
import Shared.LinearAlgebra.GrowthTactic

/-! # Most maps need about n² wires

The paper quotes this as background. For us it tests that the model has no free way of moving information.

A circuit with n² / 4 wires has at most n / 2 gates that read more than n / 2 bits. Once their values are given, the
rest is an ordinary circuit with about 2^(n/2) gates. So the map is described by this circuit and by n / 2 bits for each
input, whereas most maps need `n` bits for each input. -/

noncomputable section
namespace ArbitraryGates.Sanity
open Complexity Filter Finset Superlinear
set_option synthInstance.maxSize 4096
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n q s E : ℕ}

/-- Given the values of the wide gates, an ordinary circuit looks up each of the other gates in its table. -/
theorem hasCirc_withBet (C : Circuit ι κ) (q : ℕ) :
    HasCirc (fun p : (ι → Bool) × (Wide C q → Bool) => (withBet C p.2).eval p.1) (C.wires * (2 ^ q * (q + 2))) := by
  let Input := (ι → Bool) × (Wide C q → Bool)
  have read {I : Type} [Finite I] (source : I → Source ι C.size) :
      IsProj fun (p : Input × (Fin C.size → Bool)) a => (source a).value p.1.1 p.2 :=
    IsProj.pi fun a => by unfold Input; cases source a <;> simp only [Source.value] <;> fun_prop
  have table (g : Gate) (narrow : g.arity ≤ q) : HasCirc g.fn (g.arity * (2 ^ q * (q + 2))) := by
    obtain ⟨_ | r, fn⟩ := g
    · exact (IsProj.const (fn Fin.elim0)).hasCirc.congr fun x => congrArg fn (funext fun a => a.elim0)
    · exact (HasCirc.table fn).mono (le_trans (by simp; gcongr <;> omega) (Nat.le_mul_of_pos_left _ r.succ_pos))
  have gate (j) : HasCirc (fun p : Input × (Fin C.size → Bool) =>
      if wide : q < (C.gate j).arity then p.1.2 ⟨j, wide⟩ else (C.gate j).fn fun a => (C.arg j a).value p.1.1 p.2)
      ((C.gate j).arity * (2 ^ q * (q + 2))) := by
    split_ifs with wide
    exacts [IsProj.hasCirc (by unfold Input; fun_prop), (table _ (Nat.le_of_not_lt wide)).comp_proj (read _)]
  have values : HasCirc (fun (p : Input) (j : Fin C.size) => (withBet C p.2).value p.1 j)
      (C.wires * (2 ^ q * (q + 2))) := by
    rw [C.wires_eq_sum, sum_mul]
    refine hasCirc_in_order gate fun p j known earlier => .symm (((withBet C p.2).value_eq p.1 j).trans ?_)
    split_ifs with wide
    · exact congrFun (dite_eq_left wide) _
    refine (congrFun (dite_eq_right wide) _).trans (congrArg (C.gate j).fn (funext fun a => ?_))
    show (C.arg j a).value _ _ = _
    rcases source : C.arg j a with _ | _ | i
    exacts [rfl, rfl, (earlier i (C.acyclic _ _ _ source)).symm]
  exact (values.share ((read C.out).hasCirc (s := 0))).congr fun p => funext ((withBet C p.2).eval_eq p.1)

/-- So a circuit with `q * E` wires is an ordinary circuit with `E` further inputs, for which every `x` has a good
setting. -/
theorem exists_narrow_part (C : Circuit ι κ) (wires : C.wires ≤ q * E) : ∃ G : (ι ⊕ Fin E → Bool) → κ → Bool,
    HasCirc G (q * E * (2 ^ q * (q + 2))) ∧ ∀ x, ∃ wide, G (Sum.elim x wide) = C.eval x := by
  obtain ⟨slot⟩ : Nonempty (Wide C q ↪ Fin E) :=
    Function.Embedding.nonempty_of_card_le ((few_wide_gates C wires).trans (Fintype.card_fin E).ge)
  have inputs : IsProj fun y : ι ⊕ Fin E → Bool => (fun i => y (.inl i), fun j => y (.inr (slot j))) := by fun_prop
  refine ⟨_, ((hasCirc_withBet C q).comp_proj inputs).mono (Nat.mul_le_mul_right _ wires), fun x =>
    ⟨Function.extend slot (fun j => C.value x j) default, ?_⟩⟩
  simpa only [Sum.elim_inl, Sum.elim_inr, slot.injective.extend_apply] using eval_withBet C q x

/-- An ordinary circuit with well under 2ⁿ / n gates is described by 2ⁿ bits. -/
theorem few_small_circuits (ι κ : Type) [Fintype ι] [Fintype κ] (pos : 0 < n)
    (small : n * (4 * (Fintype.card ι + 2 + s) + Fintype.card κ) ≤ 2 ^ n) :
    ∃ A : Finset ((ι → Bool) → κ → Bool), #A ≤ 2 ^ 2 ^ n ∧ ∀ G, HasCirc G s → G ∈ A := by
  obtain ⟨A, few, all⟩ := exists_finset_mapInSize ι κ s
  have := (Nat.le_mul_of_pos_left _ pos).trans small
  refine ⟨A, few.trans ?_, fun G cheap => all G (hasCirc_iff_mapInSize.1 cheap)⟩
  calc _ ≤ (2 ^ n) ^ (2 * s) * (2 ^ n) ^ Fintype.card κ := by gcongr <;> omega
    _ = 2 ^ (n * (2 * s + Fintype.card κ)) := by rw [← pow_add, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left n (by omega)).trans small)

/-- **Most maps need about n² wires.** The fraction of the maps on `n` bits that have a circuit with n² / 5 wires is
doubly exponentially small. -/
theorem most_maps_need_many_wires :
    ∀ᶠ n in atTop, (unif ((Fin n → F2) → Fin n → F2)).pr (fun f => HasWires f (n ^ 2 / 5)) ≤ 1 / 2 ^ 2 ^ n := by
  classical
  obtain ⟨q₀, grows⟩ : ∃ q₀, ∀ q ≥ q₀, 1000 * q ^ 4 ≤ 2 ^ q := by growth
  refine eventually_atTop.2 ⟨2 * q₀ + 10, fun n large => ?_⟩
  obtain ⟨q, half⟩ : ∃ q, 2 * q ≤ n ∧ n ≤ 2 * q + 1 := ⟨n / 2, by omega⟩
  have wires : n ^ 2 / 5 ≤ q * q := Nat.div_le_of_le_mul <| by
    linarith [Nat.mul_le_mul half.2 half.2, Nat.mul_le_mul_left q (show 5 ≤ q by omega)]
  obtain ⟨A, few, all⟩ := few_small_circuits (n := n) (s := q * q * (2 ^ q * (q + 2))) (Idx (Word n) ⊕ Fin q)
      (Idx (Word n)) (by omega) <|
    calc _ ≤ 1000 * (q * q * q * q) * 2 ^ q := by
          simp only [Fintype.card_sum, card_idx]
          cost [show n ≤ 3 * q by omega]
      _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_right _ (by linarith [grows q (by omega)])
      _ ≤ 2 ^ n := by rw [← pow_add]; exact two_pow_le
  -- A description is a small circuit together with the values of the wide gates on each input.
  let descriptions := A ×ˢ (univ : Finset (Word n → Fin q → Bool))
  have count : #{f : Word n → Word n | HasWires f (n ^ 2 / 5)} ≤ #descriptions := by
    refine (card_le_card fun f easy => ?_).trans (card_image_le
      (f := fun (G, wide) x => ofTruthValues (Word n) (G (Sum.elim (truthValues x) (wide x)))))
    obtain ⟨C, thin, computes⟩ := (mem_filter.1 easy).2
    obtain ⟨G, cheap, right⟩ := exists_narrow_part C (thin.trans wires)
    choose wide right using right
    exact mem_image.2 ⟨(G, fun x => wide (truthValues x)), mem_product.2 ⟨all G cheap, mem_univ _⟩,
      by simp [right, computes]⟩
  have short : #descriptions * 2 ^ 2 ^ n ≤ Fintype.card (Word n → Word n) := by
    rw [card_product, card_univ, card_strings, card_strings (Word n → Word n)]
    lengths
    calc _ ≤ 2 ^ 2 ^ n * 2 ^ (2 ^ n * q) * 2 ^ 2 ^ n := by gcongr
      _ = 2 ^ (2 ^ n * (q + 2)) := by ring
      _ ≤ _ := two_pow_le (Nat.mul_le_mul_left _ (by omega))
  rw [pr_unif, div_le_div_iff₀ (mod_cast Fintype.card_pos) (by positivity), one_mul]
  exact_mod_cast (Nat.mul_le_mul_right _ count).trans short

end ArbitraryGates.Sanity
