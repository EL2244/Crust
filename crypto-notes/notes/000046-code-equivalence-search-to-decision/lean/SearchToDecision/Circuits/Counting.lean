import Shared.Complexity.Circuit.Boolean

/-!
# Counting with a linear number of gates

To test whether at least `t` of `m` bits are ones, let a chain of full adders turn them into about `m/2` carries, of which half as
many are ones, and repeat.
-/

noncomputable section
namespace SearchToDecision
open Complexity
open BitVec (adcb)
open Fintype (card)
open scoped Finset

theorem card_ones_succ {m : ℕ} (b : Fin (m + 1) → Bool) : #{i | b i} = (b 0).toNat + #{i : Fin m | b i.succ} := by
  rw [Fin.card_filter_univ_succ']
  cases b 0 <;> rfl

/-- The full adder `adcb` gives the two binary digits of a sum of three bits. -/
theorem adcb_spec : ∀ a b c : Bool, a.toNat + b.toNat + c.toNat = 2 * (adcb a b c).1.toNat + (adcb a b c).2.toNat := by decide

/-- A chain of adders halves both the number of bits and the number of ones. -/
theorem exists_halving : ∀ m : ℕ, ∃ h, 2 * h ≤ m + 1 ∧ ∃ carries : Bool × (Fin m → Bool) → Fin h → Bool,
    HasCirc carries (28 * m) ∧ ∀ c b, #{i | carries (c, b) i} = (c.toNat + #{i | b i}) / 2
  | 0 => ⟨0, by omega, fun _ _ => false, (IsProj.const _).hasCirc, by decide⟩
  | 1 => ⟨1, le_rfl, fun x _ => x.1 && x.2 0, (HasCirc.table _).mono (by simp), by decide⟩
  | m + 2 => by
    obtain ⟨h, half, carries, circuit, count⟩ := exists_halving m
    let added (x : Bool × (Fin (m + 2) → Bool)) := adcb x.1 (x.2 0) (x.2 (Fin.succ 0))
    refine ⟨h + 1, by omega, fun x => Fin.cons (added x).1 (carries ((added x).2, fun i => x.2 i.succ.succ)), ?_, fun c b => ?_⟩
    · have table : HasCirc (fun x : Bool × Bool × Bool => adcb x.1 x.2.1 x.2.2) 56 := (HasCirc.table _).mono (by simp)
      have adder : HasCirc added 56 :=
        table.comp_proj (f := fun x : Bool × (Fin (m + 2) → Bool) => (x.1, x.2 0, x.2 (Fin.succ 0))) (by fun_prop)
      have rest : HasCirc (fun x : (Bool × (Fin (m + 2) → Bool)) × Bool × Bool =>
          carries (x.2.2, fun i => x.1.2 i.succ.succ)) (28 * m) := circuit.comp_proj (by fun_prop)
      exact (adder.share (rest.share (t := 0) (IsProj.id.fst.snd.fst.cons IsProj.id.snd).hasCirc)).mono (by omega)
    · have sum := adcb_spec c (b 0) (b (Fin.succ 0))
      rw [card_ones_succ, card_ones_succ b, card_ones_succ fun i : Fin (m + 1) => b i.succ]
      simp only [Fin.cons_zero, Fin.cons_succ, count, added]
      omega

theorem hasCirc_le_ones_fin (m t : ℕ) : HasCirc (fun b : Fin m → Bool => decide (t ≤ #{i | b i})) (84 * m) := by
  induction m using Nat.strong_induction_on generalizing t with | _ m ih =>
  obtain rfl | rfl | two : m = 0 ∨ m = 1 ∨ 2 ≤ m := by omega
  · exact (IsProj.const (decide (t ≤ 0))).hasCirc
  · exact (HasCirc.table _).mono (by simp)
  obtain ⟨h, half, carries, circuit, count⟩ := exists_halving m
  -- An extra one makes an odd threshold even.
  refine (((ih h (by omega) ((t + 1) / 2)).comp (circuit.comp_proj ((IsProj.const t.bodd).prodMk .id))).mono (by omega)).congr ?_
  intro b
  rw [count, decide_eq_decide, ← Nat.mod_two_of_bodd]
  omega

theorem hasCirc_le_ones {τ : Type} [Fintype τ] (t : ℕ) : HasCirc (fun b : τ → Bool => decide (t ≤ #{i | b i})) (84 * card τ) := by
  let e := (Fintype.equivFin τ).symm
  refine ((hasCirc_le_ones_fin (card τ) t).comp_proj (f := fun (b : τ → Bool) i => b (e i)) (.pi fun _ => .apply _)).congr ?_
  intro b
  rw [show #{i | b (e i)} = #{i | b i} from Finset.card_equiv e (by simp)]

end SearchToDecision
