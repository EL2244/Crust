import Mathlib
import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Uniform

/-! # A lottery by priorities

Put all tickets in a random order, once and for all. The first ticket of any set is then a uniform element of that set. For a fixed
order, a circuit finds this ticket without any arithmetic. -/

namespace CircuitMinimization
open Complexity Finset

variable {Ticket : Type} [Fintype Ticket]

/-- An order of the tickets, given by the rank of each. -/
abbrev Ranking (Ticket : Type) [Fintype Ticket] : Type := Ticket ≃ Fin (Fintype.card Ticket)

instance : Nonempty (Ranking Ticket) := ⟨Fintype.equivFin Ticket⟩

/-- The ticket t comes first among those in S. -/
def Wins (ρ : Ranking Ticket) (S : Finset Ticket) (t : Ticket) : Prop := t ∈ S ∧ ∀ t' ∈ S, ρ t ≤ ρ t'

theorem exists_wins (ρ : Ranking Ticket) {S : Finset Ticket} (ne : S.Nonempty) : ∃ t, Wins ρ S t := exists_min_image S ρ ne

theorem Wins.unique {ρ : Ranking Ticket} {S : Finset Ticket} {t t' : Ticket} (h : Wins ρ S t) (h' : Wins ρ S t') : t = t' :=
  ρ.injective (le_antisymm (h.2 t' h'.1) (h'.2 t h.1))

/-- The winner is uniform in S, since exchanging two tickets of S keeps the order uniform. -/
theorem winner_is_uniform {S : Finset Ticket} {winner : Ranking Ticket → Ticket} (wins : ∀ ρ, Wins ρ S (winner ρ)) (φ : Ticket → ℝ) :
    #S * (law winner).ex φ = ∑ t ∈ S, φ t := by
  classical
  obtain ⟨t₀, mem₀⟩ : S.Nonempty := ⟨_, (wins (Fintype.equivFin Ticket)).1⟩
  have fair (t : Ticket) (mem : t ∈ S) : (law winner).mass t = (law winner).mass t₀ := by
    have keeps (u : Ticket) (h : u ∈ S) : Equiv.swap t t₀ u ∈ S := by grind
    have swapped (ρ : Ranking Ticket) : winner ((Equiv.swap t t₀).trans ρ) = Equiv.swap t t₀ (winner ρ) :=
      (wins _).unique ⟨keeps _ (wins ρ).1, fun u h => by simpa using (wins ρ).2 _ (keeps u h)⟩
    refine (pr_unif_equiv ((Equiv.swap t t₀).symm.equivCongr (.refl _)) (winner · = t)).symm.trans (Law.pr_congr (unif _) fun ρ => ?_)
    show winner ((Equiv.swap t t₀).trans ρ) = t ↔ winner ρ = t₀
    rw [swapped, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  have mean (ψ : Ticket → ℝ) : (law winner).ex ψ = (law winner).mass t₀ * ∑ t ∈ S, ψ t := by
    rw [(law winner).ex_eq_sum_of_subset (s := S) fun t h => by obtain ⟨ρ, rfl⟩ := mem_support_law.1 h; exact (wins ρ).1, mul_sum]
    exact sum_congr rfl fun t mem => by rw [fair t mem]
  have total := mean fun _ => 1
  rw [Law.ex_const, sum_const, nsmul_one] at total
  rw [mean, ← mul_assoc, mul_comm (#S : ℝ), ← total, one_mul]

/-- The tickets come in lots, which an input enters as a whole. A circuit returns the prize of the winning lot, at a cost proportional to
the number of lots, however many tickets there are. -/
theorem exists_prize_circuit {Lot α β : Type} [Bits α] [Bits β] [Zero β] (ρ : Ranking Ticket) (lot : Ticket → Lot)
    {enters : Lot → α → F2} {prize : Lot → α → β} {s : ℕ} (cheap : ∀ l, HasCirc (enters l) s) (wired : ∀ l, IsProj (prize l))
    (m : ℕ) (lots : Finset Lot) (few : #lots ≤ m) : ∃ ψ : α → β, HasCirc ψ (m * (s + 3 * len β)) ∧
      ∀ a S t, (∀ t, t ∈ S ↔ lot t ∈ lots ∧ enters (lot t) a = 1) → Wins ρ S t → ψ a = prize (lot t) a := by
  classical
  induction m generalizing lots with
  | zero =>
    exact ⟨fun _ => 0, (IsProj.const 0).hasCirc, fun a S t hS wins => by
      have := card_pos.2 ⟨_, ((hS t).1 wins.1).1⟩; omega⟩
  | succ m ih =>
    by_cases ne : (univ.filter fun t => lot t ∈ lots).Nonempty
    case neg => exact ⟨fun _ => 0, (IsProj.const 0).hasCirc, fun a S t hS wins =>
      (ne ⟨t, mem_filter.2 ⟨mem_univ _, ((hS t).1 wins.1).1⟩⟩).elim⟩
    -- If the lot of the very first ticket is entered, it wins. Otherwise we can forget that lot.
    obtain ⟨first, mem, earliest⟩ := exists_wins ρ ne
    replace mem := (mem_filter.1 mem).2
    obtain ⟨ψ, circuit, correct⟩ := ih (lots.erase (lot first)) (by rw [card_erase_of_mem mem]; omega)
    refine ⟨_, (HasCirc.ite (cheap (lot first)) ((wired (lot first)).hasCirc (s := 0)) circuit).mono (le_of_eq (by ring)),
      fun a S t hS wins => ?_⟩
    split
    next entered =>
      rw [wins.unique ⟨(hS _).2 ⟨mem, entered⟩, fun t' ht' => earliest t' (mem_filter.2 ⟨mem_univ _, ((hS t').1 ht').1⟩)⟩]
    next out =>
      refine correct a S t (fun t => (hS t).trans ?_) wins
      rw [mem_erase]
      exact ⟨fun h => ⟨⟨fun e => out (e ▸ h.2), h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

end CircuitMinimization
