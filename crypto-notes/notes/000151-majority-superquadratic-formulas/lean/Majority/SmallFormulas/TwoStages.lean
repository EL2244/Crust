import Majority.Background.FormulaSize
import Majority.Background.Restrictions

/-!
# Restricting in two stages

A restriction of rate p q is a restriction of rate p followed by one of rate q. If the first has left a small formula,
then the second rarely keeps several of its variables.
-/

namespace Majority.SmallFormulas
open Complexity Finset

variable {ι : Type} [Fintype ι] {p q : ℝ}

theorem ex_restrict_mul (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) (g : BoolFn ι) (φ : BoolFn ι → ℝ) :
    ((ℛ ι (p * q)).ex fun ρ => φ (g ↾ ρ)) = (ℛ ι p).ex fun ρ => (ℛ ι q).ex fun ρ' => φ (g ↾ ρ ↾ ρ') := by
  unfold Majority.restrict
  simp only [randomRestriction_mul p0 p1 q0 q1, Law.ex_bind, Law.ex_map, Restriction.fill_andThen]

variable [DecidableEq ι]

theorem isConstant_of_L_eq_zero {g : BoolFn ι} (h : L g = 0) : IsConstant g :=
  by_contra fun ne => (relevant_nonempty ne).ne_empty (by simpa [h] using card_relevant_le_L g)

theorem two_le_card_relevant {g : BoolFn ι} (h : 2 ≤ L g) : 2 ≤ #(relevant g) := by
  by_contra few
  suffices ∃ F : DeMorganFormula ι, F.eval = g ∧ F.size ≤ 1 by obtain ⟨F, rfl, _⟩ := this; have := L_le_size F; omega
  by_cases const : IsConstant g
  · exact const.exists_eq.elim fun b e => ⟨.const b, e.symm, Nat.zero_le _⟩
  obtain ⟨i, hi⟩ := relevant_nonempty const
  obtain ⟨y, hy⟩ := mem_relevant.1 hi
  have agree {x z : ι → Bool} (e : x i = z i) : g x = g z :=
    dependsOn_relevant g fun j hj => card_le_one.1 (by omega) i hi j hj ▸ e
  refine ⟨.lit i (y i == g y), funext fun x => ?_, le_rfl⟩
  have same := @agree x y
  have other := @agree x (flipAt i y)
  rw [flipAt_self] at other
  rw [DeMorganFormula.eval]
  revert same other hy
  cases x i <;> cases y i <;> cases g y <;> simp +contextual

/-- A formula of size L keeps `k` variables with probability at most (L q)^k. -/
theorem pr_le_card_relevant (h0 : 0 ≤ q) (h1 : q ≤ 1) (g : BoolFn ι) (k : ℕ) :
    ((ℛ ι q).pr fun ρ => k ≤ #(relevant (g ↾ ρ))) ≤ L g ^ k * q ^ k :=
  calc _ ≤ (ℛ ι q).pr fun ρ => k ≤ #(relevant g ∩ free ρ) := Law.pr_mono _ fun ρ h => h.trans <| card_le_card fun i hi => by
        obtain ⟨x, hx⟩ := mem_relevant.1 hi
        rw [Majority.restrict, fill_flipAt] at hx
        split_ifs at hx with h
        exacts [mem_inter.2 ⟨mem_relevant.2 ⟨_, hx⟩, h⟩, (hx rfl).elim]
    _ = (randomSubset ι q).pr fun J => k ≤ #(relevant g ∩ J) := by
        simpa only [Law.pr_eq, Law.ex_const] using ex_free_fill (p := q) fun J _ => if k ≤ #(relevant g ∩ J) then 1 else 0
    _ ≤ (#(relevant g) : ℝ) ^ k * q ^ k := (pr_le_card_inter h0 h1 _ k).trans (by gcongr; exact_mod_cast Nat.choose_le_pow _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (card_relevant_le_L g) k) (by positivity)

end Majority.SmallFormulas
