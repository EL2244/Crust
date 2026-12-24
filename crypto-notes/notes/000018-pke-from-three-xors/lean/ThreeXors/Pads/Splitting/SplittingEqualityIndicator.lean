import Mathlib
import Foundations.Math.F2
import Foundations.Extra

/-! # Splitting the indicator of equal copies

Lemma 18.18. Up to a function supported on tuples of distinct values, the indicator that g values coincide is a sum of
at most 2^g products of two functions, on complementary nonempty sets of positions (`nonempty_eqSplit`). The reason is
that ordered values around a cycle are all equal exactly when no edge is a rise. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Node

open Finset

/-- The paper's J_g, which indexes the products: the sets of edges of a cycle of length `g` that omit at least two
edges. -/
abbrev Split (g : ℕ) : Type := {E : Finset (Fin g) // #E + 2 ≤ g}

theorem card_split_le (g : ℕ) : Fintype.card (Split g) ≤ 2 ^ g :=
  (Fintype.card_subtype_le _).trans_eq (by simp)

/-- The conclusion of Lemma 18.18. The indicator that `g` values in `N` coincide is `δ + ∑ j, α j * β j`, where `δ`
vanishes unless the values are distinct, and `α j` and `β j` read complementary sets of positions. -/
structure EqSplit (g : ℕ) (N : Type) [DecidableEq N] where
  /-- The term that vanishes unless the values are pairwise distinct. -/
  δ : (Fin g → N) → F2
  /-- The set of positions on which the first factor depends. -/
  S : Split g → Finset (Fin g)
  /-- The first factor of each product. -/
  α : Split g → (Fin g → N) → F2
  /-- The second factor of each product. -/
  β : Split g → (Fin g → N) → F2
  injective : ∀ b, δ b ≠ 0 → Function.Injective b
  nonempty : ∀ j, (S j).Nonempty
  compl_nonempty : ∀ j, (S j)ᶜ.Nonempty
  α_dep : ∀ j, DependsOn (α j) (S j)
  β_dep : ∀ j, DependsOn (β j) ((S j)ᶜ : Finset (Fin g))
  eq : ∀ b, (if ∀ u v, b u = b v then 1 else 0) = δ b + ∑ j, α j b * β j b

section Cycle

variable {n : ℕ} {N : Type} [LinearOrder N]

/-- If no edge of the cycle is a rise, then all values coincide. -/
private theorem eq_of_forall_le {b : Fin (n + 1) → N} (h : ∀ u, b (u + 1) ≤ b u) (u v : Fin (n + 1)) : b u = b v := by
  have anti : Antitone b := Fin.antitone_iff_succ_le.2 fun i => Fin.coeSucc_eq_succ ▸ h i.castSucc
  have wrap : b 0 ≤ b (Fin.last n) := Fin.last_add_one n ▸ h (Fin.last n)
  have le (x y : Fin (n + 1)) : b x ≤ b y := (anti (Fin.zero_le x)).trans (wrap.trans (anti (Fin.le_last y)))
  exact (le u v).antisymm (le v u)

/-- If every edge except one is a rise, then the values are pairwise distinct. -/
private theorem injective_of_forall_lt {b : Fin (n + 1) → N} {e : Fin (n + 1)} (h : ∀ u ≠ e, b u < b (u + 1)) :
    Function.Injective b := by
  have mono : StrictMono fun k => b (k + (e + 1)) := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    rw [← Fin.coeSucc_eq_succ, add_right_comm]
    refine h _ fun he => i.succ_ne_zero ?_
    rwa [add_comm e, ← add_assoc, Fin.coeSucc_eq_succ, add_eq_right] at he
  exact mono.injective.of_comp_right (Equiv.addRight (e + 1)).surjective

/-- Removing two edges not in `E` splits the cycle into two arcs with no edge of `E` between them. -/
private theorem exists_arc {E : Finset (Fin (n + 1))} (hE : #E + 2 ≤ n + 1) :
    ∃ S : Finset (Fin (n + 1)), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ x ∈ E, x ∈ S ↔ x + 1 ∈ S := by
  obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ Eᶜ, ∃ v ∈ Eᶜ, u < v := by
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < #Eᶜ by rw [card_compl, Fintype.card_fin]; omega)
    exact huv.lt_or_gt.elim (fun h => ⟨u, hu, v, hv, h⟩) fun h => ⟨v, hv, u, hu, h⟩
  refine ⟨Ioc u v, nonempty_Ioc.2 huv, ⟨0, by simp⟩, fun x hx => ?_⟩
  have hxu : x.val ≠ u := fun e => mem_compl.1 hu (Fin.ext e ▸ hx)
  have hxv : x.val ≠ v := fun e => mem_compl.1 hv (Fin.ext e ▸ hx)
  simp only [mem_Ioc, Fin.lt_def, Fin.le_def, Fin.val_add_one, Fin.ext_iff, Fin.val_last]
  split_ifs <;> omega

/-- Equal to 1 if the values strictly increase along each edge of `E`, and to 0 otherwise. -/
private def rise (E : Finset (Fin (n + 1))) (b : Fin (n + 1) → N) : F2 := ∏ u ∈ E, if b u < b (u + 1) then 1 else 0

/-- Inclusion and exclusion for the event that no edge is a rise. -/
private theorem ite_eq_sum_rise (b : Fin (n + 1) → N) [Decidable (∀ u v, b u = b v)] :
    (if ∀ u v, b u = b v then 1 else 0) = ∑ E, rise E b := by
  rw [← powerset_univ]
  refine (F2.prod_eq_ite _ _ ?_).trans (prod_add_one _)
  simp only [F2.add_one_eq_one_iff, mem_univ, forall_const, ite_eq_left_iff, zero_ne_one, imp_false, not_lt, not_le]
  exact ⟨fun h u => (h _ _).le, eq_of_forall_le⟩

/-- The terms that omit at most one edge are supported on tuples of distinct values. -/
private theorem injective_of_rise_ne_zero {E : Finset (Fin (n + 1))} (hE : n ≤ #E) {b : Fin (n + 1) → N}
    (hb : rise E b ≠ 0) : Function.Injective b := by
  obtain ⟨e, he⟩ := card_le_one_iff_subset_singleton.1 (show #Eᶜ ≤ 1 by rw [card_compl, Fintype.card_fin]; omega)
  refine injective_of_forall_lt (e := e) fun u hu => ?_
  have hu : u ∈ E := by_contra fun h => hu (mem_singleton.1 (he (mem_compl.2 h)))
  exact by_contra fun h => hb (prod_eq_zero hu (ite_eq_right h))

/-- A term reads only the ends of its edges. -/
private theorem dependsOn_rise {E S : Finset (Fin (n + 1))} (h : ∀ x ∈ E, x ∈ S ∧ x + 1 ∈ S) :
    DependsOn (rise (N := N) E) S := fun _ _ hb =>
  prod_congr rfl fun x hx => by rw [hb _ (h x hx).1, hb _ (h x hx).2]

end Cycle

/-- Lemma 18.18. Expand the indicator over the sets of rising edges. The sets that omit at most one edge make up `δ`.
Any other set falls into two arcs, and its term factors accordingly. -/
theorem nonempty_eqSplit (g : ℕ) [NeZero g] (N : Type) [Finite N] [DecidableEq N] : Nonempty (EqSplit g N) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne g)
  -- Order the values in any way.
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin N
  let : LinearOrder N := .lift' e e.injective
  -- A set of edges that omits two falls into an arc S and its complement.
  choose S hS hS' hE using fun E : Split (n + 1) => exists_arc E.2
  refine ⟨{
    δ := fun b => ∑ E with ¬#E + 2 ≤ n + 1, rise E b
    S := S
    α := fun E => rise {x ∈ E.1 | x ∈ S E}
    β := fun E => rise {x ∈ E.1 | x ∉ S E}
    injective := fun b hb => ?_
    nonempty := hS
    compl_nonempty := hS'
    α_dep := fun E => dependsOn_rise fun x hx => ?_
    β_dep := fun E => dependsOn_rise fun x hx => ?_
    eq := fun b => ?_ }⟩
  · obtain ⟨E, hE, hb⟩ := exists_ne_zero_of_sum_ne_zero hb
    exact injective_of_rise_ne_zero (by have := (mem_filter.1 hE).2; omega) hb
  · simpa [← hE _ x (mem_filter.1 hx).1] using (mem_filter.1 hx).2
  · simpa [← hE _ x (mem_filter.1 hx).1] using (mem_filter.1 hx).2
  · rw [ite_eq_sum_rise, ← sum_filter_add_sum_filter_not _ fun E => #E + 2 ≤ n + 1, add_comm]
    refine congrArg _ ((sum_subtype _ (by simp) _).trans (sum_congr rfl fun E _ => ?_))
    exact (prod_filter_mul_prod_filter_not _ _ _).symm

end Pke.Keys.Node
