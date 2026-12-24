import AESIndependence.Theorems.Setting
import OptimalRounds.General.LowerBounds

/-!
# What cannot be improved

The lower bounds on the number of rounds are also stated in the paper `t-wise-independence-linear-rounds`, and their proofs are taken from
there. The limit on `t` comes from the sign: if all keys give permutations of one sign, then the last two outputs are
determined by the others.
-/

namespace AESIndependence
open Equiv Function

theorem two_rpow_neg_lt_one {s : ℝ} (hs : 0 < s) : (2 : ℝ) ^ (-s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hs)

open OptimalRounds in
theorem lower_bounds : AESIndependence.LowerBounds := fun V _ _ n t r s π card two_le ht hs close => by
  have occurs := separation_of_pointwise close
  have small := two_rpow_neg_lt_one hs
  exact ⟨by simpa [card] using descFactorial_le_keys (by omega) small occurs,
    rounds_ge_inputs card two_le (by omega) small occurs, rounds_ge_precision card two_le (by omega) close⟩

section Sign

variable {V : Type} [Fintype V] [DecidableEq V] {t r : ℕ} {ε : ℝ}

omit [Fintype V] [DecidableEq V] in
/-- A permutation is determined by its values on all points but one. -/
theorem perm_eq_of_all_but_one (e : Fin (t + 1) ≃ V) {g h : Perm V}
    (agree : ∀ i : Fin t, g (e i.castSucc) = h (e i.castSucc)) : g = h := by
  refine Equiv.ext (e.surjective.forall.2 (Fin.lastCases ?_ agree))
  obtain ⟨i, hi⟩ := (e.trans h).surjective (g (e (.last t)))
  induction i using Fin.lastCases with
  | last => exact hi.symm
  | cast i => exact absurd (e.injective (g.injective ((agree i).trans hi))) (Fin.castSucc_lt_last i).ne

/-- Half of all permutations have a given sign. -/
theorem pr_sign [Nontrivial V] (c : ℤˣ) : ((unif (Perm V)).pr fun g => Perm.sign g = c) = 1 / 2 := by
  obtain ⟨u, v, differ⟩ := exists_pair_ne V
  have swapped := pr_unif_comp (law_mul_left (Equiv.swap u v)) fun g => Perm.sign g = c
  have other (g : Perm V) : Perm.sign (Equiv.swap u v * g) = c ↔ ¬Perm.sign g = c := by
    rw [map_mul, Perm.sign_swap differ]
    obtain h | h := Int.units_eq_one_or (Perm.sign g) <;> obtain rfl | rfl := Int.units_eq_one_or c <;>
      rw [h] <;> decide
  simp only [other, Law.pr_not] at swapped
  linarith

variable [AddCommGroup V] (even : translations V ≤ alternatingGroup V)
include even

theorem sign_keyAlternating (π : ℕ → Perm V) (r : ℕ) (keys) :
    Perm.sign (keyAlternating π r keys) = ∏ j ∈ .range r, Perm.sign (π j) := by
  have key (u : V) := Perm.mem_alternatingGroup.1 (even (addKey_mem u))
  induction r with
  | zero => exact key _
  | succ r ih => rw [keyAlternating, map_mul, map_mul, key, ih, Finset.prod_range_succ, one_mul, mul_comm]

variable [Nontrivial V] (card : Fintype.card V = t + 1) (π : ℕ → Perm V)
include card

theorem not_close_on_all_but_one (r : ℕ) (hε : ε < 1) : ¬PointwiseClose (withRandomKeys π r) t ε := fun close => by
  have occurs (g : Perm V) : ∃ keys, keyAlternating π r keys = g := by
    let e := (Fintype.equivFinOfCardEq card).symm
    have hx : Injective (e ∘ Fin.castSucc) := e.injective.comp (Fin.castSucc_injective t)
    have ideal : 0 < sends (uniformPermutation V) (e ∘ Fin.castSucc) (g ∘ e ∘ Fin.castSucc) :=
      pr_unif_pos (Ω := Perm V) ⟨g, fun _ => rfl⟩
    obtain ⟨keys, agree⟩ := (unif _).exists_of_pr_pos
      (E := fun keys => ∀ i : Fin t, keyAlternating π r keys (e i.castSucc) = g (e i.castSucc))
      (show 0 < sends (withRandomKeys π r) (e ∘ Fin.castSucc) (g ∘ e ∘ Fin.castSucc) by
        linarith [(abs_le.1 (close _ _ hx (g.injective.comp hx))).1, mul_lt_mul_of_pos_right hε ideal])
    exact ⟨keys, perm_eq_of_all_but_one e agree⟩
  obtain ⟨u, v, differ⟩ := exists_pair_ne V
  obtain ⟨keys, identity⟩ := occurs 1
  obtain ⟨keys', swapped⟩ := occurs (Equiv.swap u v)
  have := (sign_keyAlternating even π r keys).trans (sign_keyAlternating even π r keys').symm
  rw [identity, swapped, map_one, Perm.sign_swap differ] at this
  exact absurd this (by decide)

/-- The test for the sign always accepts the cipher, and accepts a uniform permutation half of the time. -/
theorem half_le_of_statisticallyClose (close : OptimalRounds.StatisticallyClose (withRandomKeys π r) t ε) :
    1 / 2 ≤ ε := by
  let e := (Fintype.equivFinOfCardEq card).symm
  let c := ∏ j ∈ .range r, Perm.sign (π j)
  have test := (abs_le.1 (close (e ∘ Fin.castSucc) (e.injective.comp (Fin.castSucc_injective t))
    fun y => ∃ g : Perm V, Perm.sign g = c ∧ g ∘ e ∘ Fin.castSucc = y)).2
  rw [Law.pr_map, Law.pr_map, withRandomKeys, uniformPermutation, pr_law, pr_law,
    Law.pr_eq_one _ fun keys => ⟨_, sign_keyAlternating even π r keys, rfl⟩,
    Law.pr_congr _ (F := fun g : Perm V => Perm.sign g = c) fun g =>
      ⟨fun ⟨h, hh, agree⟩ => perm_eq_of_all_but_one e (congrFun agree) ▸ hh, fun hg => ⟨g, hg, rfl⟩⟩, pr_sign] at test
  linarith

end Sign

theorem range_is_largest : RangeIsLargest := fun σ r => by
  let _ := ZMod.algebra σ.F 2
  have four : 4 ≤ 2 ^ σ.n := by linarith [σ.t_add_two_le, σ.two_le_t]
  have card := σ.card_state
  have : Nontrivial (Fin σ.m → Fin σ.a → σ.F) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  exact not_close_on_all_but_one (translations_le_alternatingGroup (by omega)) (by omega) _ r
    (two_rpow_neg_lt_one σ.s_pos)

end AESIndependence
