import GoldreichFromLpn.Negligible.Collections
import GoldreichFromLpn.Negligible.Mask
import GoldreichFromLpn.Negligible.Masking
import GoldreichFromLpn.Pseudorandomness

/-!
# Negligible advantage and any polynomial stretch (Corollary 3.4(b))

The paper cites a theorem of Applebaum and Kachlon here. We prove the case that it needs, in three steps:

* `exists_mask`: a local mask of `n²` bits, from a seed of `O(n)` bits, of which any constant number are independent;
* `masked_pseudorandom`: many copies of a weak generator, with masks added, leave only a negligible advantage;
* `Stretches.any_stretch`: composition gives any polynomial stretch.

Applebaum and Kachlon draw their expander at random and test it. Here the mask needs only a slowly growing independence,
and it comes from an explicit hypergraph.
-/

namespace GoldreichFromLpn
open Complexity Cryptography Filter Real Shared

variable {K : ℕ} {P : Str K → F2}

/-- The masked table is the output of a local generator. An entry reads `K` bits of the key of its row and a few bits of
the seed of its column's mask. -/
theorem view_masked {ι D V : Type} [Fintype ι] [Fintype D] [Finite V] {N m : ℕ} (graph : Law (Tuples N m K))
    (M : ι → D → V) :
    view (fun z => (P fun j => z (.inl j)) + ∑ j, z (.inr j)) (graph.iid ι)
      (fun G (o : Fin m × ι) => Sum.elim (fun j => .inl (o.2, G o.2 o.1 j)) fun j => Sum.inr (o.1, j, M o.2 j)) =
    (masked (view P graph fun G => G) (law (mask M))).map fun v => (v.1, fun o => v.2 o.1 o.2) := by
  simp only [masked, view, Law.iid, Law.pi_bind, ← law_pi_eq_pi, Law.prod, Law.bind_bind, Law.bind_map]
  refine Law.bind_congr _ fun G => ?_
  let split : (ι × Fin N ⊕ Fin m × D × V → F2) ≃ (ι → Str N) × (Fin m → D × V → F2) :=
    (Equiv.sumArrowEquivProdArrow ..).trans ((Equiv.curry ..).prodCongr (Equiv.curry ..))
  rw [← law_equiv split.symm, law_prod]
  rfl

/-- With `n⁴` copies and the advantage `n⁻⁶`, every column that is not uniform has to be unlucky `t + 1` times. -/
theorem columnError_le {n t : ℕ} (hn : 3 ≤ n) (ht : 6 ≤ t) :
    columnError (n ^ 4) t (1 / n ^ 6) (1 / n ^ t) ≤ n ^ 5 / n ^ t := by
  have three : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have one : (1 : ℝ) ≤ n := by linarith
  have unlucky : (n ^ 4 * (2 * (1 / n ^ 6) + 1 / n ^ t) : ℝ) ≤ 1 / n :=
    calc _ ≤ (n ^ 4 * (2 * (1 / n ^ 6) + 1 / n ^ 6) : ℝ) := by gcongr
      _ = 3 / n ^ 2 := by field_simp; ring
      _ ≤ n / n ^ 2 := by gcongr
      _ = 1 / n := by field_simp
  rw [columnError, Nat.cast_pow]
  calc _ ≤ (n ^ 4 * (1 / n ^ t) + (1 / n) ^ (t + 1) : ℝ) := by gcongr
    _ ≤ n ^ 4 * (1 / n ^ t) + n ^ 4 / n ^ t := by rw [one_div_pow]; gcongr; exacts [one_le_pow₀ one, t.le_succ]
    _ = n ^ 4 * 2 / n ^ t := by ring
    _ ≤ n ^ 4 * n / n ^ t := by gcongr; linarith

/-- **A weak generator gives a strong one with a smaller stretch.** Take `n⁴` copies, and mask each column with `O(n²)`
seed bits. -/
theorem stretches_of_weak {a : ℕ} {N : ℕ → ℕ} {graph : ∀ n, Law (Tuples (N n) (n ^ (a + 2)) K)} (hN : PTime enc N)
    (short : ∀ᶠ n in atTop, N n ≤ 2 * n ^ a) (samplable : PApprox enc graph)
    (weak : ∀ s, PolyBounded s → ∀ᶠ n in atTop,
      view P (graph n) (fun G => G) ≈[s n, 1 / n ^ 6] (graph n).prod (unif _)) :
    Stretches (a + 5) (a + 6) := by
  obtain ⟨M, hM, independent⟩ := exists_mask
  have secure : Polynomially fun n =>
      PseudorandomGiven (masked (view P (graph n) fun G => G) (law (mask (M (n ^ 2))))) := fun c => by
    obtain ⟨t, ht⟩ : ∃ t, t = c + a + 8 := ⟨_, rfl⟩
    have rounds : PolyBounded fun n => 2 * (n ^ t) ^ 2 := (PolyBounded.const 2).mul ((PolyBounded.id.pow t).pow 2)
    filter_upwards [weak _ ((rounds.mul (PolyBounded.id.pow c).succ).add (rounds.succ.succ.pow 3)).succ,
      (tendsto_pow_atTop two_ne_zero).eventually (independent t), eventually_ge_atTop 3] with n weak independent hn
    have three : (3 : ℝ) ≤ n := by exact_mod_cast hn
    refine (masked_pseudorandom (γ := 1 / n ^ t) weak (by positivity)
      (by push_cast; field_simp; norm_num) independent).mono le_rfl ?_
    rw [Fintype.card_prod, Fintype.card_fin, ← pow_add, Nat.cast_pow, Nat.cast_pow]
    calc _ ≤ (n ^ (a + 2) * (2 * (n ^ 5 / n ^ t)) : ℝ) := by gcongr; exact columnError_le hn (by omega)
      _ ≤ n ^ (a + 2) * (n * (n ^ 5 / n ^ t)) := by gcongr; linarith
      _ = _ := by rw [ht]; field_simp; ring
  have masks : PTime enc fun n => M (n ^ 2) := hM.pull (· ^ 2) (show PTime enc (· ^ 2 : ℕ → ℕ) by polytime)
  refine .of_wiring
    (.trans (.of_eq fun n => view_masked (P := P) (graph n) (M (n ^ 2))) (Polynomially.imp secure (.of_forall ?_)))
    (by polytime) (by omega) ?_
  · intro n S ε h
    convert Indist.map_proj h (f := fun v => (v.1, fun o : _ × _ => v.2 o.1 o.2)) (by fun_prop) using 1
    have parameters :
        (masked (view P (graph n) fun G => G) (law (mask (M (n ^ 2))))).map Prod.fst = (graph n).iid _ := by
      simp [masked, view, Law.prod, Law.iid, Law.pi_bind, ← law_pi_eq_pi]
      rfl
    rw [parameters]
    exact Law.bind_congr _ fun G => (law_equiv (Equiv.curry ..).symm (Prod.mk G)).symm
  · filter_upwards [short, eventually_ge_atTop 42] with n short large
    have one : 1 ≤ n ^ 2 := Nat.pow_pos (by omega)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    refine ⟨?_, le_of_eq (by ring)⟩
    calc _ ≤ n ^ 2 * n ^ 2 * (2 * n ^ a) + n ^ (a + 2) * (10 * (2 * (n ^ 2 + n ^ 2))) := by gcongr
      _ = n ^ (a + 4) * 42 := by ring
      _ ≤ n ^ (a + 4) * n := by gcongr

/-- **The theorem of Applebaum and Kachlon,** for Goldreich's generator. Polynomial stretch with an inverse-polynomial
advantage gives any polynomial stretch with a negligible advantage. -/
theorem GoldreichPseudorandom.localGeneratorExists {σ γ : ℝ} (hσ : 1 < σ) (hγ : 0 < γ)
    (weak : GoldreichPseudorandom P (fun n => ⌈(n : ℝ) ^ σ⌉₊) fun n => (n : ℝ) ^ (-γ)) {s : ℕ} (hs : s ≠ 0) :
    LocalGeneratorExists (· ^ s) := by
  -- With keys of a little more than `n ^ a` bits, there are `n ^ (a + 2)` outputs and the advantage is `n⁻⁶`.
  obtain ⟨a, stretch, advantage, pos⟩ : ∃ a : ℕ, a + 2 ≤ a * σ ∧ 6 ≤ a * γ ∧ 0 < a :=
    Eventually.exists (f := atTop) (by growth)
  let N (n : ℕ) := n ^ a + 2 * K ^ 2 + 1
  have above (n : ℕ) : n ^ a ≤ N n := Nat.le_succ_of_le (Nat.le_add_right ..)
  have long (n : ℕ) : n ≤ N n := (Nat.le_self_pow pos.ne' n).trans (above n)
  refine ((stretches_of_weak (P := P) (a := a) (graph := fun n => distinctTuples (N n) _ K) (by polytime) ?_
    ((papprox_distinct (by polytime) fun n => by omega).iid (by polytime)) fun size polynomial => ?_).any_stretch
    (Nat.succ_pos _) hs).localGeneratorExists
  · exact (eventually_gt_atTop (2 * K ^ 2)).mono fun n large => by
      have := Nat.le_self_pow pos.ne' n
      simp only [N]
      omega
  obtain ⟨c, small⟩ := polyBounded_iff_eventually.1 polynomial
  filter_upwards [(tendsto_atTop_mono long tendsto_id).eventually (weak c), small, eventually_gt_atTop 0]
    with n weak small pos
  have one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 pos
  have power {b : ℕ} {x : ℝ} (nonneg : 0 ≤ x) (le : b ≤ a * x) : (n : ℝ) ^ b ≤ (N n : ℝ) ^ x :=
    calc (n : ℝ) ^ b ≤ (n : ℝ) ^ (a * x) := rpow_natCast .. ▸ rpow_le_rpow_of_exponent_le one le
      _ = ((n ^ a : ℕ) : ℝ) ^ x := by rw [rpow_mul n.cast_nonneg, rpow_natCast, Nat.cast_pow]
      _ ≤ _ := rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 (above n)) nonneg
  have outputs : n ^ (a + 2) ≤ ⌈(N n : ℝ) ^ σ⌉₊ := by
    exact_mod_cast (power (b := a + 2) (by linarith) (by exact_mod_cast stretch)).trans (Nat.le_ceil _)
  have fewer := (fewer_outputs outputs weak).mono (small.trans (Nat.pow_le_pow_left (long n) c))
    (show (N n : ℝ) ^ (-γ) ≤ 1 / n ^ 6 by
      rw [rpow_neg (Nat.cast_nonneg _), ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (power hγ.le (by exact_mod_cast advantage)))
  convert fewer using 1
  exacts [Law.bind_comm (distinctTuples (N n) _ K) (unif (Str (N n))) _, rfl]

/-- **Corollary 3.4(b).** -/
theorem local_generators_from_sparse_lpn : LocalGeneratorsFromSparseLpn := fun σ hσ assumption σ'' hσ'' => by
  obtain ⟨σ', stretch, fewer⟩ := exists_between hσ
  obtain ⟨γ, hγ, small⟩ := exists_between (half_pos (sub_pos.2 fewer))
  obtain ⟨k, -, r, -, weak⟩ := goldreich_from_weak_hardness σ hσ assumption σ' ⟨stretch, fewer⟩ γ ⟨hγ, small⟩
  have pos : 0 < σ'' := by linarith
  refine ⟨(· ^ ⌈σ''⌉₊), fun n => ?_, weak.localGeneratorExists stretch hγ (Nat.ceil_pos.2 pos).ne'⟩
  rcases n.eq_zero_or_pos with rfl | one
  · rw [Nat.cast_zero, zero_rpow pos.ne']
    exact Nat.cast_nonneg _
  · rw [Nat.cast_pow, ← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 one) (Nat.le_ceil _)

end GoldreichFromLpn
