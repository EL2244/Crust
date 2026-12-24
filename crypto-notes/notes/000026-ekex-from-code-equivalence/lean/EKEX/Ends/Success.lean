import EKEX.Ends.Solver

/-! # The solver succeeds more than half of the time

It can fail because the code has too many or too few eligible checks, because too many of them are faint, or because the searches
are unlucky. -/

noncomputable section
namespace EKEX.Ends
open Geometry Finset LinearCode Complexity
variable {p : ℕ} [Modulus p] {I J K U : Type} [Coordinates I] [Coordinates J] [Coordinates K] [Coordinates U] {G : GateSet}
  {b g h P L r s w high faint : ℕ} {T M ω m σ κ c : ℝ} {μ : Law (ZMod p)}

/-- What the solver needs of the code. -/
structure Fine (𝓔 : Finset (I → ZMod p)) (g s w r high : ℕ) (X : Code p I) : Prop where
  independent : Independent g X
  heavy : Heavy (2 * w) X
  rich : Rich s (2 * w) (checks 𝓔 X)
  many : 2 * s + 2 * r ≤ #(checks 𝓔 X) + 1
  few : #(checks 𝓔 X) ≤ high

theorem Family.pr_not_fine {𝓔 : Finset (I → ZMod p)} {gap : ℝ} (F : Family 𝓔 μ ω) (mean : #𝓔 / (p : ℝ) ^ h = m) (few : m ≤ 1000)
    (size : Fintype.card I ≤ 2 ^ 14) (large : 4 * g + 65 ≤ h) (long : 2 * h + 134 ≤ Fintype.card I)
    (light : 2 * w + h + Fintype.card I / 5 + 130 ≤ Fintype.card I)
    (related : ∑ j ∈ range s, (randomCode p I h).pr (Related 𝓔 j) ≤ 1 / 1000) (crowded : (randomCode p I h).pr (Crowded 𝓔 s w) ≤ 1 / 1000)
    (pos : 0 < gap) (below : 2 * s + 2 * r + gap ≤ m + 2) (above : m + gap ≤ high + 1) :
    ((randomCode p I h).pr fun X => ¬Fine 𝓔 g s w r high X) ≤ (2 * m + 1) / gap ^ 2 + 3 / 1000 := by
  have count := ((randomCode p I h).pr_ge_le (fun X => sq_nonneg ((#(checks 𝓔 X) : ℝ) - m)) (pow_pos pos 2)).trans
    (div_le_div_of_nonneg_right (F.ex_sub_sq_le long mean few) (sq_nonneg gap))
  have either {E E' : Code p I → Prop} {x y : ℝ} (a : (randomCode p I h).pr E ≤ x) (b : (randomCode p I h).pr E' ≤ y) :=
    (Law.pr_or_le _ E E').trans (add_le_add a b)
  refine ((Law.pr_mono _ fun X bad => ?_).trans (either count (either (pr_not_independent (w := g) (by omega) size large)
    (either (pr_not_heavy (by omega) light) (either ((Law.pr_exists_mem_le ..).trans related) crowded))))).trans (by linarith only [tiny_le])
  by_contra! ⟨near, ind, heavy, unrelated, roomy⟩
  have := abs_lt_of_sq_lt_sq' near pos.le
  exact bad ⟨ind, heavy, F.rich (fun j lt => unrelated j (mem_range.2 lt)) roomy,
    Nat.le_of_lt_succ ((Nat.cast_lt (α := ℝ)).1 (by push_cast; linarith only [this.1, below])),
    Nat.le_of_lt_succ ((Nat.cast_lt (α := ℝ)).1 (by push_cast; linarith only [this.2, above]))⟩

namespace Search
variable {S : Search p J K U} {𝓔 : Finset (J ⊕ (K ⊕ U) → ZMod p)} {ν : Law (K ⊕ U → ZMod p)}

/-- Markov's inequality for the number of faint checks. -/
theorem Finds.pr_many_faint {Λ : Commitment p (K ⊕ U) → Law (K ⊕ U → ZMod p)} {q u θ : ℝ} (F : S.Finds 𝓔 σ) (fits : S.Fits ν κ)
    (family : Family 𝓔 μ ω) (mean : #𝓔 / (p : ℝ) ^ h = m) (hears : Hears ν (b + S.t + 1) Λ q u) (size : h = b + S.d + Fintype.card J)
    (large : 65 ≤ b) (long : 2 * (h + S.t) + 140 ≤ Fintype.card (K ⊕ U)) (q0 : 1 / 2 ^ 100 ≤ q) (u0 : 0 < u) (θ1 : θ < 1) :
    ((randomCode p _ h).pr fun X => faint < #(S.faintChecks 𝓔 Λ (θ * (κ * (p - 1) * (luck p S.d S.t * u))) X)) ≤
      m * (1.001 * (1.002 * forgetting p 10 1 ^ (S.d + S.t) / q / (1 - θ) ^ 2) + 1 / 2 ^ 20) / (faint + 1) := by
  classical
  have p0 := p_pos (p := p)
  have total := Fintype.card_sum (α := J) (β := K ⊕ U)
  have each (z) (k : z ∈ 𝓔) := fits.pr_faint hears size large long q0 u0 θ1 z (F.pos.trans_eq (F.share z k).symm)
  have v0 : 0 ≤ 1.002 * forgetting p 10 1 ^ (S.d + S.t) / q / (1 - θ) ^ 2 := by
    have := forgetting_pos (p := p) 10 1; have : 0 < q := lt_of_lt_of_le (by positivity) q0; positivity
  generalize 1.002 * forgetting p 10 1 ^ (S.d + S.t) / q / (1 - θ) ^ 2 = v at *
  generalize θ * (κ * (p - 1) * (luck p S.d S.t * u)) = c at *
  refine ((Law.pr_mono _ fun X lt => by exact_mod_cast lt).trans (Law.pr_ge_le _ (c := faint + 1)
    (fun X => Nat.cast_nonneg #(S.faintChecks 𝓔 Λ c X)) (by positivity))).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  unfold faintChecks
  rw [Law.ex_card_filter _ 𝓔 fun z X => z ∈ dual X ∧ Independent (Fintype.card J + Fintype.card K) X ∧ S.chance Λ X z < c]
  refine (sum_le_sum (g := fun _ => 1.001 / p ^ h * v + 1 / 2 ^ 20 / p ^ h) fun z k => ?_).trans_eq (by rw [sum_const, nsmul_eq_mul, ← mean]; ring)
  refine (Law.pr_le_add _ fun X t => ?_).trans (add_le_add ((each z k).trans (mul_le_mul_of_nonneg_right
    ((pr_mem_dual (family.ne_zero k) (by omega)).2.trans (div_le_div_of_nonneg_right (by unfold negligible; norm_num) (by positivity))) v0))
    ((pr_mem_randomCode (by omega) (by omega) (family.ne_zero k)).trans ?_))
  · exact (em' _).imp_left fun n => ⟨⟨t.1, n, fun B le => t.2.1 B (by omega)⟩, t.2.2⟩
  · rw [le_div_iff₀ (by positivity), mul_assoc, div_mul_eq_mul_div, ← pow_add]
    exact (mul_le_mul_of_nonneg_left (p_pow_div_le (k := 5) (by omega)) (by norm_num)).trans (by norm_num)

/-- **The contradiction.** -/
theorem Finds.not_PCE {Λ : LongHash → Commitment p (K ⊕ U) → Law (K ⊕ U → ZMod p)} {f₁ f₂ : ℝ} (F : S.Finds 𝓔 σ) (fits : S.Fits ν κ)
    (family : Family 𝓔 μ ω) (closed : ∀ z ∈ 𝓔, ∀ π : Equiv.Perm _, z ∘ π ∈ 𝓔) (cost : Quantum G Λ T) (large : 2 ^ 135 ≤ T) (M1 : 2 ^ 30 ≤ M)
    (sizes : 2 ≤ Fintype.card J + Fintype.card K ∧ 1 ≤ L ∧ L ≤ 1000 ∧ 200 ≤ P ∧ P ≤ 889) (searching : L * (M * T) ≤ 0.49 * 2 ^ P)
    (matching : (L * (L * 2)).choose s * 2 ^ 122 ≤ 2 ^ P) (c0 : 0 ≤ c) (rare : high * σ ≤ 1 / 2 ^ 84)
    (enough : 2.58 ^ 2 ≤ M ^ 2 * ((r + 1 - faint) * (σ * c)))
    (fine : ((randomCode p _ h).pr fun X => ¬Fine 𝓔 (Fintype.card J + Fintype.card K) s w r high X) ≤ f₁)
    (loud : Mostly fun H => ((randomCode p _ h).pr fun X => faint < #(S.faintChecks 𝓔 (Λ H) c X)) ≤ f₂)
    (total : f₁ + 2 * f₂ + 2 * (0.287 ^ L * 2 ^ high / 2 ^ (r + 1)) ≤ 0.4999) : ¬PCE G p (Fintype.card (J ⊕ (K ⊕ U))) h P := by
  classical
  obtain ⟨two, L0, L1, P0, P1⟩ := sizes
  have size := F.size
  have budget : (2 : ℝ) ^ 200 ≤ 2 ^ P := pow_le_pow_right₀ one_le_two P0
  have one : M * T ≤ 2 ^ P := (le_mul_of_one_le_left (mul_nonneg (by linarith only [M1]) cost.nonneg) (Nat.one_le_cast.2 L0)).trans
    (by linarith only [searching, budget])
  obtain ⟨A, lists, misses⟩ := exists_lister size (checks 𝓔) _
    (fun X z k => ⟨mem_checks.2 ((mem_checks.1 k).imp (family.neg_mem z) neg_mem), fun e => family.ne_zero (mem_checks.1 k).1
      ((smul_eq_zero_iff_right (two_ne_zero (α := ZMod p))).1 (by rw [two_smul]; exact neg_eq_iff_add_eq_zero.1 e))⟩)
    (fun k => F.exists_search fits cost large M1 (one.trans (pow_le_pow_right₀ one_le_two P1)) c0 rare enough) L1
  refine not_PCE_of_lists (lists.mono ?_) size P0 (by omega) L1 matching (loud.mono fun H loud => ?_)
  · have : (L : ℝ) ≤ 1000 := by exact_mod_cast L1
    linarith only [this, searching, budget]
  have miss0 : (0 : ℝ) ≤ 0.287 ^ L * 2 ^ high / 2 ^ (r + 1) := by positivity
  replace misses (X good) := (misses H X good).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two good.2.1) (by positivity)) (by positivity))
  generalize (0.287 : ℝ) ^ L * 2 ^ high / 2 ^ (r + 1) = miss at *
  refine le_trans ?_ (Law.ex_mono _ fun X => Law.ex_mono _ (φ := fun π : Equiv.Perm (J ⊕ (K ⊕ U)) =>
    1 - 2 * miss - (if ¬Fine 𝓔 (Fintype.card J + Fintype.card K) s w r high X then 1 else 0) -
      (if faint < #(S.faintChecks 𝓔 (Λ H) c X) then 1 else 0) - if faint < #(S.faintChecks 𝓔 (Λ H) c (X.restrict π)) then 1 else 0) fun π => ?_)
  · rw [Law.ex_comm]; refine Law.const_le_ex _ fun π => ?_
    have again := loud
    rw [← randomCode_restrict π, Law.pr_map] at again
    simp only [Law.ex_sub, Law.ex_const, ← Law.pr_eq]; linarith only [total, fine, loud, again]
  by_cases good : Fine 𝓔 (Fintype.card J + Fintype.card K) s w r high X ∧ ¬faint < #(S.faintChecks 𝓔 (Λ H) c X) ∧
    ¬faint < #(S.faintChecks 𝓔 (Λ H) c (X.restrict π))
  case neg => exact le_trans (by split_ifs <;> first | linarith only [miss0] | exact (good ⟨‹_›, ‹_›, ‹_›⟩).elim) (Law.pr_nonneg ..)
  obtain ⟨fine, a, b⟩ := good
  rw [ite_eq_right (not_not.2 fine), ite_eq_right a, ite_eq_right b]
  replace a := misses X ⟨fine.independent, fine.few, not_lt.1 a⟩
  replace b := misses (X.restrict π) ⟨fine.independent.restrict π, le_trans (card_le_card_of_injOn (· ∘ π.symm)
    (fun z k => mem_checks.2 ⟨closed z (mem_checks.1 k).1 _, (comp_mem_dual π).1 (by
      simpa only [Function.comp_def, Equiv.symm_apply_apply] using (mem_checks.1 k).2)⟩)
    π.symm.surjective.injective_comp_right.injOn) fine.few, not_lt.1 b⟩
  have both := ((A H X).prod (A H (X.restrict π))).le_pr_and (fun x => ¬r < #(missing (checks 𝓔 X) x.1))
    fun x => ¬r < #(missing (checks 𝓔 (X.restrict π)) x.2)
  replace both := both.trans (Law.pr_mono _ fun x k => solves_matched fine.heavy (fun B le => fine.independent B (le.trans two)) fine.rich
    (fun z l => mem_checks.2 ((mem_checks.1 l).imp (closed z · π) (comp_mem_dual π).2)) fine.many (not_lt.1 k.1) (not_lt.1 k.2))
  refine le_trans ?_ both
  rw [← Law.prod_map_fst (A H X) (A H (X.restrict π)), Law.pr_map] at a
  rw [← Law.prod_map_snd (A H X) (A H (X.restrict π)), Law.pr_map] at b
  rw [Law.pr_not, Law.pr_not]; linarith only [a, b]

end Search

end EKEX.Ends
