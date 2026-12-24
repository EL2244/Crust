import KeysThatCompose.Derivations.Sharing

/-!
# Sharing a bit in a scheme that is given by random generators

Alice's scheme is spanned by exponentially many profiles, so she cannot list them. But polynomially many random ones
span it too, almost surely. The reason is that each entry of a profile depends on few linear forms, and so has low
degree, and a polynomial of low degree that is not zero is often not zero.
-/

noncomputable section
namespace KeysThatCompose.Derivations
open Complexity Module Submodule

variable {Z V R E : Type} [AddCommGroup E] [Module F2 E]

/-- A random vector `Ψ z` that can leave a subspace does so with probability at least `p`. -/
def Spread (μ : Law Z) (Ψ : Z → E) (p : ℝ) : Prop :=
  ∀ U : Submodule F2 E, (∃ z ∈ μ.support, Ψ z ∉ U) → p ≤ μ.pr fun z => Ψ z ∉ U

/-! ## Maps of low degree are spread -/

/-- A function on a space with fewer than `2 ^ k` points adds up to zero over every cube of dimension `k`. -/
theorem sum_cube_eq_zero [Fintype E] {k : ℕ} (small : Fintype.card E < 2 ^ k) (g : E → F2) (base : E)
    (edge : Fin k → E) : ∑ ε : Fin k → F2, g (base + ∑ j, ε j • edge j) = 0 := by
  obtain ⟨δ, δ', ne, same⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun ε : Fin k → F2 => ∑ j, ε j • edge j) (by simpa using small)
  refine Finset.sum_ninvolution (· + (δ - δ')) (fun ε => ?_) (fun _ _ => by simpa [sub_eq_zero] using ne)
    (fun _ => Finset.mem_univ _) fun _ => add_add_cancel_right ..
  simp only [Pi.add_apply, Pi.sub_apply, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, same,
    sub_self, add_zero, F2.module_add_self]

/-- Each corner of a random cube of sharings of 0, other than its base, is uniform. -/
theorem corner_eq_share [Finite V] {A : Scheme V} {k : ℕ} {base : V → F2} (hbase : (0, base) ∈ A) {ε : Fin k → F2}
    (ne : ε ≠ 0) : (((share A 0).iid (Fin k)).map fun edge => base + ∑ j, ε j • edge j) = share A 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  rw [Law.iid, ← Law.pi_resample_one _ i, Law.bind_map]
  refine (Law.bind_congr_support _ fun edge hedge => ?_).trans (Law.bind_const ..)
  have rest : (0, base + ∑ j ∈ Finset.univ.erase i, ε j • edge j) ∈ A :=
    (A.comap (LinearMap.inr ..)).add_mem hbase
      (sum_mem fun j _ => smul_mem _ _ (mem_support_share_zero.1 (Law.mem_support_pi.1 hedge j)))
  refine ((share A 0).map_congr fun z => ?_).trans (share_eq_map rest).symm
  dsimp only
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self, F2.eq_one_of_ne_zero hi, one_smul,
    add_assoc, Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]

/-- If `Ψ` adds up to zero over cubes and leaves a subspace at the base of a cube, it does so at another corner. -/
theorem spread_of_sum_cube [Finite V] (A : Scheme V) {Ψ : (V → F2) → E} {k : ℕ}
    (cube : ∀ base (edge : Fin k → V → F2), ∑ ε : Fin k → F2, Ψ (base + ∑ j, ε j • edge j) = 0) :
    Spread (share A 0) Ψ (1 / 2 ^ k) := by
  rintro U ⟨base, hbase, outside⟩
  have another (edge : Fin k → V → F2) :
      ∃ ε ∈ Finset.univ.erase (0 : Fin k → F2), Ψ (base + ∑ j, ε j • edge j) ∉ U := by
    by_contra! inside
    have total := cube base edge ▸ U.zero_mem
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0), U.add_mem_iff_right (sum_mem inside)] at total
    exact outside (by simpa using total)
  have union := ((share A 0).iid (Fin k)).pr_exists_mem_le_card_mul (Finset.univ.erase (0 : Fin k → F2))
    (E := fun ε edge => Ψ (base + ∑ j, ε j • edge j) ∉ U) fun ε hε =>
      (congrArg (·.pr fun z => Ψ z ∉ U)
        (corner_eq_share (mem_support_share_zero.1 hbase) (Finset.ne_of_mem_erase hε))).le
  rw [Law.pr_eq_one _ another] at union
  rw [div_le_iff₀' (by positivity)]
  refine union.trans (mul_le_mul_of_nonneg_right ?_ (Law.pr_nonneg ..))
  exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp)

/-! ## Spread vectors soon span -/

/-- Each new vector doubles the span with probability `p`, until nothing is left outside it. -/
theorem Spread.pr_not_spanning [FiniteDimensional F2 E] {μ : Law Z} {Ψ : Z → E} {p : ℝ} (h : Spread μ Ψ p) (hp : p ≤ 1)
    (K : ℕ) (U : Submodule F2 E) :
    ((μ.iid (Fin K)).pr fun z => ∃ y ∈ μ.support, Ψ y ∉ U ⊔ span F2 (Set.range fun k => Ψ (z k))) ≤
      2 ^ finrank F2 E / 2 ^ finrank F2 U * (1 - p / 2) ^ K := by
  classical
  have rate : 0 ≤ 1 - p / 2 := by linarith
  induction K generalizing U with
  | zero =>
    refine (Law.pr_le_one ..).trans ?_
    rw [pow_zero, mul_one, one_le_div (by positivity)]
    exact pow_le_pow_right₀ one_le_two U.finrank_le
  | succ K ih =>
    by_cases! outside : ∀ y ∈ μ.support, Ψ y ∈ U
    · rw [Law.pr_eq_zero _ fun _ ⟨y, hy, ne⟩ => ne (mem_sup_left (outside y hy))]
      positivity
    set bound := 2 ^ finrank F2 E / 2 ^ finrank F2 U * (1 - p / 2) ^ K with hbound
    have step (y₀ : Z) : ((μ.iid (Fin K)).pr fun z => ∃ y ∈ μ.support,
        Ψ y ∉ U ⊔ span F2 (Set.range fun k => Ψ (Fin.cons (α := fun _ => Z) y₀ z k))) ≤
          if Ψ y₀ ∉ U then bound / 2 else bound := by
      refine ((Law.pr_mono _ fun z => Exists.imp fun y => And.imp_right (mt fun mem => ?_)).trans
        (ih (U ⊔ span F2 {Ψ y₀}))).trans ?_
      · rw [sup_assoc, ← span_union] at mem
        refine (sup_le_sup_left (span_mono ?_) U) mem
        rintro _ (rfl | ⟨k, rfl⟩)
        exacts [⟨0, rfl⟩, ⟨k.succ, rfl⟩]
      · split_ifs with inside
        · rw [sup_eq_left.2 (span_le.2 (Set.singleton_subset_iff.2 inside))]
        · have grows := finrank_lt_finrank_of_lt (s := U) (t := U ⊔ span F2 {Ψ y₀})
            (left_lt_sup.2 fun le => inside (le (subset_span rfl)))
          rw [hbound, mul_div_right_comm, div_div, ← pow_succ]
          gcongr
          exacts [one_le_two, grows]
    rw [Law.iid, Law.pi_finCons, Law.pr_bind]
    refine (μ.ex_mono step).trans ?_
    rw [pow_succ, ← mul_assoc, ← hbound, μ.ex_ite]
    have nonneg : 0 ≤ bound := by positivity
    linarith [mul_le_mul_of_nonneg_right (h U outside) nonneg]

/-! ## A random combination of random generators -/

variable [Fintype R]

/-- Combining generators by a uniform sharing of `s` gives a uniform sharing of `s` in the scheme that they span. -/
theorem combination_eq_share {K : ℕ} (v : Fin (K + 1) → R → F2) (s : F2) :
    ((share (anyOf .univ) s).map fun r => ∑ k, r k • v k) = share (span F2 (Set.range fun k => (1, v k))) s := by
  have mem {s : F2} {c : R → F2} : (s, c) ∈ span F2 (Set.range fun k => ((1 : F2), v k)) ↔
      ∃ r, (s, r) ∈ anyOf .univ ∧ ∑ k, r k • v k = c := by
    simp [mem_span_range_iff_exists_fun, mem_anyOf, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  have some := single_mem_anyOf (Finset.mem_univ (0 : Fin (K + 1))) s
  refine eq_share (fun c hc => ?_) fun z hz => ?_
  · obtain ⟨r, hr, rfl⟩ := Law.mem_support_map.1 hc
    exact mem.2 ⟨r, (mem_support_share ⟨_, some⟩).1 hr, rfl⟩
  · obtain ⟨r₀, hr₀, rfl⟩ := mem.1 hz
    have other := (anyOf _).add_mem some hr₀
    rw [Prod.mk_add_mk, add_zero] at other
    conv_lhs => rw [share_eq_map some]
    rw [share_eq_map other]
    exact (share _ 0).map_congr fun r => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_right_comm]

/-- Draw `K + 1` generators, and combine them by a uniform sharing of `s`. -/
def randomCombination (μ : Law Z) (Φ : Z → R → F2) (K : ℕ) (s : F2) : Law (R → F2) :=
  (μ.iid (Fin (K + 1))).bind fun z => (share (anyOf .univ) s).map fun r => ∑ k, r k • Φ (z k)

theorem close_randomCombination {μ : Law Z} {Φ : Z → R → F2} {q : ℕ} (pos : 0 < q)
    (h : Spread μ (fun z => ((1 : F2), Φ z)) (1 / q)) (precision : ℕ) (s : F2) :
    Close (1 / 2 ^ precision) (randomCombination μ Φ (2 * q * (1 + Fintype.card R + precision)) s)
      (share (span F2 ((fun z => (1, Φ z)) '' μ.support)) s) := by
  have one : (1 : ℝ) ≤ q := by exact_mod_cast pos
  have le_one : (1 / q : ℝ) ≤ 1 := (div_le_one (by positivity)).2 one
  have rate : (0 : ℝ) ≤ 1 - 1 / q / 2 := by linarith
  have half : (1 - 1 / q / 2 : ℝ) ^ (2 * q) ≤ 1 / 2 :=
    calc _ = (1 - 1 / (2 * q : ℕ) : ℝ) ^ (2 * q) := by rw [Nat.cast_mul, Nat.cast_ofNat, div_div, mul_comm (q : ℝ)]
      _ ≤ Real.exp (-1) := Real.one_sub_div_pow_le_exp_neg (Nat.one_le_cast.2 (by omega))
      _ ≤ 1 / 2 := Real.exp_neg_one_lt_half.le
  rw [← Law.bind_const (μ.iid (Fin (2 * q * (1 + Fintype.card R + precision) + 1))) (share _ s)]
  refine (Close.of_bad _ fun z same => (combination_eq_share _ s).trans (congrArg (share · s) (not_not.1 same))).mono <|
    (Law.pr_mono_support _ fun z hz ne => ?_).trans ((h.pr_not_spanning le_one _ ⊥).trans ?_)
  · by_contra! spanning
    refine ne (le_antisymm (span_mono ?_) (span_le.2 ?_))
    · rintro _ ⟨k, rfl⟩
      exact ⟨z k, Law.mem_support_pi.1 hz k, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      simpa using spanning y hy
  · calc _ = 2 ^ (1 + Fintype.card R) * (((1 - 1 / q / 2 : ℝ) ^ (2 * q)) ^ (1 + Fintype.card R + precision) *
            (1 - 1 / q / 2)) := by simp [pow_succ _ (_ * _), pow_mul]
      _ ≤ 2 ^ (1 + Fintype.card R) * ((1 / 2) ^ (1 + Fintype.card R + precision) * 1) := by
          gcongr
          linarith [show (0 : ℝ) ≤ 1 / q by positivity]
      _ = 1 / 2 ^ precision := by rw [one_div_pow, pow_add _ _ precision]; field_simp

end KeysThatCompose.Derivations
