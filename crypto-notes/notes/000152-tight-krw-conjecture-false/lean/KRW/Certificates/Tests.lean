import KRW.Certificates.Fitting
import KRW.Certificates.Circuits
import KRW.Certificates.RandomizedMaps

/-!
# A cheap formula that passes random tests is a certificate (Section 12.3)

A test is a bit `b` and an example for it, made from the instance by a shallow map. Polynomially many fixed tests expose every
cheap formula on every bad instance, by Adleman's union bound. They are the advice, and the verifier guesses the formula.
-/

noncomputable section

namespace KRW

open Complexity Finset

/-- If each of `2ⁿ` candidates fails a random test with probability `1/8`, then `8n` fixed tests expose them all. -/
theorem exists_tests {Test γ : Type} (T : Law Test) (bad : Finset γ) (passes : γ → Test → Prop) {n : ℕ} (hn : n ≠ 0)
    (few : #bad ≤ 2 ^ n) (h : ∀ g ∈ bad, T.pr (passes g) ≤ 7 / 8) :
    ∃ t : Fin (8 * n) → Test, (∀ i, t i ∈ T.support) ∧ ¬ ∃ g ∈ bad, ∀ i, passes g (t i) := by
  refine Exists.imp (fun _ => And.imp_left Law.mem_support_pi.1) ((T.iid (Fin (8 * n))).exists_not_of_pr_lt_one ?_)
  have few : (#bad : ℝ) ≤ 2 ^ n := by exact_mod_cast few
  calc _ ≤ #bad * (7 / 8 : ℝ) ^ (8 * n) := Law.pr_exists_mem_le_card_mul _ bad fun g hg => by
          rw [Law.pr_iid_forall, Fintype.card_fin]
          exact pow_le_pow_left₀ (T.pr_nonneg _) (h g hg) _
    _ ≤ 2 ^ n * (7 / 8 : ℝ) ^ (8 * n) := by gcongr
    _ < 1 := by rw [pow_mul, ← mul_pow]; exact pow_lt_one₀ (by norm_num) (by norm_num) hn

/-- Suppose that on a good instance some formula of cost `d` always tells the examples `X true` from the examples `X false`,
and on any other instance no such formula has an advantage above `3/4`. Then being good is certifiable. -/
theorem certifiable_of_tests {β : Type} [Bits β] {M : Measure} {N k : ℕ} {c d : ℝ} {good : (Fin N → Bool) → Prop}
    (X : Bool → RandomizedMap c (Fin N → Bool) β) (d0 : 0 ≤ d) (hd : d ≤ k) (hN : N ≤ 2 ^ k) (hβ : len β ≤ 2 ^ k)
    (yes : ∀ a, good a → ∃ p, M.Decides d p ∧ ∀ b, ∀ x ∈ ((X b).on a).support, p x ↔ b = true)
    (no : ∀ a, ¬ good a → M.Indist d (3 / 4) ((X true).on a) ((X false).on a)) : Certifiable (8 * k + 51 + c) good := by
  classical
  have c0 : 0 ≤ c := (X true).nonempty.some.2.nonneg
  obtain ⟨G, few, all⟩ := exists_finset_decides M hβ
  let bad : Finset ((Fin N → Bool) × (β → Prop)) := {g ∈ univ ×ˢ G | ¬ good g.1 ∧ M.Decides d g.2}
  have count : #bad ≤ 2 ^ 2 ^ (2 * k + 7) := calc
    #bad ≤ 2 ^ N * #G := (card_filter_le _ _).trans (by simp)
    _ ≤ 2 ^ 2 ^ (2 * k + 6) * 2 ^ 2 ^ (2 * k + 6) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (hN.trans (Nat.pow_le_pow_right two_pos (by omega)))) few
    _ = _ := by rw [← pow_add, ← mul_two, ← pow_succ]
  obtain ⟨t, genuine, expose⟩ := exists_tests ((unif Bool).bind fun b => (X b).map (b, ·)) bad
    (fun g t => g.2 (t.2.1 g.1) ↔ t.1 = true) (Nat.two_pow_pos _).ne' count fun g hg => by
      have advantage := no g.1 (mem_filter.1 hg).2.1 g.2 (mem_filter.1 hg).2.2
      simp only [RandomizedMap.on, Law.pr_map] at advantage
      simp only [Law.pr_bind, Law.pr_map, ex_unif_bool, Bool.false_eq_true, iff_false, iff_true, Law.pr_not]
      linarith
  have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have guess := Fitting.certifiable (α := β) (b := (2 * k + 10 : ℕ)) M (fun i => (t i).1) d0 (by push_cast; linarith)
    (lg_le_natCast_iff.2 (by rw [Fintype.card_fin]; exact le_of_eq (by ring))) (by push_cast; linarith [lg_le_natCast_iff.2 hβ])
  refine ((guess.comp (φ := fun a i => (t i).2.1 a) (.pi c0 fun i => (t i).2.2)).mono (by push_cast; linarith)).congr
    fun a => ⟨fun ⟨p, cheap, passes⟩ => ?_, fun ha => (yes a ha).imp fun p hp => ⟨hp.1, fun i => hp.2 _ _ ?_⟩⟩
  · by_contra ha
    exact expose ⟨(a, p), mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, all p (cheap.mono hd)⟩, ha, cheap⟩, passes⟩
  · obtain ⟨b, -, mem⟩ := Law.mem_support_bind.1 (genuine i)
    obtain ⟨φ, mem, e⟩ := Law.mem_support_map.1 mem
    exact Law.mem_support_map.2 ⟨(t i).2, by rw [← e]; exact mem, rfl⟩

end KRW
