import LpnToLwe.Definitions
import LpnToLwe.SubsetSum.Lists
import Shared.Cryptography.Noise.LPN
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Concentration.Binomial

/-!
# Sparse subset sum modulo 2

In its syndrome form, LPN is a system without errors whose secret is the noise. If there is very little noise, its ones
fall into different lists. This takes the place of Lemma 18.1 and Proposition 18.2 (a), which pass through decoding.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Filter Finset Matrix

/-- Sort `N` positions into lists by their remainder modulo `w`. At most `N² / w` pairs share a list. -/
theorem pr_same_list {N w : ℕ} [NeZero w] {η : ℝ} (η0 : 0 ≤ η) (η1 : η ≤ 1) :
    ((bernoulliBits (Fin N) η).pr fun e =>
      ¬Set.InjOn (fun c : Fin N => Fin.ofNat w c) (ones e)) ≤ N * (N / w) * η ^ 2 := by
  let meet (p : Fin N × Fin (N / w)) (e : Str N) := ∃ b : Fin N, b.val = p.1 + w * (p.2 + 1) ∧ e p.1 ≠ 0 ∧ e b ≠ 0
  have pair (p) : (bernoulliBits (Fin N) η).pr (meet p) ≤ η ^ 2 := by
    by_cases inside : p.1 + w * (p.2 + 1) < N
    · have ne : p.1 ≠ ⟨_, inside⟩ := Fin.ne_of_val_ne (by simp [NeZero.ne w])
      refine le_of_le_of_eq (Law.pr_mono _ (E' := fun e : Str N => ∀ c ∈ ({p.1, ⟨_, inside⟩} : Finset _), e c ≠ 0)
        fun e ⟨b, hb, ones⟩ => by simpa [← hb] using ones) ?_
      rw [bernoulliBits, Law.pr_pi_forall_mem _ _ fun _ (x : F2) => x ≠ 0, prod_const, card_pair ne,
        pr_bernoulliBit_ne_zero η0 η1]
    · exact (Law.pr_eq_zero _ fun e ⟨b, hb, _⟩ => inside (hb ▸ b.2)).trans_le (sq_nonneg η)
  refine le_trans (Law.pr_mono _ fun e => not_imp_comm.1 fun none => ?_)
    ((Law.pr_exists_le_card_mul_const _ pair).trans ?_)
  · have ordered (a b : Fin N) (ha : e a ≠ 0) (hb : e b ≠ 0) (same : a.val % w = b.val % w) : b ≤ a := by
      obtain ⟨_ | t, ht⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq same.symm)
      · exact Nat.le_of_sub_eq_zero ht
      have short : t < N / w := (Nat.le_div_iff_mul_le (NeZero.pos w)).2 (by rw [mul_comm, ← ht]; omega)
      by_contra
      exact none ⟨(a, ⟨t, short⟩), b, by simp only [← ht]; omega, ha, hb⟩
    intro a ha b hb same
    have ha := (mem_filter.1 (mem_coe.1 ha)).2
    have hb := (mem_filter.1 (mem_coe.1 hb)).2
    exact le_antisymm (ordered b a hb ha (congrArg Fin.val same.symm)) (ordered a b ha hb (congrArg Fin.val same))
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    gcongr
    exact Nat.cast_div_le

/-- The library's syndrome form is a system in our sense. -/
theorem system_of_syndrome {N r S T : ℕ} {ε : ℝ} {χ : Law (Str N)}
    (h : Pseudorandom ((syndromeDecoding r χ).map Prod.fst) T ε) (hT : S + (r * N + r) * (S + 4) ≤ T) :
    system (χ.map (·, (0 : Str r))) ≋[S, ε] unif _ := by
  have entry (i : Idx (Matrix (Fin r) (Fin N) F2 × Str r)) := affineIn.of_bit (Set.mem_range_self (f := bit) i) id
  have affine : (fun p => (p.1, p.2)) ∈ affineIn (Set.range (bit (α := Matrix (Fin r) (Fin N) F2 × Str r)))
      (Matrix (Fin r) (Fin N) F2 × Str r) := affineIn.prodMk
    (affineIn.pi (A := fun _ : Fin r => Str N) fun i => affineIn.pi fun c => entry (.inl ⟨i, c, ()⟩))
    (affineIn.pi fun i => entry (.inr ⟨i, ()⟩))
  refine (BitsLookUniform.of_indist h (by simpa using hT) _ _ affine).congr ?_ rfl
  ext φ
  simp only [syndromeDecoding, system, Law.ex_map, Law.ex_bind, ex_law, add_zero]
  exact Law.ex_comm _ _ _

/-- The first hypothesis of Theorem 1.3. -/
abbrev LPNHardAtEveryRate : Prop := ∀ φ : ℝ, 0 < φ → φ < 1 → LPNHard φ

/-- **LPN at every rate makes subset sum modulo 2 hard**, with `D` rows and `D ^ δ` lists of length `D`. -/
theorem binary_subsetSum_hard (hard : LPNHardAtEveryRate) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ < 1) (c : ℕ) :
    ∀ᶠ D : ℕ in atTop, ∀ w : ℕ, (D : ℝ) ^ δ ≤ w → ∀ (V : Type) [AddCommGroup V] [Fintype V], D ≤ Fintype.card V →
      ∀ r ≤ D, subsetSum (Str r) (Fin w) V ≋[D ^ c, 1 / (D : ℝ) ^ c] unif _ := by
  classical
  have sizes : ∀ᶠ D : ℕ in atTop, 5 * D ≤ D ^ (2 * c + 6) ∧ D ^ (c + 5) + 4 * (5 * D) ^ 3 + 32 * (5 * D) ^ 5 ≤
    D ^ (2 * c + 6) ∧ 2 * D ^ c + 1 + (2 * D * (5 * D) + 2 * D) * (2 * D ^ c + 1 + 4) ≤ D ^ (c + 5) := by growth
  have small : ∀ᶠ D : ℕ in atTop, 6 * (1 / (D ^ (2 * c + 6) : ℕ) + 3 / 2 ^ D : ℝ) ≤ (1 / (D : ℝ) ^ c) ^ 2 := by growth
  have rate : ∀ᶠ D : ℕ in atTop, 10 ≤ (D : ℝ) ^ δ ∧ (D : ℝ) ^ (-(1 - δ / 4)) ≤ 1 ∧
    5 * D * (5 * D / (D : ℝ) ^ δ) * ((D : ℝ) ^ (-(1 - δ / 4))) ^ 2 ≤ 1 / 2 := by growth
  filter_upwards [hard (1 - δ / 4) (by linarith) (by linarith) (2 * c + 6), sizes, small, rate, eventually_ge_atTop 4]
    with D lpn sizes small rate hD w hw V _ _ long r hr
  have ten : 10 ≤ w := by exact_mod_cast rate.1.trans hw
  have : NeZero w := ⟨by omega⟩
  have syndrome := system_of_syndrome
    (syndrome_pseudorandom (r := 2 * D) (g := D) (lpn (5 * D) sizes.1) (by omega) sizes.2.1) sizes.2.2
  obtain ⟨position⟩ : Nonempty (Fin (5 * D / w + 1) ↪ {v : V // ¬v = 0}) := Function.Embedding.nonempty_of_card_le (by
    have := Nat.div_le_div_left (a := 5 * D) ten (by omega)
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]; omega)
  refine subsetSum_of_system syndrome (by simpa using hr)
    (place := fun j => (Fin.ofNat w j, (position ⟨j / w, Nat.lt_succ_of_le (Nat.div_le_div_right j.2.le)⟩).1))
    (fun a b e => Fin.ext ?_) (fun _ => (position _).2) (fun p hp => ?_) ?_ (by positivity) small
  · have list : a.val % w = b.val % w := congrArg (·.1.val) e
    have entry : a.val / w = b.val / w := congrArg Fin.val (position.injective (Subtype.ext (congrArg Prod.snd e)))
    exact Nat.ext_div_mod entry list
  · obtain ⟨e, -, rfl⟩ := Law.mem_support_map.1 hp
    exact ⟨rfl, fun _ => F2.eq_one_of_ne_zero⟩
  · have := (pr_same_list (N := 5 * D) (w := w) (by positivity) rate.2.1).trans
      (le_trans (by push_cast; gcongr) rate.2.2)
    rw [Law.pr_not] at this
    rw [Law.pr_map]
    linarith

end LpnToLwe
