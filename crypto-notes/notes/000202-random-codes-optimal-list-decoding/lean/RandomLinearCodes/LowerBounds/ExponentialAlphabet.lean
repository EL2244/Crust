import RandomLinearCodes.Statements
import RandomLinearCodes.LowerBounds.Isolation
import Shared.LinearAlgebra.Binomial

/-!
# Near the generalized Singleton bound, the alphabet is exponential

The paper quotes this theorem from Alrabiah, Guruswami and Li. The proof here is self-contained.

Let `r` be the radius. By `Isolation`, a codeword has a bounded number of neighbors even within distance `r + a`, where `a` is a
fraction of `n` that does not depend on `ε`. Set aside `r` positions `J`, and let `S` range over the sets of `t` other positions,
where `t` is a little less than `R n`. A *partner* of a codeword on `S` is another codeword that is equal to it on `S`, and it is
*far* if their distance is more than `r + a`. We count in two ways.

* On each `S`, at least half of the codewords have a far partner, by the pigeonhole principle and because neighbors are few.
* A codeword has fewer than `L qᵈ` partners in all, where `d = O(ε n)`, and a far one serves only an exponentially small fraction
  of the sets `S`.

So `qᵈ` is exponential in `n`, and `log q = Ω(1/ε)`.
-/

open Finset Filter Real

namespace RandomLinearCodes

section Counting

variable {A : Type} [Fintype A] [DecidableEq A] {n r s L B a b d t : ℕ} {C : Finset (Fin n → A)}

/-- Some codeword at distance more than `s` from `c₀` is equal to it on `S`. -/
abbrev HasFarPartner (C : Finset (Fin n → A)) (s : ℕ) (S : Finset (Fin n)) (c₀ : Fin n → A) : Prop :=
  ∃ c ∈ C, s < hammingDist c₀ c ∧ ∀ i ∈ S, c₀ i = c i

/-- Codewords that are equal on `S` and have no far partner are neighbors, so there are few of them. -/
theorem Isolated.most_have_far_partner (isolated : Isolated C s B) (S : Finset (Fin n)) :
    #{c₀ ∈ C | ¬HasFarPartner C s S c₀} ≤ B * Fintype.card A ^ #S := by
  refine (card_le_mul_card_image (f := S.restrict) _ B fun u hu => ?_).trans (Nat.mul_le_mul_left B ((card_le_univ _).trans (by simp)))
  obtain ⟨c₀, h₀, rfl⟩ := mem_image.1 hu
  obtain ⟨h₀, alone⟩ := mem_filter.1 h₀
  refine le_trans (card_le_card fun c hc => ?_) (isolated c₀ h₀)
  simp only [mem_filter] at hc ⊢
  exact ⟨hc.1.1, not_lt.1 fun far => alone ⟨c, hc.1.1, far, fun i hi => congrFun hc.2.symm ⟨i, hi⟩⟩⟩

/-- A codeword has few partners, and each far one is equal to it on few sets. -/
theorem ShortLists.few_sets_have_far_partner (short : ShortLists C r L) {J : Finset (Fin n)} (hJ : #J = r)
    (room : d + L * b ≤ r) (close : n ≤ d + b + t + r) {c₀ : Fin n → A} (h₀ : c₀ ∈ C) :
    #{S ∈ Jᶜ.powersetCard t | HasFarPartner C s S c₀} ≤ L * Fintype.card A ^ d * (n - s).choose t := by
  let partners := {c ∈ C.erase c₀ | t ≤ agreement Jᶜ c₀ c}
  calc _ ≤ #({c ∈ partners | s < hammingDist c₀ c}.biUnion fun c => {i ∈ Jᶜ | c₀ i = c i}.powersetCard t) := by
        refine card_le_card fun S hS => ?_
        obtain ⟨hS, c, codeword, far, equal⟩ := mem_filter.1 hS
        obtain ⟨outside, size⟩ := mem_powersetCard.1 hS
        have subset : S ⊆ {i ∈ Jᶜ | c₀ i = c i} := fun i hi => mem_filter.2 ⟨outside hi, equal i hi⟩
        have partner : c ∈ partners :=
          mem_filter.2 ⟨mem_erase.2 ⟨(hammingDist_pos.1 (by omega)).symm, codeword⟩, size ▸ card_le_card subset⟩
        exact mem_biUnion.2 ⟨c, mem_filter.2 ⟨partner, far⟩, mem_powersetCard.2 ⟨subset, size⟩⟩
    _ ≤ #{c ∈ partners | s < hammingDist c₀ c} * (n - s).choose t := by
        refine card_biUnion_le_card_mul _ _ _ fun c hc => ?_
        have far := (mem_filter.1 hc).2
        have total := agreement_add_hammingDist J c₀ c
        rw [card_powersetCard, ← agreement]
        exact Nat.choose_le_choose t (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (short.few_partners h₀ hJ.le (hJ ▸ room) close).le)

/-- The two counts compared. -/
theorem ShortLists.choose_le (short : ShortLists C r L) (isolated : Isolated C s B) (large : 2 * B * Fintype.card A ^ t < #C)
    (hr : r ≤ n) (room : d + L * b ≤ r) (close : n ≤ d + b + t + r) :
    (n - r).choose t ≤ 2 * L * Fintype.card A ^ d * (n - s).choose t := by
  obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (hr.trans (card_fin n).ge)
  have half (S) (hS : S ∈ Jᶜ.powersetCard t) : (#C + 1) / 2 ≤ #{c₀ ∈ C | HasFarPartner C s S c₀} := by
    have few := isolated.most_have_far_partner S
    have total := C.card_filter_add_card_filter_not (HasFarPartner C s S ·)
    rw [mul_assoc, ← (mem_powersetCard.1 hS).2] at large
    omega
  have count := card_mul_le_card_mul (HasFarPartner C s) half fun _ => short.few_sets_have_far_partner hJ room close
  rw [card_powersetCard, card_compl, Fintype.card_fin, hJ] at count
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.zero_lt_of_lt large)
  linarith [Nat.mul_le_mul_left ((n - r).choose t) (show #C ≤ 2 * ((#C + 1) / 2) by omega)]

/-- A random set of `t` among `m ≤ n` positions avoids `a` given ones with probability at most `exp (-t a / n)`. -/
theorem choose_sub_div_choose_le_exp {m : ℕ} (hm : m ≤ n) (a t : ℕ) :
    ((m - a).choose t / m.choose t : ℝ) ≤ exp (-(t * (a / n))) := by
  rw [← mul_neg, exp_nat_mul]
  refine (Nat.choose_div_choose_le_pow (m.sub_le a) t).trans (pow_le_pow_left₀ (by positivity) ?_ t)
  obtain le | lt := le_or_gt m a
  · simp [le, exp_nonneg]
  have pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  calc ((m - a : ℕ) / m : ℝ) = 1 - a / m := by rw [Nat.cast_sub lt.le, sub_div, div_self pos.ne']
    _ ≤ 1 - a / n := by gcongr
    _ ≤ _ := one_sub_le_exp_neg _

/-- The lower bound on the alphabet, at one length. -/
theorem ShortLists.le_log_card (short : ShortLists C r L) (isolated : Isolated C (r + a) B)
    (large : 2 * B * Fintype.card A ^ t < #C) (fits : t + r ≤ n) (room : d + L * b ≤ r) (close : n ≤ d + b + t + r) :
    t * (a / n : ℝ) ≤ log (2 * L * Fintype.card A ^ d) := by
  have count : ((n - r).choose t : ℝ) ≤ 2 * L * Fintype.card A ^ d * (n - r - a).choose t := by
    rw [Nat.sub_sub]
    exact_mod_cast short.choose_le isolated large (by omega) room close
  rw [← one_le_div (Nat.cast_pos.2 (Nat.choose_pos (by omega))), mul_div_assoc] at count
  grw [choose_sub_div_choose_le_exp (n.sub_le r)] at count
  rw [exp_neg, le_mul_inv_iff₀ (exp_pos _), one_mul] at count
  exact (le_log_iff_exp_le ((exp_pos _).trans_le count)).2 count

end Counting

/-- The same for long codes, with `r`, `t`, `d` and `b` the fractions `δ`, `τ`, `κ` and `σ` of the length. The constant `α`
depends only on the list size and on a lower bound `p` for the radius. -/
theorem eventually_le_mul_logb {L : ℕ} (hL : 0 < L) {p : ℝ} (hp : 0 < p) : ∃ α > (0 : ℝ), ∀ R δ τ κ σ : ℝ,
    p < δ → 0 < τ → 0 < κ → 0 ≤ σ → τ < R → τ + δ ≤ 1 → κ + L * σ ≤ δ → 1 < κ + σ + τ + δ →
    ∀ᶠ n : ℕ in atTop, ∀ q, CodeExists n q R δ L → α * τ ≤ κ * logb 2 q := by
  obtain ⟨α, hα, B, isolated⟩ := exists_isolated L hp
  refine ⟨α / 8, by positivity, fun R δ τ κ σ hδ hτ hκ hσ rate fits room close => ?_⟩
  have long (x : ℝ) {y : ℝ} (hy : 0 < y) : ∀ᶠ n : ℕ in atTop, x ≤ y * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hy).eventually_ge_atTop x
  filter_upwards [long 1 (sub_pos.2 hδ), long (2 * B) (sub_pos.2 rate), long 4 (sub_pos.2 close), long 2 hτ, long 2 hα,
    long (log (2 * L)) hκ] with n _ _ _ _ _ _ q code
  obtain ⟨hn, two⟩ := code.nontrivial (hτ.trans rate)
  obtain ⟨A, _, _, C, rfl, size, short⟩ := code.exists_finset (hτ.trans rate)
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have round {x : ℝ} (hx : 0 ≤ x) : ∃ m : ℕ, m ≤ x * n ∧ x * n < m + 1 :=
    ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  obtain ⟨r, hr, _⟩ := round (hp.trans hδ).le
  obtain ⟨a, ha, _⟩ := round hα.le
  obtain ⟨t, _, _⟩ := round hτ.le
  obtain ⟨d, hd, _⟩ := round hκ.le
  obtain ⟨b, hb, _⟩ := round hσ
  have large : 2 * B * Fintype.card A ^ t < #C :=
    calc _ < Fintype.card A ^ (2 * B) * Fintype.card A ^ t := by gcongr ?_ * _; exact Nat.lt_pow_self two
      _ ≤ #C := by rw [← pow_add]; exact pow_le_of_rpow_le two size (by push_cast; linarith)
  have fits : t + r ≤ n := by rify; linarith [mul_le_mul_of_nonneg_right fits n_pos.le]
  have room : d + L * b < r + 1 := by
    rify
    linarith [mul_le_mul_of_nonneg_right room n_pos.le, mul_le_mul_of_nonneg_left hb L.cast_nonneg]
  have close : n ≤ d + b + t + r := by rify; linarith
  have bound := (short r hr).le_log_card (isolated hn (by linarith) ha (short r hr)) large fits (Nat.le_of_lt_succ room) close
  have q_ge : (2 : ℝ) ≤ Fintype.card A := mod_cast two
  generalize (Fintype.card A : ℝ) = q at q_ge bound ⊢
  have bits : 1 ≤ logb 2 q := (le_logb_iff_rpow_le one_lt_two (by positivity)).2 (by simpa)
  refine le_of_mul_le_mul_left ?_ (mul_pos two_pos n_pos)
  calc _ = τ * n / 2 * (α / 2) := by ring
    _ ≤ t * (a / n : ℝ) := mul_le_mul (by linarith) ((le_div_iff₀ n_pos).2 (by linarith)) (by positivity) t.cast_nonneg
    _ ≤ log (2 * L) + d * log q := by rwa [log_mul (by positivity) (by positivity), log_pow] at bound
    _ ≤ κ * n + κ * n * logb 2 q := by grw [log_le_logb_two (one_le_two.trans q_ge)]; gcongr
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left bits (mul_pos hκ n_pos).le]

theorem alphabet_must_be_exponential : AlphabetMustBeExponential := by
  intro L R hL h0 h1
  have two : (2 : ℝ) ≤ L := mod_cast hL
  obtain ⟨p, p_pos, hp⟩ : ∃ p > 0, 2 * (L + 1) * p = 1 - R :=
    ⟨(1 - R) / (2 * (L + 1)), div_pos (sub_pos.2 h1) (by positivity), by field_simp⟩
  obtain ⟨α, hα, bound⟩ := eventually_le_mul_logb (two_pos.trans_le hL) p_pos
  refine ⟨min (min (p / 3) (R / 2)) (α * R / 12), by positivity, fun ε hε => ?_⟩
  obtain large | small := le_total (min (p / 3) (R / 2)) ε
  · -- One bit is all that is claimed.
    refine .of_forall fun n q code => ((div_le_one hε).2 (min_le_of_left_le large)).trans ?_
    have q_ge : (2 : ℝ) ≤ q := mod_cast (code.nontrivial h0).2
    exact (le_logb_iff_rpow_le one_lt_two (by positivity)).2 (by simpa using q_ge)
  -- The radius consists of `L` shares of size `u`. Taking `3 ε` from each frees at least `6 ε` for common positions, as `L ≥ 2`.
  obtain ⟨_, half⟩ := le_min_iff.1 small
  obtain ⟨u, hu⟩ : ∃ u, 1 - R - ε = (L + 1) * u := ⟨(1 - R - ε) / (L + 1), by field_simp⟩
  have p_le : p ≤ u := by nlinarith
  rw [show L / (L + 1) * (1 - R - ε) = L * u by rw [hu]; field_simp]
  filter_upwards [bound R (L * u) (R - ε) (6 * ε) (u - 3 * ε) (by nlinarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by nlinarith) (by linarith)] with n bound q code
  rw [div_le_iff₀ hε]
  exact min_le_of_right_le (by linarith [bound q code, mul_le_mul_of_nonneg_left half hα.le])

end RandomLinearCodes
