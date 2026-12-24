import BlockCiphers.Standard.Translation.Encryption
import Mod2Mod3.Hints.Basic
import ThreeXors.GeneralTheorem.ExplicitTree.PadsGivePublicKeys

/-! # The general construction

The scheme of Three XORs works with tables of 2^N bits in time 2^O(N). It is secure under three hypotheses: (Pads),
(Shallow) and (Hint). If they hold against circuits of size 2^(N^γ), then the choice N ≈ log t gives a polynomial-time
scheme with security almost 2^((log t)^γ).

The project for Three XORs proves this with fractions as exponents, for settings that grow with N. That theorem makes the
choices of the paper's Lemma 11.6, and this file restates it with real exponents.

"Level L" means size 2^L and advantage `lv L` = 2^-L, and `UpExp f α` says that f(N) ≤ N^(α + o(1)). -/

namespace Mod2Mod3
open Pke Filter Pke.GeneralProof Pke.WeakPrfs.Lin
open BlockCiphers.Standard (PKE pke_of_encryption)
open Pke.IndependentFactors (Sig.ka)

variable {α β γ : ℝ}

/-- (Pads) at the level N^γ. It is required for the settings with ω = 2^j at least a fixed power of N, and for the scales
z ≥ N^α with N = U z. `PadsI` is the definition of pads; like the paper, we never look inside it. -/
def PadsExist (γ : ℝ) : Prop :=
  ∃ α < (1 : ℝ), ∀ q : ℕ, ∀ᶠ N : ℕ in atTop, ∀ j z : ℕ, U j * z = N → N ≤ (2 ^ j) ^ q → ⌊(N : ℝ) ^ α⌋₊ ≤ z →
    PadsI Sig.ka (2 ^ j) z N (2 ^ ⌊(N : ℝ) ^ γ⌋₊) (lv ⌊(N : ℝ) ^ γ⌋₊)

/-- (Shallow) at the level N^γ: there are generalized weak pseudorandom functions (Definition 11.1) of multiplicative
depth N^o(1) and width 2^(N^α), for some α < 1. -/
def ShallowFunctionsExist (γ : ℝ) : Prop :=
  ∃ (w D : ℕ → ℕ) (α : ℝ), α < 1 ∧ UpExp w α ∧ UpExp D 0 ∧
    ∀ᶠ N : ℕ in atTop, HasWeakPrf N (w N) (D N) ⌊(N : ℝ) ^ γ⌋₊

/-- Fractions with α < a/d < 1 and β < b/d < (b + 1)/d < γ. -/
private theorem exists_fractions (α_lt : α < 1) (one_le : 1 ≤ β) (β_lt : β < γ) :
    ∃ a b d : ℕ, a < d ∧ d ≤ b ∧ α * d < a ∧ β * d < b ∧ ((b + 1 : ℕ) : ℝ) < γ * d := by
  obtain ⟨a, large⟩ := exists_nat_gt (max (1 / (1 - α)) (2 / (γ - β)))
  rw [max_lt_iff, div_lt_iff₀ (sub_pos.2 α_lt), div_lt_iff₀ (sub_pos.2 β_lt)] at large
  have a_nonneg : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have below := Nat.floor_le (a := β * (a + 1)) (by nlinarith)
  have above := Nat.lt_floor_add_one (β * (a + 1))
  refine ⟨a, ⌊β * (a + 1)⌋₊ + 1, a + 1, a.lt_succ_self, Nat.le_succ_of_le (Nat.le_floor ?_), ?_, ?_, ?_⟩ <;> push_cast
  · nlinarith
  · linarith [large.1]
  · exact above
  · linarith [large.2]

private theorem eventually_le_of_pow_le {g d : ℕ} (nonneg : 0 ≤ γ) (pos : 0 < d) (lt : (g : ℝ) < γ * d) :
    ∀ᶠ n : ℕ in atTop, ∀ L, L ^ d ≤ n ^ g → L ≤ ⌊(n : ℝ) ^ γ⌋₊ :=
  ((UpExp.id.pow g).eventually_le ((lowExp_floor_rpow nonneg).pow d) (by linarith)).mono
    fun _ le _ small => le_of_pow_le_pow_left₀ pos.ne' (Nat.zero_le _) (small.trans le)

/-- **The general construction** (Fact 11.4 and Lemma 11.6). -/
theorem general_construction (one_lt : 1 < γ) (β_lt : β < γ) (pads : PadsExist γ) (shallow : ShallowFunctionsExist γ)
    (hints : CircularSecurity γ) : PKE β := by
  replace hints := hints.hintHardAt
  obtain ⟨α₁, α₁_lt, pads⟩ := pads
  obtain ⟨w, D, α₂, α₂_lt, narrow, flat, shallow⟩ := shallow
  obtain ⟨α, α_gt, α_lt⟩ := exists_between (max_lt (max_lt α₁_lt α₂_lt) one_pos)
  simp only [max_lt_iff] at α_gt
  obtain ⟨a, b, d, a_lt, d_le, α_frac, β_frac, γ_frac⟩ := exists_fractions α_lt (le_max_right β 1) (max_lt β_lt one_lt)
  have d_pos : 0 < d := by omega
  have levels := eventually_le_of_pow_le (one_pos.trans one_lt).le d_pos γ_frac
  -- The scheme of Three XORs.
  obtain ⟨c₀, A, schemes⟩ := engSt (pairSt (scaleSt fitSt tabsSt gensSt lawsSt))
  obtain ⟨E, key, enc, dec, secure⟩ :=
    quasiI alongSt schemes a_lt (Nat.lt_succ_of_le d_le) (Nat.lt_succ_of_le d_le) b.lt_succ_self b.lt_succ_self
  suffices secure : ∃ N, ∀ t ≥ N, ∀ L, L ^ d ≤ t.log2 ^ b → (E t).CCA (2 ^ L) from
    (pke_of_encryption ⟨E, secure.imp fun _ h => ⟨key, enc, dec, h⟩⟩ (d_pos.trans_le d_le) d_pos).mono
      ((le_max_left β 1).trans ((le_div_iff₀ (Nat.cast_pos.2 d_pos)).2 β_frac.le))
  -- Its hypotheses follow from ours: first (Hint), and then (Pads) and (Shallow).
  refine secure (eventually_atTop.1 ?_) fun q _ => eventually_atTop.1 ?_
  · filter_upwards [hints, levels] with y hard level L small
    exact hard L ((Nat.cast_le.2 (level L small)).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg y) γ)))
  filter_upwards [pads q, shallow, levels, (upExp_floor_rpow α_gt.2.le).eventually_pow_le α_frac,
    (narrow.mono α_gt.1.2.le).eventually_pow_le α_frac, (flat.pow q).eventually_le LowExp.id (by simp),
    eventually_ge_atTop 1] with N pads shallow level scale narrow flat one L small
  replace level := level L small
  refine ⟨fun _ j z _ _ eq wide large => ?_, w N, D N, narrow, flat, shallow.mono level⟩
  have large : ⌊(N : ℝ) ^ α₁⌋₊ ≤ z :=
    (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one) α_gt.1.1.le)).trans
      (le_of_pow_le_pow_left₀ d_pos.ne' z.zero_le (scale.trans large))
  have lower : 2 ^ (L - N) ≤ 2 ^ ⌊(N : ℝ) ^ γ⌋₊ := Nat.pow_le_pow_right two_pos ((Nat.sub_le L N).trans level)
  rw [eq]
  exact (pads j z eq wide large).mono lower
    (one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.two_pow_pos _)) (Nat.cast_le.2 lower))

end Mod2Mod3
