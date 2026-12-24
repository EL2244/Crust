import ThreeXors.AnyPredicate.ToParities.BalancedSetsOfPositions
import ThreeXors.Background.Arithmetic.SixthPowerBelowExponential
import ThreeXors.Background.Probability.UniformPairsAndRestrictions

/-! # The key from a list decoder

A list decoder for noisy parities gives key recovery for a randomized predicate that projects to them
(`list_decoder_gives_key`). Most keys are balanced on some set in a small family of sets of positions, so a list is
computed for each set. The lists are joined (`unionSt`), and the key is selected from the result.

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical
open AnyPredicate (Hyperedge)

/-- The decoders run side by side, on the same samples. -/
theorem unionSt : ListsCanBeJoined := fun u k M s T L J _ _ _ _ P Good δ h => by
  choose C f n F hF ok using h
  haveI := f
  haveI := n
  refine ⟨∀ i, C i, inferInstance, inferInstance, fun c w l => F l.1 (c l.1) w l.2, fun c => ?_, fun x ⟨i, g⟩ => ?_⟩
  · have a := HasCirc.pi_const (δ := fun _ : J => L → Key u) (f := fun w i => F i (c i) w) fun i => hF i (c i)
    have p : IsProj fun (y : J → L → Key u) (l : J × L) => y l.1 l.2 := by fun_prop
    exact p.comp_circ a
  · have w := ok i x g
    rw [← SampleTests.so_pair (law_apply (K := C) i) (law_id (Ω := Fin M → Hyperedge u k × T)), pr_law] at w
    exact w.trans (Law.pr_mono _ fun ω ⟨l, e⟩ => ⟨(i, l), e⟩)

/-- A list decoder for M' noisy parities with error 2^-(2^v + 3) gives a circuit that finds the key of a predicate that
projects to them, with error below 2^(-2^v). It turns M₁ samples into the parities, and selects the key with n further
samples. -/
def ListDecoderGivesKey : Prop :=
  ∃ c, ∀ (u k r v M M₁ M' n s : ℕ) (T T' N L : Type)
    [Finite T] [Nonempty T] [Finite T'] [Nonempty T'] [Finite N] [Nonempty N] [Fintype L]
    (P : V k → T → F2) (e : Fin (r + 1) ↪ Fin k) (g : F2 → T' → F2) (ν : N → F2),
    Reads P → Proj P e g ν → v + 3 ≤ u → k ≤ u → M ≤ 2 ^ (2 * u) → Fintype.card L ≤ 2 ^ (22 * u) →
    M' * (2 ^ ((v + 3) * k) * (2 * u + (2 ^ v + 3))) ≤ M₁ → M₁ + n ≤ M →
    16 * Nat.card T ^ 4 * 2 ^ (u + (v + 3 + 1 + 1) * k) * (26 * u + (2 ^ v + 3)) ≤ n →
    Lists (par (r + 1) ν) u M' L (2 ^ s) (fun _ => True) (1 / 2 ^ (2 ^ v + 3)) →
    ¬KeyHardToFind P u M (2 ^ (s + c * u)) (1 - 1 / 2 ^ 2 ^ v)

/-- A key that is balanced on a set of density 2^-j takes each bit value on a fraction at least 2^-(j + 1) of all
positions. -/
theorem fi_dens {u j : ℕ} {H : V u → Prop} {x : Key u} (h : 1 / 2 ^ j ≤ (unif (V u)).pr H) (b : BalancedOn H x)
    (c : F2) : 1 / 2 ^ (j + 1) ≤ (unif (V u)).pr fun v => x v = c := by
  have o := Law.pr_or_le (unif (V u)) (fun v => H v ∧ x v = 0) fun v => H v ∧ x v = 1
  have m := Law.pr_mono (unif (V u)) (E := H) (E' := fun v => (H v ∧ x v = 0) ∨ (H v ∧ x v = 1)) fun v g =>
    (F2.eq_zero_or_one (x v)).imp (fun e => ⟨g, e⟩) fun e => ⟨g, e⟩
  have l := Law.pr_mono (unif (V u)) (E := fun v => H v ∧ x v = c) (E' := fun v => x v = c) fun v g => g.2
  have e : (1 : ℝ) / 2 ^ (j + 1) = 1 / 2 ^ j / 2 := by rw [pow_succ, div_div]
  unfold BalancedOn at b
  rw [e]
  rcases F2.eq_zero_or_one c with rfl | rfl <;> linarith

/-- Run the list decoder once for each of the sets of `balSt`, and select the key from all the candidates. Four things
can go wrong, each with probability at most 2^-(2^v + 3): the balance, the rejection sampling, the list decoder and the
selection. -/
theorem list_decoder_gives_key (hp : ListsTransferToPredicate) (hk : KeyIsSelectedFromList) : ListDecoderGivesKey := by
  obtain ⟨c, hp⟩ := hp
  obtain ⟨c', hk⟩ := hk
  refine ⟨27 * c + 27 * c' + 4,
    fun u k r v M M₁ M' n s T T' N L _ _ _ _ _ _ _ P e g ν rd pj vu ku hM hL h1 h2 h3 ls fd => ?_⟩
  -- Each of the sets gives a list decoder for the keys that are balanced on it. Join these lists.
  obtain ⟨J, _, H, cJ, dn, bad⟩ := balSt u (v + 3) vu
  have m1 : M₁ ≤ 2 ^ (2 * u) := by omega
  have B0 : 0 < 2 * u + (2 ^ v + 3) := Nat.succ_pos _
  have m' : M' ≤ 2 ^ (2 * u) := le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) B0)) (h1.trans m1)
  have un := unionSt u k M₁ _ T L J P (fun i => BalancedOn (H i)) _ fun i =>
    hp u k r (v + 3) _ M₁ M' _ (26 * u) T T' N L P e g ν (H i) _ pj (dn i) (by omega) (by omega)
      (raise_exponent _ m1) h1 B0 ls
  -- The decoders and the selection together have polynomial size.
  have sz : Fintype.card J * (2 ^ s + 2 ^ (c * (26 * u) + c)) + 2 ^ (c' * (26 * u) + c') ≤
      2 ^ (s + (27 * c + 27 * c' + 4) * u) := by
    have b1 : c ≤ c * u := Nat.le_mul_of_pos_right _ (by omega)
    have b2 : c' ≤ c' * u := Nat.le_mul_of_pos_right _ (by omega)
    have e1 : (27 * c + 27 * c' + 4) * u = 27 * (c * u) + 27 * (c' * u) + 4 * u := by ring
    have e2 : c * (26 * u) = 26 * (c * u) := by ring
    have e3 : c' * (26 * u) = 26 * (c' * u) := by ring
    rw [e1, e2, e3]
    generalize c * u = p at b1
    generalize c' * u = q at b2
    have a0 : 2 ^ s + 2 ^ (26 * p + c) ≤ 2 ^ (s + 27 * p + 1) :=
      (Nat.add_le_add (Nat.pow_le_pow_right two_pos (show s ≤ s + 27 * p by omega))
        (Nat.pow_le_pow_right two_pos (show 26 * p + c ≤ s + 27 * p by omega))).trans (le_of_eq (by ring))
    have a1 := raise_exponent (s + 27 * p + 27 * q + 3 * u + 2) (mul_le_two_pow_add cJ a0)
    have a2 : 2 ^ (26 * q + c') ≤ 2 ^ (s + 27 * p + 27 * q + 3 * u + 2) := Nat.pow_le_pow_right two_pos (by omega)
    exact (Nat.add_le_add a1 a2).trans (le_trans (le_of_eq (by ring))
      (Nat.pow_le_pow_right two_pos (show s + 27 * p + 27 * q + 3 * u + 3 ≤ _ by omega)))
  -- Select the key from the joined list.
  have fin := hk u k (v + 3 + 1) _ n M M₁ _ (26 * u) T (J × L) P _ _ _ _ rd (fun x ⟨i, b⟩ => fi_dens (dn i) b) bad
    (by positivity) (by omega) (by omega) (raise_exponent _ hM)
    (by rw [Fintype.card_prod]; exact raise_exponent _ (mul_le_two_pow_add cJ hL)) h2 h3 un
    fun A hA => fd A (hA.mono sz)
  -- The four errors add up to at most half of 2^(-2^v), so the key is found too often.
  have Z0 : (0 : ℝ) < 2 ^ 2 ^ v := by positivity
  have t1 : (M' : ℝ) / 2 ^ (2 * u + (2 ^ v + 3)) ≤ 1 / 2 ^ (2 ^ v + 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add _ (2 * u)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast m') (by positivity)
  have t2 : (2 : ℝ) ^ (26 * u) / 2 ^ (26 * u + (2 ^ v + 3)) ≤ 1 / 2 ^ (2 ^ v + 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add _ (26 * u)]
  have t3 : (2 : ℝ) / 2 ^ 2 ^ (v + 3) ≤ 1 / 2 ^ (2 ^ v + 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm, ← pow_succ]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have := Nat.two_pow_pos v
    rw [pow_add]; omega
  have t4 : (1 : ℝ) / 2 ^ (2 ^ v + 3) = 1 / 2 ^ 2 ^ v / 8 := by rw [pow_add, div_div]; norm_num
  have t5 := one_div_pos.2 Z0
  linarith

/-- Bounds the number of samples of the predicate that are turned into parities for the list decoder. Here U is the
length of the key, and X is a small power of it. -/
theorem list_decoder_samples_le {U X La m c ρ2 t z Jk b K : ℕ} (X1 : 1 ≤ X) (U1 : 1 ≤ U) (hLa : La ≤ X ^ 3)
    (hm : m ≤ U * X ^ 5 * 16) (hc : 16 * c ≤ X) (hρ : c * ρ2 ≤ La) (ht : 2 ^ 23 * t ≤ X) (hz : z * Jk ≤ K * X)
    (hb : b ≤ 5 * X) (hK : 2 ^ 14 * 15 * K ≤ X) :
    2 ^ 14 * La * z * (m * c + c * ρ2 + 2 ^ 23 * U * t * La ^ 4) * (Jk * b) ≤ U * X ^ 19 := by
  have t1 : m * c ≤ U * X ^ 13 :=
    calc m * c ≤ U * X ^ 5 * 16 * c := Nat.mul_le_mul_right _ hm
      _ = U * X ^ 5 * (16 * c) := by ring
      _ ≤ U * X ^ 5 * X := Nat.mul_le_mul_left _ hc
      _ = U * X ^ 6 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right X1 (by decide))
  have t2 : c * ρ2 ≤ U * X ^ 13 :=
    (hρ.trans hLa).trans ((Nat.pow_le_pow_right X1 (by decide)).trans (Nat.le_mul_of_pos_left _ U1))
  have t3 : 2 ^ 23 * U * t * La ^ 4 ≤ U * X ^ 13 :=
    calc _ = U * (2 ^ 23 * t * La ^ 4) := by ring
      _ ≤ U * (X * (X ^ 3) ^ 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ht (Nat.pow_le_pow_left hLa 4))
      _ = _ := by ring
  have t4 : m * c + c * ρ2 + 2 ^ 23 * U * t * La ^ 4 ≤ 3 * (U * X ^ 13) :=
    le_trans (Nat.add_le_add (Nat.add_le_add t1 t2) t3) (le_of_eq (by ring))
  generalize m * c + c * ρ2 + 2 ^ 23 * U * t * La ^ 4 = G at t4
  calc _ = 2 ^ 14 * (La * G * (z * Jk) * b) := by ring
    _ ≤ 2 ^ 14 * (X ^ 3 * (3 * (U * X ^ 13)) * (K * X) * (5 * X)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hLa t4) hz) hb)
    _ = 2 ^ 14 * 15 * K * (U * X ^ 18) := by ring
    _ ≤ X * (U * X ^ 18) := Nat.mul_le_mul_right _ hK
    _ = _ := by ring

end NoisyPredicate
