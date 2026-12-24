import LpnObfuscation.Lpn.Samples
import Shared.Complexity.Circuit.Majority

/-! # A cipher that encrypts its own key (Section 4)

It is adapted from the cipher of Applebaum, Cash, Peikert and Sahai. To encrypt a bit, take `2 * 2 ^ ρ` LPN samples and add the bit
to each of their answers. To decrypt, subtract the inner products and take the majority. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Finset

variable {G : GateSet} {D Q L ρ T : ℕ} {μ : ℝ}

abbrev Ciphertext (D ρ : ℕ) : Type := Fin (2 * 2 ^ ρ) → Str D × F2

/-- One LPN sample, with `m` added to its answer. -/
def vote (μ : ℝ) (σ : Str D) (m : F2) : Law (Str D × F2) :=
  (unif (Str D)).bind fun a => (answer μ σ a).map fun y => (a, y + m)

def encrypt (μ : ℝ) (ρ : ℕ) (σ : Str D) (m : F2) : Law (Ciphertext D ρ) := (vote μ σ m).iid _

def decrypt (σ : Str D) (c : Ciphertext D ρ) : F2 := majority fun j => (c j).2 + (c j).1 ⬝ᵥ σ

/-! ## Security -/

/-- Anyone can turn a plain sample into a vote for `⟨u, σ⟩ + m`, by adding `u` to its equation. -/
theorem vote_affine (σ u : Str D) (m : F2) : vote μ σ (u ⬝ᵥ σ + m) = (vote μ σ 0).map (· + (u, m)) := by
  conv_lhs => rw [vote, ← law_add_right u, law_bind]
  simp only [vote, answer, Law.bind_map, Law.map_map]
  refine Law.bind_congr _ fun a => Law.map_congr _ fun e => Prod.ext rfl ?_
  simp only [add_dotProduct, Prod.snd_add]
  exact (by decide : ∀ x y e m : F2, x + y + e + (y + m) = x + e + 0 + m) _ _ _ _

/-- Encryptions of zero are plain samples. -/
theorem LpnHardWith.encrypts_zero (h : LpnHardWith G D Q μ L) (ι : Type) [Fintype ι]
    (few : Fintype.card ι * (2 * 2 ^ ρ) ≤ Q) :
    LooksUniform G L ((unif (Str D)).bind fun σ => (encrypt μ ρ σ 0).iid ι) := by
  let arrange : (ι × Fin (2 * 2 ^ ρ) → Str D) × (ι × Fin (2 * 2 ^ ρ) → F2) ≃ (ι → Ciphertext D ρ) :=
    ⟨fun s i j => (s.1 (i, j), s.2 (i, j)), fun c => (fun p => (c p.1 p.2).1, fun p => (c p.1 p.2).2),
      fun _ => rfl, fun _ => rfl⟩
  have plain := (h.samples (ι × Fin (2 * 2 ^ ρ)) (by simpa using few)).map
    (f := fun s i j => (s.1 (i, j), s.2 (i, j))) (by fun_prop) (law_bijective arrange.bijective)
  have flat (σ : Str D) : (encrypt μ ρ σ 0).iid ι = ((vote μ σ 0).iid (ι × Fin (2 * 2 ^ ρ))).map Function.curry := by
    rw [Law.iid, Law.iid, Law.pi_uncurry, Law.map_map]; rfl
  simp only [flat]
  simp only [Law.iid, vote, Law.pi_bind, Law.pi_map, Law.bind_map, Law.map_map, add_zero]
  rw [Law.bind_comm, ← unif_pi]
  exact plain

/-- **Encryptions of affine functions of the key look uniform.** -/
theorem LpnHardWith.encrypts_own_key (h : LpnHardWith G D Q μ L) {ι : Type} [Fintype ι]
    (few : Fintype.card ι * (2 * 2 ^ ρ) ≤ Q) {message : ι → Str D → F2}
    (affine : ∀ i, ∃ u m, ∀ σ, message i σ = u ⬝ᵥ σ + m) :
    LooksUniform G L ((unif (Str D)).bind fun σ => Law.pi fun i => encrypt μ ρ σ (message i σ)) := by
  choose u m affine using affine
  have shifted := (h.encrypts_zero ι few).map (f := (· + fun i _ => (u i, m i))) (IsShift.id.add_const _)
    (law_add_right _)
  simp only [affine, encrypt, Law.iid, vote_affine, Law.pi_map]
  exact shifted

/-! ## Correctness -/

/-- Decryption fails with probability at most `2 ^ -T`. -/
def DecryptsWell (μ : ℝ) (ρ T : ℕ) : Prop :=
  ∀ D (σ : Str D) m, (encrypt μ ρ σ m).pr (decrypt σ · ≠ m) ≤ 1 / 2 ^ T

/-- There are `4 ^ k` patterns of `2 k` noise bits, and one with `k` or more ones has probability at most
`(μ (1 - μ)) ^ k`. This gives both bounds of (10.1). -/
theorem pr_half_noisy (h₀ : 0 ≤ μ) (h₁ : μ ≤ 1 / 2) (k : ℕ) :
    ((bernoulliBits (Fin (2 * k)) μ).pr fun e => #{j | ¬e j = 1} ≤ #{j | e j = 1}) ≤ (4 * (μ * (1 - μ))) ^ k := by
  have h₂ : 0 ≤ 1 - μ := by linarith
  have pattern (e : Str (2 * k)) (noisy : #{j | ¬e j = 1} ≤ #{j | e j = 1}) :
      (bernoulliBits _ μ).mass e ≤ (μ * (1 - μ)) ^ k := by
    have total := card_filter_add_card_filter_not (s := univ) fun j => e j = 1
    rw [card_univ, Fintype.card_fin] at total
    rw [mass_bernoulli h₀ (by linarith), prod_ite, prod_const, prod_const]
    generalize #{j | ¬e j = 1} = zeros at noisy total ⊢
    generalize #{j | e j = 1} = ones at noisy total ⊢
    obtain ⟨d, rfl, rfl⟩ : ∃ d, k = d + zeros ∧ ones = k + d := ⟨k - zeros, by omega, by omega⟩
    rw [mul_pow, pow_add μ (d + zeros), pow_add (1 - μ), mul_assoc]
    gcongr
    linarith
  rw [Law.pr_eq_sum, sum_filter]
  calc _ ≤ ∑ _e : Str (2 * k), (μ * (1 - μ)) ^ k :=
        sum_le_sum fun e _ => by split_ifs with noisy; exacts [pattern e noisy, by positivity]
    _ = _ := by rw [mul_pow (4 : ℝ)]; norm_num [pow_mul]

theorem pr_decrypt_ne (h₀ : 0 ≤ μ) (h₁ : μ ≤ 1 / 2) (σ : Str D) (m : F2) :
    (encrypt μ ρ σ m).pr (decrypt σ · ≠ m) ≤ (4 * (μ * (1 - μ))) ^ 2 ^ ρ := by
  have noise : bernoulliBit μ = (vote μ σ m).map fun s => s.2 + s.1 ⬝ᵥ σ + m := by
    simp only [vote, answer, Law.bind_map, Law.map_map, (by decide : ∀ x e m : F2, x + e + m + x + m = e), Law.map_id,
      Law.bind_const]
  refine le_trans ?_ (pr_half_noisy h₀ h₁ _)
  rw [bernoulliBits, noise, Law.iid, Law.pi_map, Law.pr_map]
  refine Law.pr_mono _ fun c wrong => ?_
  simpa only [F2.add_eq_one_iff, ne_eq, not_not] using card_le_of_majority_ne wrong

/-- At a low rate each pair of votes divides the error by `2 ^ ζ`. -/
theorem decryptsWell_of_low_rate {ζ : ℕ} (h₀ : 0 ≤ μ) (low : μ ≤ 1 / 2 ^ (ζ + 2)) (votes : T ≤ ζ * 2 ^ ρ) :
    DecryptsWell μ ρ T := fun _ σ m => by
  have h₁ : μ ≤ 1 / 2 := by simpa using low.trans (inv_two_pow_le (a := 1) (by omega))
  have four : 4 * (1 / 2 ^ (ζ + 2) : ℝ) = 1 / 2 ^ ζ := by ring
  calc _ ≤ (4 * (μ * (1 - μ))) ^ 2 ^ ρ := pr_decrypt_ne h₀ h₁ σ m
    _ ≤ (1 / 2 ^ ζ) ^ 2 ^ ρ := pow_le_pow_left₀ (by nlinarith) (by nlinarith) _
    _ ≤ 1 / 2 ^ T := by rw [one_div_pow, ← pow_mul]; exact inv_two_pow_le votes

/-- At any rate below 1/2 the error is halved by every `k` pairs of votes. -/
theorem Biased.decryptsWell {k : ℕ} (h : Biased μ k) (votes : k * T ≤ 2 ^ ρ) : DecryptsWell μ ρ T := fun _ σ m =>
  calc _ ≤ (4 * (μ * (1 - μ))) ^ 2 ^ ρ := pr_decrypt_ne h.nonneg h.le_half σ m
    _ = (1 - (1 - 2 * μ) ^ 2) ^ 2 ^ ρ := by congr 1; ring
    _ ≤ 1 / 2 ^ T := one_sub_pow_le (by nlinarith [h.nonneg, h.le_half]) h.bias votes

/-- A message of `2 ^ a` bits is decrypted correctly as a whole. -/
theorem DecryptsWell.all {a : ℕ} (h : DecryptsWell μ ρ (T + a)) {ι : Type} [Fintype ι] (few : Fintype.card ι ≤ 2 ^ a)
    (σ : Str D) (m : ι → F2) :
    ((Law.pi fun i => encrypt μ ρ σ (m i)).pr fun c => ∃ i, decrypt σ (c i) ≠ m i) ≤ 1 / 2 ^ T := by
  have one (i : ι) : ((Law.pi fun i => encrypt μ ρ σ (m i)).pr fun c => decrypt σ (c i) ≠ m i) ≤ 1 / 2 ^ (T + a) :=
    (Law.pr_pi_apply (fun i => encrypt μ ρ σ (m i)) i (decrypt σ · ≠ m i)).trans_le (h D σ (m i))
  exact (Law.pr_exists_le_card_mul_const _ one).trans (mul_inv_two_pow_le few le_rfl)

end LpnObfuscation
