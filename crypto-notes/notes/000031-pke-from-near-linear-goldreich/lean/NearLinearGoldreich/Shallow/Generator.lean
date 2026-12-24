import NearLinearGoldreich.Conditions
import NearLinearGoldreich.Parities.SmallCircuits
import NearLinearGoldreich.Walk

/-! # A generator without noise (Section 10.1)

We run the walk until all errors are gone. What is left is an ordinary generator, with the wiring as its public index.
Both the weak pseudorandom function and the hint problem use it. -/
noncomputable section
namespace NearLinearGoldreich
open Finset Pke Pke.WeakPrfs.Lin Recovery

/-- If v ≤ D^r, then s(v) is at least v/D. -/
theorem div_le_surplus {r v D : ℕ} (hr : 1 < r) (pos : 0 < v) (h : v ≤ D ^ r) : v / D ≤ surplus r v := by
  refine (le_surplus hr).2 (Nat.le_of_mul_le_mul_right ?_ pos)
  calc (v / D) ^ r * v ≤ (v / D) ^ r * D ^ r := Nat.mul_le_mul_left _ h
    _ ≤ v ^ r := (Nat.mul_pow ..).ge.trans (Nat.pow_le_pow_left (Nat.div_mul_le_self ..) r)
    _ = v ^ (r - 1) * v := by rw [← Nat.pow_succ]; congr 1; omega

/-- If v ≤ D^r, then (Parities) allows the bias 1/D. -/
theorem bias_allowed {r v D : ℕ} (pos : 0 < D) (h : v ≤ D ^ r) : (1 / D : ℝ) ^ (3 * r) * v ≤ 1 := by
  have : (0 : ℝ) < D := Nat.cast_pos.2 pos
  rw [div_pow, one_pow, mul_comm, mul_one_div, div_le_one (by positivity)]
  exact_mod_cast h.trans (Nat.pow_le_pow_right pos (by omega))

theorem two_sizes_le {a b L : ℕ} (ha : a < L) (hb : b < L) : 2 ^ a + 2 ^ b ≤ 2 ^ L := by
  have h₁ := Nat.pow_le_pow_right two_pos (show a + 1 ≤ L from ha)
  have h₂ := Nat.pow_le_pow_right two_pos (show b + 1 ≤ L from hb)
  rw [pow_succ] at h₁ h₂
  omega

/-- Two advantages, each of at most 2^τ units of a much higher level, add up to one unit of the level L. -/
theorem two_losses_le {a b τ L L₁ L₂ : ℕ} (ha : a ≤ 2 ^ τ) (hb : b ≤ 2 ^ τ) (h₁ : L + τ < L₁) (h₂ : L + τ < L₂) :
    a * lv L₁ + b * lv L₂ ≤ lv L := by
  have half {a L' : ℕ} (ha : a ≤ 2 ^ τ) (h : L + τ < L') : 2 * (a * lv L') ≤ lv L := by
    rw [← mul_assoc]
    refine mul_one_div_le_one_div (Nat.two_pow_pos L) ?_
    have : 2 * a * 2 ^ L ≤ 2 ^ L' := le_trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 ha)).trans_eq (by ring))
      (Nat.pow_le_pow_right two_pos (show L + τ + 1 ≤ L' from h))
    exact_mod_cast this
  linarith [half ha h₁, half hb h₂]

variable {τ m v K q h : ℕ} {b : ℝ}

theorem small_xor {α ι : Type} [Bits α] [Fintype ι] {a : ℕ} {f : ι → α → F2} (few : Fintype.card ι ≤ 2 ^ τ)
    (small : ∀ i, Recovery.Small τ a (f i)) : Recovery.Small τ (a + 2) fun x => ∑ i, f i x := fun large =>
  (HasCirc.sum univ fun i _ => small i large).mono <| by
    have pos : 0 < (2 ^ τ) ^ a := Nat.pow_pos (Nat.two_pow_pos τ)
    have := Nat.mul_le_mul_left ((2 ^ τ) ^ a) large
    rw [card_univ, len_F2, pow_succ', pow_succ]
    exact Nat.mul_le_mul few (by omega)

theorem small_parity {α : Type} [Bits α] {σ : α → Secrets v K} {π : α → Fin K → V v} (hv : v ≤ τ) (hK : K ≤ 2 ^ τ) (hσ : IsProj σ)
    (hπ : IsProj π) : Recovery.Small τ 5 fun x => ∑ a, σ x a (π x a) :=
  small_xor (a := 3) (by simpa using hK) fun a => Small.lookup (x := fun x => σ x a) (j := fun x => π x a) hv (by fun_prop) (by fun_prop)

/-- The key consists of h tuples of secrets. An output is the outcome of the walk on their h parities. -/
def generator (w : Walk b q h) (p : Wiring m v K) (σ : Fin h → Secrets v K) (α : V m) : F2 := w.Dec fun t => parity (σ t) p α

/-- A key that is read from distinct places of a uniform string is uniform. -/
theorem law_key {ι : Type} [Finite ι] (place : Fin h × Fin K × V v ↪ ι) :
    (law fun (y : ι → F2) t a x => y (place (t, a, x))) = unif (Fin h → Secrets v K) :=
  (law_comp (law_restrict place.injective) fun (y : Fin h × Fin K × V v → F2) t a x => y (t, a, x)).trans
    (law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun σ i => σ i.1 i.2.1 i.2.2, fun _ => rfl, fun _ => rfl⟩))

variable (w : Walk b q h)

/-- **Lemma 10.1,** the size. -/
theorem generator_size (large : 4 ≤ τ) (hm : m ≤ τ) (hv : v ≤ τ) (hK : K ≤ 2 ^ τ) (hh : h ≤ 2 ^ τ) :
    HasCirc (fun x : Wiring m v K × (Fin h → Secrets v K) => generator w x.1 x.2) (2 ^ (τ * 12)) := by
  have dec : Recovery.Small τ 10 w.Dec := fun large => w.program.hasCirc.mono <| by
    simp only [len_fun, Fintype.card_fin, len_F2, mul_one]
    generalize 2 ^ τ = Z at large hh
    monomial_bound large
  rw [pow_mul]
  exact Small.pi (a := 11) (by simpa using Nat.pow_le_pow_right two_pos hm) (fun α => dec.comp (b := 6)
    (Small.pi (a := 5) (by simpa using hh) fun t =>
      small_parity (σ := fun x : Wiring m v K × (Fin h → Secrets v K) => x.2 t) (π := fun x a => x.1 a α) hv hK (by fun_prop) (by fun_prop)))
    (Nat.pow_le_pow_right two_pos large)

/-- The tosses and the outputs of the generator differ with probability at most 2^(m - q). -/
theorem tosses_close (pos : 0 < K) : Close ((2 ^ m : ℕ) * lv q)
    (law fun x : Wiring m v K × (Fin h → Secrets v K) => (x.1, generator w x.1 x.2))
    (law fun x : Wiring m v K × (Fin h → Secrets v K) × (V m → w.Coin) =>
      (x.1, fun α => w.toss (fun t => parity (x.2.1 t) x.1 α) (x.2.2 α))) := by
  have uniform (p : Wiring m v K) (α) : (law fun σ : Secrets v K => parity σ p α) = unif F2 :=
    law_of_surjective (AddMonoidHom.mk' (fun σ : Secrets v K => parity σ p α) fun _ _ => sum_add_distrib) fun c =>
      ⟨fun a _ => if a = ⟨0, pos⟩ then c else 0, show ∑ a : Fin K, (if a = ⟨0, pos⟩ then c else 0) = c by simp⟩
  have rare := (unif (Wiring m v K × (Fin h → Secrets v K) × (V m → w.Coin))).pr_exists_le_card_mul_const (p := lv q)
    (E := fun α x => w.toss (fun t => parity (x.2.1 t) x.1 α) (x.2.2 α) ≠ generator w x.1 x.2.1 α) fun α => by
      have settles := w.settles
      rw [← law_prod_const (X := fun x : Wiring m v K × (Fin h → Secrets v K) × (V m → w.Coin) =>
        (fun t => parity (x.2.1 t) x.1 α, x.2.2 α)) fun p => law_pair_unif (law_pi_unif fun _ => uniform p α)
          (Y := fun _ (c : V m → w.Coin) => c α) fun _ => law_apply α, pr_law] at settles
      exact settles.trans_eq (by unfold lv; push_cast; rfl)
  rw [← law_prod_congr (X := fun x : Wiring m v K × (Fin h → Secrets v K) × (V m → w.Coin) => (x.1, generator w x.1 x.2.1))
    (Y := fun x : Wiring m v K × (Fin h → Secrets v K) => (x.1, generator w x.1 x.2)) fun p => law_fst fun σ => (p, generator w p σ)]
  refine Close.mono (Close.of_bad _ fun x good => congrArg Law.pure (Prod.ext rfl (funext fun α => ?_))) (rare.trans_eq (by simp))
  exact (not_not.1 fun ne => good ⟨α, ne⟩).symm

/-- **Lemma 10.1.** If the noisy parities are hard at the level q, then the generator is pseudorandom at the level q - O(τ). -/
theorem generator_pseudorandom {L : ℕ} (large : 4 ≤ τ) (hm : m ≤ τ) (hv : v ≤ τ) (pos : 0 < K) (hK : K ≤ 2 ^ τ) (hh : h ≤ 2 ^ τ)
    (hard : ParitiesHard m v K b (2 ^ q) (lv q)) (level : L + 13 * τ ≤ q) :
    Pseudorandom (2 ^ L) (lv L) fun x : Wiring m v K × (Fin h → Secrets v K) => (x.1, generator w x.1 x.2) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have sixteen : 16 ≤ 2 ^ τ := pow large
  have few : Fintype.card (V m) ≤ 2 ^ τ := by simpa using pow hm
  have size : h * (2 ^ τ) ^ 6 + Fintype.card (V m) * h ^ 8 ≤ 2 ^ (τ * 12) := by
    rw [pow_mul]
    generalize Fintype.card (V m) = n at few
    generalize 2 ^ τ = Z at sixteen hh few
    monomial_bound sixteen
  have tosses := w.hides (S' := 2 ^ L) (S₁ := (2 ^ τ) ^ 6) (fun _ (p : Wiring m v K) (σ : Secrets v K) => parity σ p)
    (fun _ σ => Small.pi (a := 5) few (fun α => small_parity (σ := fun _ : Wiring m v K => σ) (π := fun p a => p a α) hv hK
      (by fun_prop) (by fun_prop)) sixteen) (fun _ => hard)
    (by have := two_sizes_le (a := L) (b := τ * 12) (L := q) (by omega) (by omega); omega)
  exact ((tosses_close w pos).indist.trans tosses).mono le_rfl (two_losses_le (pow hm) hh (by omega) (by omega))

end NearLinearGoldreich
