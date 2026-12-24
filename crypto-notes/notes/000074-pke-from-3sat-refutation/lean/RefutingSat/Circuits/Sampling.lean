import RefutingSat.Circuits.Counting
import Shared.Probability.Concentration.Hoeffding

/-!
# Circuits with coins, and how to remove the coins

A circuit with coins is a random circuit. Its distribution is arbitrary, and need not have a sampler. If such a circuit
accepts some inputs noticeably more often than others, then a vote among a short list of its instances, wired into one
circuit, separates the two kinds of input without error.
-/

noncomputable section
namespace RefutingSat
open Complexity Finset

variable {X α β ι : Type}

/-- `k x` is the distribution of `f x`, for a random function `f` that always has the property `P`. -/
def Sampled (P : (X → α) → Prop) (k : X → Law α) : Prop :=
  ∃ μ : Law (X → α), (∀ f ∈ μ.support, P f) ∧ ∀ x, k x = μ.map (· x)

namespace Sampled
variable {P P' : (X → α) → Prop} {Q : (X → β) → Prop} {k : X → Law α}

theorem mono (h : Sampled P k) (imp : ∀ f, P f → P' f) : Sampled P' k :=
  h.imp fun _ hμ => ⟨fun f hf => imp f (hμ.1 f hf), hμ.2⟩

theorem congr {k' : X → Law α} (h : Sampled P k) (eq : ∀ x, k' x = k x) : Sampled P k' := funext eq ▸ h

theorem pure {f : X → α} (h : P f) : Sampled P fun x => Law.pure (f x) :=
  ⟨Law.pure f, by simpa [Law.support_pure] using h, fun _ => rfl⟩

/-- Coins whose distribution does not depend on the input. -/
theorem coins (ν : Law β) {k : β → X → Law α} (h : ∀ b ∈ ν.support, Sampled P (k b)) :
    Sampled P fun x => ν.bind fun b => k b x := by
  have := (h _ ν.support_nonempty.choose_spec).nonempty
  choose! μ good eq using h
  refine ⟨ν.bind μ, fun f hf => ?_, fun x => ?_⟩
  · obtain ⟨b, hb, hf⟩ := Law.mem_support_bind.1 hf
    exact good b hb f hf
  · rw [Law.bind_map]
    exact ν.bind_congr_support fun b hb => eq b hb x

theorem bind {g : X → α → Law β} (h : Sampled P k) (hg : ∀ f, P f → Sampled Q fun x => g x (f x)) :
    Sampled Q fun x => (k x).bind (g x) :=
  have ⟨μ, good, eq⟩ := h
  (coins μ fun f hf => hg f (good f hf)).congr fun x => by rw [eq, Law.map_bind]

theorem map {g : X → α → β} (h : Sampled P k) (hg : ∀ f, P f → Q fun x => g x (f x)) :
    Sampled Q fun x => (k x).map (g x) :=
  h.bind (g := fun x a => Law.pure (g x a)) fun f hf => pure (hg f hf)

theorem of_coins (ν : Law β) {g : β → X → α} (h : ∀ b, P (g b)) : Sampled P fun x => ν.map fun b => g b x :=
  coins ν (k := fun b x => Law.pure (g b x)) fun b _ => pure (h b)

theorem pi [Finite ι] {P : ι → (X → α) → Prop} {k : ι → X → Law α} (h : ∀ i, Sampled (P i) (k i)) :
    Sampled (fun f : X → ι → α => ∀ i, P i fun x => f x i) fun x => Law.pi fun i => k i x := by
  choose μ good eq using h
  refine ⟨(Law.pi μ).map fun f x i => f i x, fun f hf i => ?_, fun x => ?_⟩
  · obtain ⟨f, hf', rfl⟩ := Law.mem_support_map.1 hf
    exact good i _ (Law.mem_support_pi.1 hf' i)
  · simp only [eq, Law.pi_map, Law.map_map]

/-- The input may be computed from something else. -/
theorem comp {W : Type} {R : (W → α) → Prop} (h : Sampled P k) (φ : W → X) (hφ : ∀ f, P f → R fun w => f (φ w)) :
    Sampled R fun w => k (φ w) :=
  have ⟨μ, good, eq⟩ := h
  (coins μ (k := fun f w => Law.pure (f (φ w))) fun f hf => pure (hφ f (good f hf))).congr fun w => eq (φ w)

/-- The input may decide which of several distributions to draw from. -/
theorem select [Finite ι] {k : ι → X → Law α} (h : ∀ i, Sampled P (k i)) (which : X → ι)
    (hP : ∀ f : ι → X → α, (∀ i, P (f i)) → P' fun x => f (which x) x) : Sampled P' fun x => k (which x) x :=
  ((pi h).map (g := fun x a => a (which x)) fun f hf => hP (fun i x => f x i) hf).congr fun x =>
    (Law.pi_map_apply (fun i => k i x) (which x)).symm

end Sampled

/-- **Removing the coins.** A gap of `1 / N` in the acceptance probability is detected on all inputs at once. -/
theorem Sampled.exists_separator [Bits X] [Faithful X] {N d : ℕ} {k : X → Law Prop} (h : Sampled (Easy N d) k)
    (short : len X ≤ N) (pos : 0 < N) (p : ℝ) :
    ∃ A : X → Prop, Easy N (d + 6) A ∧ ∀ x, (p + 1 / N ≤ (k x).pr id → A x) ∧ (A x → p < (k x).pr id) := by
  classical
  have : Finite X := Finite.of_injective _ Faithful.inj
  let := Fintype.ofFinite X
  obtain ⟨μ, easy, eq⟩ := h
  have posN : (0 : ℝ) < N := Nat.cast_pos.2 pos
  have enough : (Fintype.card X : ℝ) * 2 < Real.exp (N + 2 : ℕ) :=
    calc _ < ((2 ^ (N + 2) : ℕ) : ℝ) := by
          have := (card_le_two_pow_len (α := X)).trans (Nat.pow_le_pow_right two_pos short)
          have := Nat.two_pow_pos N
          exact_mod_cast (by rw [pow_add]; omega : Fintype.card X * 2 < 2 ^ (N + 2))
      _ ≤ Real.exp 1 ^ (N + 2) := by push_cast; gcongr; linarith [Real.add_one_le_exp 1]
      _ = _ := by rw [← Real.exp_nat_mul, mul_one]
  obtain ⟨f, mem, close⟩ := μ.exists_sample_forall_abs_lt (ι := Fin (2 * N ^ 2 * (N + 2))) (ε := 1 / (2 * N))
    (l := 0) (u := 1) univ (fun (x : X) f => if f x then 1 else 0) (fun _ _ _ => by split_ifs <;> norm_num)
    (by positivity) (by
      rw [Fintype.card_fin, show 2 * ((2 * N ^ 2 * (N + 2) : ℕ) : ℝ) * (1 / (2 * N)) ^ 2 / (1 - 0) ^ 2 = (N + 2 : ℕ) by
        push_cast; field_simp; ring, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      exact enough)
  have length : 2 * N ^ 2 * (N + 2) ≤ budget N 0 := by rw [budget_zero]; ring_nf; omega
  have votes := Easy.card (s := univ) (P := f) (N := budget N 0) (d := d) (by simpa using length) fun i _ =>
    (easy _ (mem i)).of_le (budget_mono (le_budget (by omega)) le_rfl)
  refine ⟨_, ((votes.of_le (budget_le_budget le_rfl _)).map
    fun c : ℕ => p + 1 / (2 * N) ≤ c / ((2 * N ^ 2 * (N + 2) : ℕ) : ℝ)).mono, fun x => ?_⟩
  have near := abs_lt.1 (close x (mem_univ x))
  have half : 1 / (N : ℝ) = 2 * (1 / (2 * N)) := by field_simp
  rw [← Law.pr_eq, sum_boole, Fintype.card_fin] at near
  rw [eq, Law.pr_map]
  simp only [id]
  constructor <;> intro _ <;> linarith [near.1, near.2]

end RefutingSat
