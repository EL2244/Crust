import TensorIsomorphism.Basic.Fields
import TensorIsomorphism.Time.Asymptotics

/-! # What Theorem 7.4 gives for `O(n³)` levels and `O(q n³)` children, as in the ladders of tensors and of forms -/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Filter Ladder

/-- A bound that is polynomial in the tables of the field and in `n` is a power of `n + q`. -/
theorem exists_le_pow {w : GF × ℕ → ℕ} (h : PBound enc w) : ∃ c, ∀ F n, w (F, n) ≤ (n + F.q) ^ c :=
  ((measures_field.prod measures_nat).le_pow h).exists.imp fun _ le F n =>
    le _ _ (le_add_left F.two_le) (Nat.add_comm F.q n).le

/-- If an assumption holds along every sequence of formats, then one negligible advantage is good for all the formats,
because the sequence can be that of the weakest ones. -/
theorem polynomially_all_formats {φ : Type} {formats : ℕ → Set φ} {P : φ → ℕ → ℝ → Prop}
    (nonempty : ∀ n, (formats n).Nonempty) (mono : ∀ f : ℕ → φ, Monotonic fun n => P (f n))
    (h : ∀ f : ℕ → φ, (∀ n, f n ∈ formats n) → Polynomially fun n => P (f n)) :
    Polynomially fun n S ε => ∀ f ∈ formats n, P f S ε := by
  have inhabited (n) : Nonempty (formats n) := (nonempty n).to_subtype
  have all : Polynomially fun n S ε => ∀ f : formats n, P f S ε :=
    Level.forall_of_seq (P := fun n (f : formats n) => P f) (fun f => h _ fun n => (f n).2) fun _ => mono _
  exact all.imp (.of_forall fun _ _ _ all f mem => all ⟨f, mem⟩)

/-- An efficient family that for `n ≥ n₀` is a ladder with `ζ = δ = q ^ (-n)`, `O(n³)` levels and `O(q n³)` children. -/
structure IsCubic (𝓛 : GF → ℕ → Ladder) (n₀ : ℕ) : Prop where
  efficient : Ladder.IsEfficient fun p : GF × ℕ => 𝓛 p.1 p.2
  valid : ∃ c : ℕ, ∀ F n, n₀ ≤ n → (𝓛 F n).Valid (1 / F.q ^ n) (1 / F.q ^ n) ((n + F.q) ^ c)
  counts : ∃ C, ∀ F n, n₀ ≤ n → (𝓛 F n).L ≤ C * n ^ 3 ∧ (𝓛 F n).D ≤ C * n ^ 3 * F.q

variable {𝓛 : GF → ℕ → Ladder} {n₀ : ℕ}

/-- The bounds of Theorems 8.2 and 8.3. -/
theorem IsCubic.walk (h : IsCubic 𝓛 n₀) : ∃ c : ℕ, ∀ (F : GF) (n lam : ℕ), n₀ ≤ n →
    let P := (𝓛 F n).walk lam
    P.messages ≤ c * n ^ 3 ∧
    (∀ bob alice, total Message.objects (P.transcript bob alice) ≤ c * lam * F.q * n ^ 9) ∧
    P.error ≤ Real.exp (-lam) ∧
    ∀ 𝒜 S ε, Hides 𝒜 (𝓛 F n) (S + (n + F.q + lam) ^ c) ε →
      Secure 𝒜 P S (c * lam * F.q * n ^ 6 * (ε + 1 / F.q ^ n)) := by
  obtain ⟨efficient, ⟨c₀, valid⟩, C, counts⟩ := h
  obtain ⟨W, small, secure⟩ := efficient.secure (sampler := fun p => (p.2 + p.1.q) ^ c₀) (by polytime)
  obtain ⟨c, le, large⟩ := ((((measures_field.prod measures_nat).prod measures_nat).le_pow small).and
    (eventually_ge_atTop (3 * C + 256 * C ^ 3 + 48 * C ^ 2))).exists
  refine ⟨c, fun F n lam hn => ?_⟩
  obtain ⟨levels, children⟩ := counts F n hn
  have valid := valid F n hn
  have two := F.two_le
  have one := valid.one_le
  have fewer : C * n ^ 3 ≤ C * n ^ 3 * F.q := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, fun bob alice => ?_, valid.error_le lam, fun 𝒜 S ε hide => ?_⟩
  · calc 2 * (𝓛 F n).L + 1
      _ ≤ 3 * C * n ^ 3 := by rw [Nat.mul_assoc]; omega
      _ ≤ c * n ^ 3 := Nat.mul_le_mul_right _ (by omega)
  · calc _ = (𝓛 F n).N lam * ((𝓛 F n).L + (𝓛 F n).D) := total_objects ..
      _ ≤ 256 * lam * (C * n ^ 3) ^ 2 * (C * n ^ 3 * F.q) := objects_le levels children fewer lam
      _ = 256 * C ^ 3 * (lam * F.q * n ^ 9) := by ring
      _ ≤ c * (lam * F.q * n ^ 9) := Nat.mul_le_mul_right _ (by omega)
      _ = c * lam * F.q * n ^ 9 := by ring
  · obtain ⟨nonneg, safe⟩ := secure (F, n) lam valid
      (Nat.add_le_add_left (le ((F, n), lam) (n + F.q + lam) (by omega) (by dsimp only; omega)) S) hide
    have rare := (F.inv_pow_pos n).le
    refine safe.mono le_rfl ((advantageBound_le levels children fewer lam nonneg rare rare).trans ?_)
    generalize 1 / (F.q : ℝ) ^ n = ζ at rare
    have many : ζ ≤ (C * n ^ 3 * F.q : ℕ) * ζ := le_mul_of_one_le_left rare (Nat.one_le_cast.2 (by omega))
    calc _ ≤ 16 * lam * ((C * n ^ 3 : ℕ) : ℝ) * (3 * (C * n ^ 3 * F.q : ℕ) * (ε + ζ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (48 * C ^ 2 : ℕ) * (lam * F.q * n ^ 6 * (ε + ζ)) := by push_cast; ring
      _ ≤ c * (lam * F.q * n ^ 6 * (ε + ζ)) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity)
      _ = c * lam * F.q * n ^ 6 * (ε + ζ) := by ring

theorem IsCubic.isPolynomial (h : IsCubic 𝓛 n₀) (F : GF) (efficient : Ladder.IsEfficient (𝓛 F)) : IsPolynomial (𝓛 F) :=
  let ⟨c, valid⟩ := h.valid
  ⟨efficient, _, _, fun n => (n + F.q) ^ c, F.negligible, F.negligible, by polytime, eventually_atTop.2 ⟨n₀, valid F⟩⟩

end TensorIsomorphism
