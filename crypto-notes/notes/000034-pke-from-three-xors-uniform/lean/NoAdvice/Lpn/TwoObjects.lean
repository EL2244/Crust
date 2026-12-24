import NoAdvice.Inverter.HardParities
import NoAdvice.Lpn.Samples
import NoAdvice.Pads.Tree
import NoAdvice.Parities.Delegation
import NoAdvice.Parities.Function

/-! # Pads and the weak function from LPN

LPN samples for many secrets form a pseudorandom matrix that is, up to rare errors, of low rank. That is already a
generator in two parts, with nothing in the first part. And a single sample is, up to a rare error, an inner product,
which is what the weak pseudorandom function is made from. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Unif

variable {q C : ℕ} {T : ℕ → ℕ} {α : Type} [HasInput α] {e : α → Unif.Tree} {n u w : α → ℕ}

theorem pr_noisy {I K : Type} [Finite I] [Finite K] [Nonempty K] {u : ℕ} (i : I) (f : K → F2) :
    ((unif (K × (I → V u))).pr fun σ => f σ.1 + rareBit (σ.2 i) ≠ f σ.1) = 1 / 2 ^ u := by
  simp only [(by decide : ∀ a b : F2, a + b ≠ a ↔ b = 1)]
  rw [pr_unif_snd fun y : I → V u => rareBit (y i) = 1, ← pr_rareBit, ← law_apply (K := fun _ : I => V u) i, pr_law]

/-- **LPN gives a generator in two parts,** from which the pads are made (Lemmas 14.1 and 14.2(a)). -/
theorem LpnSecure.hasTwoParts (h : LpnSecure q C T) (hT : Regime T) (budget : WithinBudget T u) (hn : LogSize e n)
    (hu : LogSize e u) (sizes : ∀ a, 2 ≤ u a ∧ 2 * n a + 1 ≤ q * u a * C) : HasTwoParts e Unit q n u := by
  intro α' _ e' φ hφ z f hz hf range
  replace hn := hn.pull φ hφ.code
  replace hf := (hn.add (.const 1)).of_le hf fun a => (range a).2.2
  have hζ := (hf.of_le hz fun a => (range a).2.1).add (hu.pull φ hφ.code)
  have := hn.cube
  have := hf.cube.piConst Unit
  have := hζ.ptime
  have unknowns := (hζ.const_mul q).cube
  have secure := h (fun a => z a + u (φ a)) (fun a => V (n (φ a)) × (Unit → V (f a))) hζ
    (fun a => (budget (φ a)).imp fun _ h => ⟨h.1.trans (hT.mono (Nat.le_add_left ..)), (hφ.same a).symm.trans h.2⟩)
    (by ptime) fun a => ⟨(sizes _).1.trans (Nat.le_add_left ..), by
      have le := (sizes (φ a)).2.trans (Nat.mul_le_mul_right C (Nat.mul_le_mul_left q (Nat.le_add_left _ (z a))))
      have := (range a).2.2
      simpa [← pow_add] using Nat.pow_le_pow_right two_pos (show n (φ a) + f a ≤ q * (z a + u (φ a)) * C by omega)⟩
  refine ⟨⟨fun a => V (n (φ a)) × (Unit → V (f a)) → V (q * (z a + u (φ a))) → F2⟩,
    ⟨fun a => (V (q * (z a + u (φ a))) → F2) × (V (n (φ a)) × (Unit → V (f a)) → V (z a + u (φ a)))⟩,
    ⟨fun a => V (q * (z a + u (φ a)))⟩, fun _ ω => (lpn rareBit ω).2, fun _ _ _ => 0, fun _ A j x => A x j,
    fun _ ω j _ => ω.2.1 j, by dsimp only; ptime, by dsimp only; ptime, unknowns, fun a => ?_,
    by unfold lpn rareBit; dsimp only; ptime, by dsimp only; ptime, by dsimp only; ptime, .zero (by dsimp only; ptime),
    fun O hO => ?_, fun a A x => ?_⟩
  · simpa using Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left q (Nat.add_le_add_right (range a).2.1 (u (φ a))))
  · exact ((LooksUniform.shared_index (ι := O.T) (fun _ A σ => (lpn rareBit (A, σ)).2) secure hO (by ptime) (by ptime)
      (by unfold lpn rareBit; dsimp only; ptime)).map fun a y (p : O.T a × _) => y.2 p.1 p.2).congr (fun _ => rfl)
      fun a => ((law_snd _).trans (law_bijective (Equiv.curry ..).symm.bijective)).symm
  · simp only [zero_add]
    exact (pr_noisy x fun σ : _ → F2 => ∑ j, A x j * σ j).trans_le (one_div_two_pow_le (Nat.le_add_right ..))

/-- **LPN gives the weak pseudorandom function** (Lemma 14.2(b)). -/
theorem LpnSecure.hasFunction (h : LpnSecure q C T) (hT : Regime T) (budget : WithinBudget T u) (hn : LogSize e n)
    (hu : LogSize e u) {l : ℕ} (sizes : ∀ a, 2 * 2 ^ l ≤ u a ∧ 4 * n a + 3 ≤ q * u a * C ∧
      4 * n a + 5 ≤ (u a - 2) * 2 ^ l ∧ (q + 2) * u a * (l + 6) ≤ w a) : HasFunction e n w fun _ => l + 6 := by
  have two (a) : 2 ≤ u a := by have := Nat.two_pow_pos l; have := (sizes a).1; omega
  have points := ((hn.const_mul 4).add (.const 3)).cube
  have := (hu.const_mul q).cube
  have := hu.ptime
  refine LooksUniform.hasFunction (W := ⟨fun a => V (4 * n a + 3) → V (q * u a) → F2⟩)
    (Y := ⟨fun a => (V (q * u a) → F2) × (V (4 * n a + 3) → V (u a))⟩) (J := ⟨fun _ => Unit⟩) (K := Unit) (κ := 0)
    (l := l) (ζ := fun a => u a - 2) (σ := fun a => (q + 2) * u a) (T := fun _ A σ => (lpn rareBit (A, σ)).2)
    (h u _ hu budget points fun a => ⟨two a, by simpa using Nat.pow_le_pow_right two_pos (sizes a).2.1⟩)
    (fun _ A i c => A i c.2.2) (fun _ σ c => σ.1 c.2.2) (fun a A i => ?_) hn (hu.const_mul q) hu (.const _)
    (by dsimp only; ptime) (by dsimp only; ptime) (by unfold lpn rareBit; dsimp only; ptime) (by dsimp only; ptime)
    (by dsimp only; ptime) (budget.negligible hT e) (by simp) (fun a => (sizes a).2.2.1) (fun a => ?_) (by omega)
    fun a => (sizes a).2.2.2
  · rw [Nat.sub_add_cancel (two a)]
    exact (Law.pr_mono _ fun σ ne => by simpa [innerForm, lpn, Fintype.sum_prod_type] using ne).trans
      (pr_noisy i fun σ : _ → F2 => ∑ j, A i j * σ j).le
  · have := two a
    have := (sizes a).1
    rw [add_mul, show Fintype.card _ = 1 from Fintype.card_unit]
    exact ⟨lt_of_le_of_lt (show 2 ≤ _ by omega) Nat.lt_two_pow_self, by omega, by omega, by omega⟩

end NoAdvice
