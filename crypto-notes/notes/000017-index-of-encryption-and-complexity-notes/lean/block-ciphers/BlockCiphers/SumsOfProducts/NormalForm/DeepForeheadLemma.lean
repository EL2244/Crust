import BlockCiphers.SumsOfProducts.NormalForm.DeepForeheadInductionStep

/-! The deep forehead lemma holds for circuits of every level (`uDeepForehead`). Level zero is the forehead lemma
for polynomials of constant degree. The induction step passes from the scale `t` to a prime of about the size of a
fixed root of `t`, found by search. -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

/-- The deep forehead lemma at level zero. -/
theorem uDeepForehead_zero : UDeepForehead.{u} 0 := by
  intro A Δ D
  obtain ⟨Δ', t₀, h⟩ := exists_forehead.{u} A (D * Δ) (1 * D)
  refine ⟨0, D * Δ', max t₀ 1, ?_⟩
  intro α e At K W Ans _ _ _ _ _ _ _ _ t m U V ans hw hW hA ht hm bud good ι _ _ Γ hι card hΓ
  obtain ⟨Ψ, Y, eΨ, eY, deg, hsplit⟩ := h e At K W ι t m (fun a v => NormalForm.Poly D (U a v)) (fun a => NormalForm.Poly D (V a)) Γ hw.atoms
    hw.players hW hι ht hm
    (bud.add_two_pow fun a => (good a).2.2.2.2.2.trans
      (Nat.pow_le_pow_right Nat.two_pos (Nat.le_mul_of_pos_right _ (le_of_max_le_right (good a).1))))
    (hw.holdings.poly D) (hw.window.poly D) hΓ.1 fun a => by
      obtain ⟨h₀, h₁, h₂, h₃, h₄, -⟩ := good a
      exact ⟨le_of_max_le_left h₀, h₁, h₂, h₃, h₄, card a,
        fun v => Poly.mono le_rfl (hw.le a v), Poly.le_degLE (hw.deg a) D,
        fun ω i => Shared.poly_le (Poly.mono le_rfl (hw.shared a) (hΓ.2 ⟨a, ω, i⟩))⟩
  exact ⟨_, _, _, Ψ, .batch (win := fun _ _ => ()) hA (by ptime) (by simp) (.const _)
    ⟨eΨ, fun p => Poly.poly_le le_rfl ((deg p.1).1 _)⟩, Y, ⟨eY, fun p => Poly.poly_le le_rfl ((deg p.1).2 ..)⟩,
    hsplit.of_knows (.inr (by ptime)) (.inr (by ptime))⟩

/-- The step from level `j` to level `j + 1`. The scale is a prime `p` satisfying `p ^ k ≤ t ≤ p ^ (2 * k)`,
obtained by search. -/
theorem UDeepForehead.succ {j : ℕ} (h : UDeepForehead.{u} j) : UDeepForehead.{u} (j + 1) := by
  intro A Δ D
  obtain ⟨d, k, hk, hkd, hdk⟩ := exists_tuple_exponents A
  obtain ⟨A', D', p₀, H⟩ := exists_splits_tuples h.splitPieces d (2 * k * A) Δ D
  obtain ⟨t₀, ht₀⟩ := exists_prime_root (k := k) (by omega) p₀
  refine ⟨A', D', max t₀ (Δ + 1), fun α e At K W Ans _ _ _ _ _ _ _ _ t m U V ans hw hW hA ht hm bd hle
    ι _ _ Γ hι hιm hΓ => ?_⟩
  choose ht₁ htK hm1 hmA hWt hAtm using hle
  obtain ⟨p, hp, spec⟩ := PDec.exists_ptime_nat ht.pbound
    (p := fun a u => p₀ ≤ u ∧ u.Prime ∧ u ^ k ≤ t a ∧ t a ≤ u ^ (2 * k)) (by ptime) fun a =>
      let ⟨u, hu⟩ := ht₀ (t a) (le_of_max_le_left (ht₁ a))
      ⟨u, (Nat.le_self_pow (by omega) u).trans hu.2.2.1, hu⟩
  choose hle hp₀ prime hpt htp using spec
  have (a : α) : Fact (p a).Prime := ⟨prime a⟩
  have hA₁ (a : α) : t a ^ A ≤ p a ^ (2 * k * A) := pow_le_pow_mul (htp a) A
  have hA' (a : α) : p a ^ A' ≤ t a ^ A' := Nat.pow_le_pow_left (hle a) A'
  obtain ⟨New, _, _, q, hask, Y, hY, hsplit⟩ := H e At K W ι Ans p m (fun a => m a * t a) U V ans
    hw hW hι hA hp hm (hm.mulNat ht) bd
    (fun a => ⟨hp₀ a, ((Nat.pow_le_pow_right (prime a).pos hkd).trans (hpt a)).trans (htK a),
      (le_of_max_le_right (ht₁ a)).trans (htK a),
      ((hWt a).trans (hA₁ a)).trans (Nat.pow_le_pow_right (prime a).pos hdk), hm1 a, (hmA a).trans (hA₁ a), hιm a,
      hAtm a, Nat.mul_le_mul_left _ (hk ▸ hpt a)⟩)
    Γ (hΓ.mono le_rfl (fun _ => le_rfl) (fun _ => hA₁ _) fun _ => le_rfl)
  exact ⟨New, _, _, q, hask.mono le_rfl (fun _ => le_rfl) hA' fun _ => le_rfl,
    Y, hY.mono le_rfl (fun _ => le_rfl) (fun _ => hA' _) fun _ => le_rfl, hsplit⟩

/-- The deep forehead lemma, at every level `j`. -/
theorem uDeepForehead (j : ℕ) : UDeepForehead.{u} j := by
  induction j with
  | zero => exact uDeepForehead_zero
  | succ j ih => exact ih.succ

theorem uSplitPieces (j : ℕ) : USplitPieces.{u} j := (uDeepForehead j).splitPieces

end Pke.UNormalForm
