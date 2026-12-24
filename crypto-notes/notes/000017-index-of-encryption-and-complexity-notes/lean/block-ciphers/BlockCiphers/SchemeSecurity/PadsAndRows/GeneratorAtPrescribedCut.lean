import BlockCiphers.SchemeSecurity.Encryption.GeneratorFromRandomWindows

/-! Given a pseudorandom function in NC¹ and a hard hint problem, the quadratic generator at a prescribed cut
(`cutLaw`) is pseudorandom for all labels, columns, names and sources (`exists_plan_cutLaw`). The loss in security
is 2^O(n). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys Filter Notions

/-- For all labels, columns, names and sources, the law at a prescribed cut is valid on the named tree. -/
theorem exists_plan_cutLaw {F : Notions.Family} {e : ℕ} (hF : InNC1 F) (he : 2 ≤ e) (A : ℕ) :
    ∃ a K : ℕ, ∀ p : Keys.Plan, a ≤ p.a → ∀ᶠ n in atTop, ∀ {C : Codes} (label : Fin n → C.Label) (col : p.Cols n)
      {R V Jx Src : Type} [Bits R] [Fintype V] [Fintype Jx]
      (Φ : Quad.Frame (p.shape n).Node (p.Index n) V Jx C (2 * p.ka + 1)) (Sr : Sources C (2 * p.ka + 1) Src)
      (φ : R × (V → F2) → V → Pke.V (n ^ e)) (v₀ : V) {s s' : ℕ} {ε : ℝ},
      Φ.len ≤ p.k → Fintype.card C.Chunk ≤ 2 ^ p.u n → len R ≤ 2 ^ n → Fintype.card V ≤ 2 ^ p.u n →
      2 ^ (8 * p.u n) ≤ Fintype.card Jx → HasProgs φ (n ^ A) → Pseudorandom s ε (curryFamily F (n ^ e)) →
      ¬Solved φ v₀ s ε → 3 * s' + 2 ^ (K * n) ≤ s →
      (Sr.cutLaw Φ (n ^ e) (p.levels label col) rfl).Holds s' (2 ^ (K * n) * ε) := by
  obtain ⟨a, K, supply⟩ := Quad.exists_plan_supply hF he A
  obtain ⟨k, law⟩ := Quad.exists_law_holds
  refine ⟨a, (K + 1) * (k + 1) + 1, fun p ha => ?_⟩
  filter_upwards [supply p ha, p.eventually_fits, eventually_ge_atTop 2]
    with n supply h hn C label col R V Jx Src _ _ _ Φ Sr φ v₀ s s' ε hlen chunk hR hV few hφ prf hard hs so name S
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have short := h.short
  have words {l : ℕ} (hl : l ≤ Φ.len) : Fintype.card C.Chunk ^ l ≤ 2 ^ (p.k * p.u n) :=
    (pow_le_pow_mul chunk l).trans (pow ((mul_comm ..).trans_le (Nat.mul_le_mul_right _ (hl.trans hlen))))
  have split : ((K + 1) * (k + 1) + 1) * n = (K + 1) * n * k + K * n + 2 * n := by ring
  have room : 3 * (2 ^ ((K + 1) * n)) ^ k + 2 ^ (K * n) ≤ 2 ^ (((K + 1) * (k + 1) + 1) * n) := by
    rw [split, ← pow_mul]
    generalize (K + 1) * n * k = x, K * n = y
    have := pow (x.le_add_right y)
    have := pow (y.le_add_left x)
    have := pow (show x + y + 2 ≤ x + y + 2 * n by omega)
    rw [pow_add _ _ 2] at this
    omega
  have hn' : n ≤ (K + 1) * n := Nat.le_mul_of_pos_left n K.succ_pos
  have main := law Φ (n ^ e) (σ := Sr.system Φ (p.system label col) so name S) ((p.levels label col).relabel _)
    (Z := 2 ^ ((K + 1) * n)) (s := s' + (2 ^ ((K + 1) * n)) ^ k) rfl
    (((supply label col φ v₀ ((Φ.le_len (l := 1)).trans hlen) hR hV few
      (Φ.wordJx.card_le.trans ((words Φ.le_len).trans (pow (by omega)))) hφ prf hard (by omega)).mono
        (pow (Nat.mul_le_mul_right n K.le_succ))).relabel _)
    ((words Φ.le_len).trans (pow (by omega))) (by simpa using pow hn')
    ((words le_rfl).trans (pow (by omega))) le_rfl
  refine Indist.mono main le_rfl ?_
  push_cast
  rw [← mul_assoc, ← pow_mul, ← pow_add, split]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_add_right ..)) prf.nonneg

end Pke.IndependentFactors
