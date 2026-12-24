import BlockCiphers.ShortWitnesses.KeysWithoutSampler.LiftingConditionalCiphertexts

/-! A two-outcome ciphertext (`lock`) is lifted to one for the terms of a share at a hidden position
(`exists_lift`). Its size S becomes 8a(S + G), where a bounds the number of cells, and G bounds the two garblings
used and does not depend on the given ciphertext. -/

open scoped Classical

noncomputable section

namespace Pke.Kdm.Block

open Finset

section Sizes

variable {lam s N : ℕ} {ε δ : ℝ} {D : Type} [Fintype D] {B : Block lam D s ε}

private theorem Bounded.hasCirc_place (h : Bounded B N) : HasCirc B.place (9 * N ^ 3) := by
  have cell := (HasCirc.cases (ν := Hot B.Θ) (t := 0)
    (a := fun p : (Hot B.Θ × B.Cell × (B.Cell → Key lam)) × (B.Wd → F2) => p.1.1) (IsProj.hasCirc (by fun_prop))
    fun θ => (h.hasCirc_cell θ).comp_proj IsProj.id.snd).add
    (IsProj.hasCirc (s := 0) (f := fun p => p.1.2.1) (by fun_prop))
  have key : HasCirc (fun q : ((Hot B.Θ × B.Cell × (B.Cell → Key lam)) × (B.Wd → F2)) × B.Cell => q.1.1.2.2 q.2) _ :=
    .lookup (s := 0) (t := 0) (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))
  refine (cell.share ((IsProj.hasCirc (s := 0) (f := fun q => q.2) (by fun_prop)).prodMk key)).mono ?_
  obtain ⟨⟨h2, hk, hΘ, hC, hl, -⟩, -⟩ := h
  simp only [len_fun, len_hot, len_F2, Fintype.card_fin, mul_one]
  calc _ ≤ 0 + N * (N * (N + 1) + N + 2 * N) + 0 + N + (0 + (0 + 0 + N * (N + 2 * N))) := by gcongr; exact hΘ
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_right (N * N) h2, Nat.mul_le_mul_right N h2]

private theorem Bounded.hasCirc_choice (h : Bounded B N) {A : Str} (hA : len A ≤ N) :
    HasCirc (B.choice A) (9 * N ^ 3) := by
  have lit : HasCirc (fun p : B.ChoiceIn A => p.2 (.inl (some p.1.2.2))) _ :=
    .lookup (ν := Hot B.Lt) (T := fun (p : B.ChoiceIn A) l => p.2 (.inl (some l))) (s := 0) (t := 0)
      (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))
  have share := ((IsProj.hasCirc (s := 0) (f := fun (p : B.ChoiceIn A) b u => p.2 (.inr (b, u))) (by fun_prop)).add
    (IsProj.hasCirc (s := 0) (f := fun (p : B.ChoiceIn A) b u => p.1.2.1 (b, u)) (by fun_prop))).lookup lit
  have inner : HasCirc (fun q : (B.U → F2) × (B.U → F2) => ∑ u, q.1 u * q.2 u) _ :=
    .sum univ fun u _ => IsProj.op (· * ·) (by fun_prop) (by fun_prop)
  have term := HasCirc.comp₂ (φ := fun v w => ∑ u, v u * w u) inner (h.basic_circ.comp_proj
    (f := fun p : B.ChoiceIn A => B.deal.word fun o => p.2 (.inl o)) (by unfold Deal.word; fun_prop)) share
  refine ((IsProj.hasCirc (s := 0) (f := fun p : B.ChoiceIn A => p.1.1) (by fun_prop)).lookup term).mono ?_
  have h2 := h.two_le
  have hU := h.card_U
  have hL : Fintype.card (Hot B.Lt) ≤ N := h.card_Lt
  have hL' := h.card_Lt
  simp only [len_fun, len_hot, len_F2, ZMod.card, card_univ, mul_one]
  nlinarith [Nat.mul_le_mul hL hL', Nat.mul_le_mul_right (N * N) h2, Nat.mul_le_mul_right N h2]

variable {Pt K A : Str} {σ : LockSig lam Pt K B.Labels} {W t C : ℕ}
  (G₂ : Garbling B.place s δ W) (G₁ : Garbling (B.choice A) s δ W) {pad₁ : Key lam → G₁.Pd} {padT : Key lam → σ.T}

private theorem hasCirc_liftOp (h₁ : LocalCirc pad₁ t) (hT : LocalCirc padT t) (hσ : HasCirc σ.op C) :
    HasCirc (liftOp G₂ G₁ pad₁ padT) (2 * W + len (B.Cell × Key lam) + len A + C + len σ.T * (t + 1) +
      Fintype.card B.Cell * (2 * len B.Cell + 2 * len σ.Env + 2 * len σ.T) +
      Fintype.card (F2 × B.U) * (len G₁.Pd * t)) := by
  have place : HasCirc (β := B.Cell × Key lam)
      (fun p : LiftIn σ G₂ G₁ => p.2.1.1.2 + G₂.ev (p.1.2.1, fun o => (p.1.2.2 o).1, p.2.1.1.1)) _ :=
    (IsProj.hasCirc (s := 0) (by fun_prop)).add (G₂.ev_circ.comp_proj (by fun_prop))
  have read {V : Str} {T : LiftIn σ G₂ G₁ → B.Cell → V} (h : IsProj T) :
      HasCirc (fun q : LiftIn σ G₂ G₁ × B.Cell × Key lam => T q.1 q.2.1) _ :=
    .lookup (s := 0) (t := 0) (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))
  have low := hσ.comp (place.share ((read (T := fun p => p.1.1) (by fun_prop)).prodMk
    (((read (T := fun p => p.2.1.2.2) (by fun_prop)).add (hT.hasCirc.comp_proj (f := fun q => q.2.2)
      (by fun_prop))).prodMk (IsProj.hasCirc (s := 0) (f := fun q => q.1.2.2) (by fun_prop)))))
  have pads : HasCirc (fun (q : LiftIn σ G₂ G₁ × B.Labels × (σ.X.X → Key lam)) p => pad₁ (q.2.1 p).2) _ :=
    .pi_const fun p => h₁.hasCirc.comp_proj (by fun_prop)
  have out : HasCirc (fun q : LiftIn σ G₂ G₁ × B.Labels × (σ.X.X → Key lam) =>
      evLabels G₁ pad₁ q.1.1.2.1 (fun o => (q.1.1.2.2 o).2) q.2.1 q.1.2.1.2.1.1) _ :=
    pads.share (g := fun r : (LiftIn σ G₂ G₁ × B.Labels × (σ.X.X → Key lam)) × (F2 × B.U → G₁.Pd) => G₁.ev
      (Sum.elim r.1.1.1.2.1 fun p => (r.1.2.1 p).1,
      Sum.elim (fun o => (r.1.1.1.2.2 o).2) r.2, r.1.1.2.1.2.1.1)) (G₁.ev_circ.comp_proj (by fun_prop))
  refine (low.share (((IsProj.hasCirc (s := 0) (f := fun q => q.1.2.1.2.1.2) (by fun_prop)).add out).prodMk
    (IsProj.hasCirc (s := 0) (f := fun q => q.2.2) (by fun_prop)))).mono (le_of_eq ?_)
  ring

end Sizes

/-- G is a bound for both garblings and is independent of the lower lock. -/
theorem exists_lift : ∃ c, ∀ {lam s M t : ℕ} {ε : ℝ}, Sec lam s ε M t → ∀ {D : Type} [Fintype D]
    (B : Block lam D s ε) {p a e W : ℕ}, B.Small p a e W → ∀ {Pt K : Str} (σ : LockSig lam Pt K B.Labels)
    (A : Str) {S g G : ℕ}, σ.Small S (S * t) g → len A ≤ W → (W + t + p + e * a) ^ c ≤ G → G ≤ M → S ≤ M →
    ∃ L : B.Lift σ A (G * ε), len L.Pd ≤ G ∧ L.sig.Small (8 * a * (S + G)) (8 * a * (S + G) * t) g := by
  obtain ⟨c₀, garble⟩ := garbleStatement.of_le
  refine ⟨8 * c₀ + 3, fun {lam s M t ε} hs D _ B p a e W hB Pt K σ A S g G hσ hA hG hM hS => ?_⟩
  have hN := hB.bounded (Z := W + t + p + e * a) (by omega) (hB.le_mul.trans (by omega)) (by omega)
  have hC := hB.card_cell
  have ht : t ≤ W + t + p + e * a := by omega
  replace hA : len A ≤ W + t + p + e * a := by omega
  generalize W + t + p + e * a = N at hN hG ht hA
  have ⟨h2, hk, hΘ, hC', hl, hw, hL⟩ : 2 ≤ N ∧ lam ≤ N ∧ Fintype.card B.Θ ≤ N ∧ Fintype.card B.Cell ≤ N ∧
      len B.Cell ≤ N ∧ Fintype.card B.Wd ≤ N ∧ Fintype.card B.Lt ≤ N :=
    ⟨hN.two_le, hN.key, hN.card_Θ, hN.card_cell, hN.len_cell, hN.card_Wd, hN.card_Lt⟩
  have hU : Fintype.card (F2 × B.U) ≤ N := by simpa using hN.card_U
  -- X is a bound for both garblings
  obtain ⟨X, hX⟩ : ∃ X, X = (N ^ 8) ^ c₀ := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Nat.one_le_pow _ _ (by positivity)
  have hNX : 4 * (N * X) ≤ G := by
    rw [pow_add, pow_mul, ← hX] at hG
    nlinarith [Nat.mul_le_mul_right (N * X) (Nat.mul_le_mul h2 h2)]
  have hXN : 2 * X ≤ N * X := Nat.mul_le_mul_right X h2
  have hN1 : N ≤ N * X := Nat.le_mul_of_pos_right N hX1
  have cube : 32 * N ^ 3 ≤ N ^ 8 := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 5)).trans_eq (by ring)
  have sq : N * N ≤ N ^ 3 := by nlinarith
  have lin : 2 * N ≤ N * N := Nat.mul_le_mul_right N h2
  obtain ⟨G₂⟩ := garble (X := N ^ 8) hs B.place hN.hasCirc_place (by
    have := Nat.mul_le_mul hC' hk
    simp only [len_prod (α := Hot B.Θ), len_prod (α := B.Cell), len_hot, len_fun, Fintype.card_fin, len_F2, mul_one]
    omega) (by omega)
  obtain ⟨G₁⟩ := garble (X := N ^ 8) hs (B.choice A) (hN.hasCirc_choice hA) (by
    simp only [len_prod, len_hot, len_fun, len_F2, ZMod.card, Fintype.card_sum]
    omega) (by omega)
  subst hX
  generalize (N ^ 8) ^ c₀ = X at *
  obtain ⟨pad₁, h₁, hc₁⟩ := hs.pads G₁.Pd (G₁.len_Pd.trans (by omega))
  obtain ⟨padT, hT, hcT⟩ := hs.pads σ.T (hσ.len_T.trans hS)
  have ha : 1 ≤ a := Fintype.card_pos.trans_le hC
  have hP : len (G₂.Pd × G₁.Pd) ≤ 2 * X := by
    have := G₂.len_Pd
    have := G₁.len_Pd
    rw [len_prod]; omega
  have hGa : G ≤ a * G := Nat.le_mul_of_pos_left G ha
  have hSa : S ≤ a * S := Nat.le_mul_of_pos_left S ha
  have size : 8 * a * (S + G) = 8 * (a * S) + 8 * (a * G) := by ring
  refine ⟨lift G₂ G₁ h₁ hT ?_, hP.trans (by omega), ?_, ?_, hσ.card_X.trans (by omega), hσ.len_ans.trans (by omega),
    (hasCirc_liftOp G₂ G₁ hc₁ hcT hσ.op_circ).mono ?_, hσ.card_Q⟩
  · have : ((X + Fintype.card B.Cell + (Fintype.card (F2 × B.U) + X) : ℕ) : ℝ) ≤ G := Nat.cast_le.2 (by omega)
    push_cast at this
    nlinarith [h₁.nonneg]
  · have := G₂.len_R
    have := G₁.len_R
    have := Nat.mul_le_mul hC hσ.len_T
    change len ((G₂.R × B.Cell × Key lam) × (G₁.R × A) × (B.Cell → σ.T)) ≤ _
    simp only [len_prod (α := G₂.R × B.Cell × Key lam), len_prod (α := G₂.R), len_prod (α := B.Cell),
      len_prod (α := G₁.R × A), len_prod (α := G₁.R), len_fun, Fintype.card_fin, len_F2, mul_one]
    omega
  · have := Nat.mul_le_mul hC hσ.len_Env
    have := Nat.mul_le_mul hw hP
    change len ((B.Cell → σ.Env) × (B.Wd → F2) × (B.Wd → G₂.Pd × G₁.Pd)) ≤ _
    simp only [len_prod (α := B.Cell → σ.Env), len_prod (α := B.Wd → F2), len_fun, len_F2]
    nlinarith
  · have hK : len (B.Cell × Key lam) ≤ 2 * N := by
      simp only [len_prod (α := B.Cell), len_fun, Fintype.card_fin, len_F2]
      omega
    have ht1 := hs.one_le
    calc _ ≤ 2 * X + 2 * N + N + S * t + S * (t + 1) + a * (2 * N + 2 * S + 2 * S) + N * (X * t) := by
          gcongr
          exacts [hσ.len_T, hσ.len_Env, hσ.len_T, G₁.len_Pd]
      _ ≤ (2 * X + 2 * N + N) * t + S * t + S * (t + t) + a * (G + 4 * S) * t + N * X * t := by
          have grow (b : ℕ) : b ≤ b * t := Nat.le_mul_of_pos_right b ht1
          have : a * (2 * N + 2 * S + 2 * S) ≤ a * (G + 4 * S) * t :=
            (Nat.mul_le_mul_left a (by omega)).trans (grow _)
          rw [mul_assoc N]
          exact add_le_add_left (add_le_add (add_le_add (add_le_add_left (grow _) _) (by gcongr)) this) _
      _ = (2 * X + 3 * N + N * X + 3 * S + a * G + 4 * (a * S)) * t := by ring
      _ ≤ _ := Nat.mul_le_mul_right t (by omega)

end Pke.Kdm.Block
