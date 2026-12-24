import BlockCiphers.ShortWitnesses.KeysWithoutSampler.AddingSummationStage
import BlockCiphers.ShortWitnesses.KeysWithoutSampler.LiftingConditionalCiphertexts
import BlockCiphers.ShortWitnesses.KeysWithoutSampler.SizeOfLastStageWithHeaders

/-! Given garbling, pseudorandom pads and a block of shares for each stage, there is a summation scheme (`Release`)
with explicit bounds on its size, error and queries (`releaseH`). The proof is an induction on the number of stages,
with one size bound for all garbled circuits (`stagesH`). -/

open scoped Classical

noncomputable section
namespace Pke.Kdm

open Finset

variable {lam s M t e W : ℕ} {ε : ℝ} {cap a : ℕ → ℕ}

/-- How many calls there are after the stages r, …, r + k. -/
def callsH (e : ℕ) (cap a : ℕ → ℕ) (k r : ℕ) : ℕ := (∏ j ∈ range (k + 1), 16 * e * a (r + j)) * cap (r + k + 1)

theorem callsH_succ (k r : ℕ) : callsH e cap a (k + 1) r = 16 * e * a r * callsH e cap a k (r + 1) := by
  rw [callsH, callsH, prod_range_succ' _ (k + 1)]
  simp only [add_zero, add_assoc, add_comm 1]
  ring

/-- If a stage has at least one bit, then it and every later stage have cells and positions. -/
theorem pos_of_blocksH (blocks : ∀ r (D : Type) [Fintype D] [Nonempty D], Fintype.card D ≤ cap r →
      ∃ B : Block lam D s ε, B.Small (cap (r + 1)) (a r) e W) {r : ℕ} (h : 1 ≤ cap r) (j : ℕ) :
    2 ≤ a (r + j) ∧ 1 ≤ cap (r + j + 1) := by
  have step (r : ℕ) (h : 1 ≤ cap r) : 2 ≤ a r ∧ 1 ≤ cap (r + 1) := by
    obtain ⟨B, hB⟩ := blocks r Unit (Fintype.card_unit_le h)
    exact ⟨hB.two_le, hB.one_le⟩
  induction j with
  | zero => exact step r h
  | succ j ih => exact step _ ih.2

/-- A single bound G works for every garbling. -/
theorem stagesH (hg : GarbleStatementH) : ∃ c, ∀ {lam s M t e W G : ℕ} {ε : ℝ} {cap a : ℕ → ℕ}, SecH lam s ε M t → 2 ≤ e →
    (∀ r (D : Type) [Fintype D] [Nonempty D], Fintype.card D ≤ cap r →
      ∃ B : Block lam D s ε, B.Small (cap (r + 1)) (a r) e W) →
    ∀ k r (D : Type) [Fintype D] [Nonempty D], Fintype.card D ≤ cap r →
      (∀ j ≤ k, (W + t + cap (r + j + 1) + e * a (r + j)) ^ c ≤ G) → ∃ A : Str, len A ≤ W ∧
      ∀ {Pt K : Str} (σ : LockSig lam Pt K A) (S g N : ℕ), σ.Small S (S * t) g →
        N = callsH e cap a k r * ((S + G) * G * t) → N ≤ M → ∃ R : Release σ D s (N * ε),
          Fintype.card R.Call ≤ callsH e cap a k r ∧ R.Small N (e ^ k * cap (r + k + 1) * g) := by
  obtain ⟨c₁, lift⟩ := Block.exists_liftH hg
  obtain ⟨c₂, top⟩ := Block.exists_topH hg
  refine ⟨c₁ + c₂ + 4, fun {lam s M t e W G ε cap a} sec he blocks k => ?_⟩
  have ht := sec.one_le
  have hl := sec.two_le
  -- consequences of the bound G for a single stage
  have bound {D : Type} [Fintype D] {B : Block lam D s ε} {p a : ℕ} (h : B.Small p a e W)
      (hG : (W + t + p + e * a) ^ (c₁ + c₂ + 4) ≤ G) : (W + t + p + e * a) ^ c₁ ≤ G ∧ (W + t + p + e * a) ^ c₂ ≤ G ∧
      (e + 1) * (2 * W + 40 * lam + 10) ≤ G ∧ e + 5 ≤ G ∧ lam ≤ G := by
    have hW : 2 * (e + 1) * 1 * (lam + 1) ≤ W := le_trans (by gcongr; omega) h.len_share
    have hp := h.one_le
    have hb : W ≤ W + t + p + e * a := by omega
    have h4 : W ^ 4 ≤ G := ((Nat.pow_le_pow_left hb 4).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans hG
    have h1 : e + 1 ≤ W := by nlinarith
    have h2 : 6 * (lam + 1) ≤ W := by nlinarith
    have h3 : (e + 1) * (2 * W + 40 * lam + 10) ≤ W ^ 4 :=
      calc _ ≤ W * (W * (18 * 1)) := by gcongr; omega
        _ ≤ W * (W * (W * W)) := by gcongr <;> omega
        _ = W ^ 4 := by ring
    refine ⟨(Nat.pow_le_pow_right (by omega) (by omega)).trans hG,
      (Nat.pow_le_pow_right (by omega) (by omega)).trans hG, h3.trans h4, ?_, ?_⟩ <;> nlinarith [h3.trans h4]
  induction k with
  | zero =>
    intro r D _ _ hD hG
    obtain ⟨B, hB⟩ := blocks r D hD
    obtain ⟨-, g₂, -, hG1, -⟩ := bound hB (hG 0 le_rfl)
    have hp := hB.one_le
    have ha := hB.two_le
    refine ⟨.of B.Share, hB.len_Share, fun σ S g N hσ hN hM => ?_⟩
    have hc : callsH e cap a 0 r = 16 * e * a r * cap (r + 1) := by simp [callsH]
    have big : 8 * cap (r + 1) * a r * (S + G) * t ≤ N :=
      calc _ = 8 * 1 * a r * cap (r + 1) * ((S + G) * 1 * t) := by ring
        _ ≤ _ := by rw [hN, hc]; gcongr <;> omega
    have low : S + G ≤ N := le_trans (by
      calc S + G = 1 * 1 * 1 * (S + G) * 1 := by ring
        _ ≤ _ := by gcongr <;> omega) big
    obtain ⟨R, hC, hR⟩ := top sec B hB σ hσ g₂ (by omega) (by omega)
    refine ⟨R.weaken (by gcongr; exacts [sec.nonneg, by omega]), hC.trans ?_, (hR.mono big (by simp)).weaken _⟩
    calc _ = 1 * 1 * a r * cap (r + 1) := by ring
      _ ≤ _ := by rw [hc]; gcongr <;> omega
  | succ k ih =>
    intro r D _ _ hD hG
    obtain ⟨B, hB⟩ := blocks r D hD
    obtain ⟨g₁, -, g₃, hG1, hG2⟩ := bound hB (hG 0 (Nat.zero_le _))
    have hp := hB.one_le
    have ha := hB.two_le
    obtain ⟨A, hA, later⟩ := ih (r + 1) B.Θ hB.card_Θ fun j hj => by
      simpa only [add_assoc, add_comm 1] using hG (j + 1) (by omega)
    refine ⟨B.Labels, hB.len_Labels, fun σ S g N hσ hN hM => ?_⟩
    obtain ⟨C, hC⟩ : ∃ C, C = callsH e cap a k (r + 1) := ⟨_, rfl⟩
    rw [callsH_succ, ← hC] at hN ⊢
    have hC1 : 1 ≤ C := hC ▸ Nat.mul_pos (prod_pos fun j _ => by
      have := (pos_of_blocksH blocks hp j).1
      positivity) (pos_of_blocksH blocks hp k).2
    obtain ⟨X, hX⟩ : ∃ X, X = e * a r * C * ((S + G) * G * t) := ⟨_, rfl⟩
    have hNX : N = 16 * X := by rw [hN, hX]; ring
    have low : S + G ≤ X :=
      calc S + G = 1 * 1 * 1 * ((S + G) * 1 * 1) := by ring
        _ ≤ _ := by rw [hX]; gcongr <;> omega
    obtain ⟨L, hPd, hL⟩ := lift sec B hB σ A hσ hA g₁ (by omega) (by omega)
    have child : e * (C * ((8 * a r * (S + G) + G) * G * t)) ≤ 9 * X :=
      calc _ ≤ e * (C * ((8 * a r * (S + G) + a r * (S + G)) * G * t)) := by gcongr; nlinarith
        _ = _ := by rw [hX]; ring
    obtain ⟨R, hRC, hR⟩ := later L.sig _ g (C * ((8 * a r * (S + G) + G) * G * t)) hL (by rw [hC]) (by
      have := Nat.le_mul_of_pos_left (C * ((8 * a r * (S + G) + G) * G * t)) (show 0 < e by omega)
      omega)
    replace hRC := hRC.trans hC.ge
    have pads : (e + 1) * (lam + e * C * G) * t ≤ 2 * X :=
      calc _ ≤ G * (e * 1 * C * G + e * C * G) * t := by
            gcongr
            · omega
            · calc lam = 1 * 1 * 1 * lam := by ring
                _ ≤ _ := by gcongr; omega
        _ = 2 * (e * 1 * C * (G * G * t)) := by ring
        _ ≤ _ := by rw [hX]; gcongr <;> omega
    have few : e * a r * C ≤ X ∧ e * (C * G) ≤ X := by
      constructor
      · calc _ = e * a r * C * (1 * 1 * 1) := by ring
          _ ≤ _ := by rw [hX]; gcongr <;> omega
      · calc _ = e * 1 * C * (1 * G * 1) := by ring
          _ ≤ _ := by rw [hX]; gcongr <;> omega
    obtain ⟨_, _, _, _, pad, hpad, hc⟩ := sec.pads (L.Pad R) ((L.len_pad R hB hRC hPd).trans (by
      have : 1 * (lam + e * C * G) * 1 ≤ (e + 1) * (lam + e * C * G) * t := by gcongr; omega
      omega))
    obtain ⟨h1, h2⟩ := L.small_releaseH R hpad hc hB hR hRC hPd g₃
    refine ⟨(L.releaseH R hpad).weaken ?_, h1.trans (by rw [mul_assoc 16, mul_assoc 16]; omega), ?_⟩
    · have hw : Fintype.card B.Wd + 4 + Fintype.card (B.Lt × B.En) * (Fintype.card R.Call * G +
          C * ((8 * a r * (S + G) + G) * G * t)) ≤ N := by
        calc _ ≤ e + 5 + e * (C * G + C * ((8 * a r * (S + G) + G) * G * t)) := by
              rw [Fintype.card_option, Fintype.card_prod]
              gcongr ?_ + ?_ * (?_ * _ + _)
              exacts [Nat.add_le_add_right (Nat.add_le_add_right hB.card_Lt 1) 4, hB.card_enc]
          _ ≤ N := by rw [mul_add]; omega
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hw) sec.nonneg)
      push_cast
      ring
    · exact (h2.mono (by omega) (le_of_eq (by rw [show r + 1 + k + 1 = r + (k + 1) + 1 by omega]; ring))).weaken _

theorem releaseH (hg : GarbleStatementH) : ReleaseStatementH := by
  obtain ⟨c, stages⟩ := stagesH hg
  refine ⟨4 * c + 6, fun {lam s M t e W ε} cap a sec he blocks k r D _ _ hD => ?_⟩
  have ht := sec.one_le
  have pos := pos_of_blocksH blocks (Fintype.card_pos.trans_le hD)
  have four (j : ℕ) : 4 ≤ e * a (r + j) := Nat.mul_le_mul he (pos j).1
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ j ∈ range (k + 1), e * a (r + j) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ j ∈ range (k + 1), cap (r + j + 1) := ⟨_, rfl⟩
  have leP (j : ℕ) (hj : j ≤ k) : e * a (r + j) ≤ P := hP ▸ single_le_prod (f := fun j => e * a (r + j))
    (fun j _ => le_trans (by decide) (four j)) (mem_range.2 (by omega))
  have leQ (j : ℕ) (hj : j ≤ k) : cap (r + j + 1) ≤ Q := hQ ▸ single_le_sum (f := fun j => cap (r + j + 1))
    (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
  have hP4 : 4 ≤ P := (four 0).trans (leP 0 (Nat.zero_le _))
  have hQ1 : 1 ≤ Q := (pos 0).2.trans (leQ 0 (Nat.zero_le _))
  obtain ⟨A, hA, h⟩ := stages (G := ((W + t) * P * Q) ^ (2 * c)) sec he blocks k r D hD fun j hj => by
    rw [pow_mul]
    gcongr
    have h1 : W + t ≤ (W + t) * P * Q := by simpa using Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega : 1 ≤ P)) hQ1
    have h2 : P * Q ≤ (W + t) * P * Q := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    have := leP j hj
    have := leQ j hj
    have h3 : P ≤ P * Q := Nat.le_mul_of_pos_right _ hQ1
    have h4 : Q ≤ P * Q := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith
  refine ⟨A, hA, fun σ S g N hσ hN hM => ?_⟩
  rw [← hP, ← hQ] at hN
  obtain ⟨b, hb⟩ : ∃ b, b = (S + W + t) * P * Q := ⟨_, rfl⟩
  have h1 : S + W + t ≤ b := by simpa [hb] using Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega : 1 ≤ P)) hQ1
  have h2 : P * Q ≤ b := by rw [hb, mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h4 : 4 ≤ b := (hP4.trans (Nat.le_mul_of_pos_right _ hQ1)).trans h2
  have hG : ((W + t) * P * Q) ^ (2 * c) ≤ b ^ (2 * c) := by rw [hb]; gcongr; omega
  have hcallsH : callsH e cap a k r ≤ b ^ 3 :=
    calc _ ≤ (∏ j ∈ range (k + 1), (e * a (r + j)) ^ 3) * Q ^ 3 := by
          refine Nat.mul_le_mul (prod_le_prod fun j _ => ?_) ((leQ k le_rfl).trans (Nat.le_self_pow (by decide) _))
          nlinarith [Nat.mul_le_mul (four j) (four j), four j]
      _ = (P * Q) ^ 3 := by rw [prod_pow, ← hP, mul_pow]
      _ ≤ _ := by gcongr
  have le : callsH e cap a k r * ((S + ((W + t) * P * Q) ^ (2 * c)) * ((W + t) * P * Q) ^ (2 * c) * t) ≤ N :=
    calc _ ≤ b ^ 3 * ((b ^ 2 * b ^ (2 * c)) * b ^ (2 * c) * b) := by
          gcongr
          · have := Nat.one_le_pow (2 * c) b (by omega)
            nlinarith [Nat.mul_le_mul (show S ≤ b by omega) this]
          · omega
      _ = N := by rw [hN, ← hb]; ring
  obtain ⟨R, -, hR⟩ := h σ S g _ (hσ.mono le_rfl (Nat.le_mul_of_pos_right _ ht) le_rfl) rfl (le.trans hM)
  exact ⟨R.weaken (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) sec.nonneg), (hR.mono le le_rfl).weaken _⟩

end Pke.Kdm
