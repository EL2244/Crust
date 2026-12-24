import CommitFirst.EarlyListBound
import CommitFirst.RoundRowCertificates

/-! The early list at a certified shape, and its numbers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial Finset Module
namespace CommitFirst
open SampledLists PinProtocolCounts PinRoundKnowledge Pt Fold SampledLists.BuiltInstances
open ByteVerifier (Sh clog)
open UniformProbability (Pr)
/-- at most L tables fit A columns; reading the first query round at A + 12 leaves u bits -/
def ByteVerifier.Sh.eb (s : Sh) (A L u : ℕ) : Prop := let D := 4 * s.mu * s.J + 6
  s.a ≤ A ∧ s.n1 * A + (L + 1) * (s.n1 * D) < s.n1 * D + (L + 1) * A ^ 2 ∧ s.n1 * D ≤ A ^ 2 ∧ (A + 11) ^ s.q * 2 ^ u ≤ 2 ^ s.gq * (2 ^ (s.d + clog s.mt)) ^ s.q
theorem eb_rows : ByteVerifier.fMid.eb 354000 256 83 ∧ ByteVerifier.fFast.eb 170000 256 81 ∧ ByteVerifier.fShort.eb 461000 256 84 := by
  unfold ByteVerifier.Sh.eb; decide +kernel
/-- Cert with its t shown -/
def ByteVerifier.Sh.CertT (s : Sh) (t : ℕ) : Prop := ∃ l0 l1 l2, s.ok l0 l1 l2 t ∧
  CertI s.n1 (s.Kmid + 1) s.a 32 4 1 ((s.RD + 3) / 4) l0 l1 4 3 s.p (2 ^ 128 - 2 ^ 64) ∧
  CertI s.n2 (4 * s.G2) s.a2 32 4 2 s.gT s.lam l2 4 2 s.pL (2 ^ 128 - 2 ^ 64)
theorem cert12 : ByteVerifier.fMid.CertT 12 ∧ ByteVerifier.fFast.CertT 12 ∧ ByteVerifier.fShort.CertT 12 := ⟨⟨_, _, _, ByteVerifier.fMid_ok, MidRowsLower.row, MidRowsUpper.row⟩,
  ⟨_, _, _, ByteVerifier.fFast_ok, FastRowsLower.row, FastRowsUpper.row⟩, _, _, _, ByteVerifier.fShort_ok, ShortRowsLower.row, ShortRowsUpper.row⟩
variable {F K U X S0 : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra (ZMod 2) F]
  [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K] [Fintype U] [DecidableEq U] {s : Sh} (E : Env F K U s)
  {front : X → Pt S0} {ck : S0 → Prop} {val : S0 → K} {W : S0 → Pl (Fin s.RD) s.mu s.J → U → K} {A L u : ℕ} (h : s.eb A L u)
theorem Env.oks' {t} (H : s.CertT t) : ∃ εp εg La kl La2 k2, (E.t3 front ck val W).OK1 3 t εp εg La kl ∧
    (E.t3 front ck val W).OKLabels s.eps 2 2 La2 k2 ∧
    Fintype.card K * εp + (Fintype.card K * La) ^ 2 / 2 * kl ≤ s.eps.e0 ∧
    (finrank F K + E.L1.dz (4 * s.mu * s.J) 3) / Fintype.card K + εg ≤ s.eps.ez := by
  obtain ⟨l0, l1, l2, ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3, c4⟩, d1, d2⟩, C1, C2⟩ := H
  have cK := cardK E.hF E.hK
  have cq : (Fintype.card K : ℚ) = 2 ^ 128 := by rw [cK]; norm_num
  have g : ∀ ζ, ζ ∈ Aset K → Gen F ζ (finrank F K) := fun ζ h => by rw [E.hK]; exact A_gen E.hF E.hK h
  have kp : (E.t3 front ck val W).κp = s.Kmid := by rw [T3.κp, E.hK]; rfl
  have u0 : E.L2.B.es 0 ≠ 0 := fun e => by simpa [e] using E.L2.B.dual 0 0
  have hk := E.hK
  have m1 : 0 < s.mu := Nat.two_pow_pos _
  have m2 : 0 < s.M2 := Nat.two_pow_pos _
  have m3 : 0 < s.G2 := Nat.mul_pos m2 a2
  refine ⟨1 / 2 ^ l0, 1 / 2 ^ l1 + Sh.w0 s.n1 1 t, Sh.laN s.n1 s.Kmid s.a 3 t,
    Sh.kl (s.Kmid + 4 * s.mu + 6) ((s.RD + 3) / 4) s.p, Sh.laN s.n2 (4 * s.G2 - 1) s.a2 2 2,
    Sh.kl (4 * s.G2 - 1 + 4) s.gE s.pE, ⟨by omega, g, fun ω h j => g _ (h j), by omega, u0, fun v => ?p, fun v => ?c,
      ?_, by rw [kp]; exact a4, by unfold Sh.w0; positivity⟩,
    ⟨by omega, g, fun ω h j => g _ (h j), fun ω h j => g _ (h j), g _ E.h2.1, by omega, u0, fun v => ?_,
      fun v => ?d, ?e, fun om => ?_, E.r4.inj, fun ω j i => ?_, b2, by rw [cq]; exact c1, by rw [cq]; exact c2,
      by rw [cq]; exact c3, ?_, ?_, ?_⟩, by rw [cq]; exact b1, ?_⟩
  case p => rw [kp]; exact pin_raw E.L2.B.e Fin.val_injective (fun i => by omega) E.hF hk C1 (by omega) a3 le_rfl _ v
  case c => rw [kp]; exact cntN a4 a3 _ v
  case d => exact cntN (κ := 4 * s.G2 - 1) (a := s.a2) (by omega) le_rfl _ v
  case e => exact kill_raw E.L2.B.e Fin.val_injective (w := s.gE) (fun i => by unfold Sh.gE; omega) cK (4 * s.G2 - 1 + 4)
  · rw [kp, hk]; exact kill_raw E.L2.B.e Fin.val_injective (fun i => by omega) cK _
  · have : s.eps.eL = 1 / 2 ^ s.lam := by simp [Sh.eps, Sh.lab]
    rw [this]
    refine pin_raw E.L2.B.e ?_ ?_ E.hF hk C2 (by omega) le_rfl b4 _ v
    · rintro (i | i) (j | j) e <;> simp only [Sum.elim_inl, Sum.elim_inr, Sh.gE] at e
      · exact congrArg _ (Fin.ext e)
      · omega
      · omega
      · exact congrArg _ (Fin.ext (by omega))
    · rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, Sh.gT, Sh.gE] <;> omega
  · rw [kp, show (E.t3 front ck val W).dG om = _ from LinearMap.sum_apply _ _ _]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun e he =>
      (degree_smul_le _ _).trans_lt ?_)
    rw [XX_degree]; exact_mod_cast mem_range.1 he
  · simp only [Env.t3, E.r4.num, i.2.trans_le E.hr.1, ite_true, raw]
  · rw [Fintype.card_fin]; push_cast; exact d1
  · rw [cq]
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) c4
    have : (4 * s.G2 - 1) / s.M2 < 4 * s.J2 := Nat.div_lt_of_lt_mul (by
      have := Nat.mul_pos m2 a2; rw [Sh.G2, mul_left_comm]; rw [mul_left_comm s.M2]; omega)
    have : E.L2.dz (4 * s.G2 - 1) 2 ≤ 8 * s.J2 := by rw [Lv.dz, E.h2.2.1, E.h2.2.2]; omega
    exact_mod_cast this
  · rw [Fintype.card_fin]; push_cast; exact d2
  · rw [cq, hk, Lv.dz, E.h1.2.1, E.h1.2.2, mul_right_comm, Nat.mul_div_cancel _ m1,
      show max (8 * s.J - 1) ((3 + 1) * s.J - 1 + 4 * s.J) + 3 = 8 * s.J + 2 by omega]
    refine le_trans (le_of_eq ?_) b3
    push_cast; ring

include h
theorem Env.list (v : Fin s.n1 → Fin s.RD → F) (T : Finset (PG F (Fin s.RD)))
    (k : ∀ π ∈ T, Early (fun i : Fin s.n1 => E.om i) v (4 * s.mu * s.J) 3 A π) : T.card ≤ L := by
  by_contra! n
  have := johnson (fun i j e => Fin.ext (E.o1.2 i.2 j.2 e)) v T k (card_pos.1 (by omega))
  have a := (Nat.cast_lt (α := ℚ)).2 h.2.1
  have b := (Nat.cast_le (α := ℚ)).2 h.2.2.1
  have c : (L + 1 : ℚ) ≤ T.card := by exact_mod_cast n
  rw [Fintype.card_fin] at this
  push_cast at this a b
  nlinarith [mul_le_mul_of_nonneg_right c (sub_nonneg.2 b)]
theorem Env.early (H : s.CertT 12) (Wit : X → (Pl (Fin s.RD) s.mu s.J → K) → Prop)
    (hf : ∀ st om, Holds (fun o => ¬ Wit st om → ck o → val o ≠ E.L1.tv (W o) om) (front st)) : let P := E.t3 front ck val W
    ∃ (bad : _ → _ → Prop) (badE : _ → _ → Prop), (∀ tb, Pr (bad tb) ≤ s.eps.e0) ∧ (∀ m, Pr (badE m) ≤ s.eps.eE) ∧ ∀ tb ω mE ωE yE,
      P.P1.ok ω → P.PE.ok ωE → ¬ bad tb ω → ¬ badE mE ωE → ∃ om, ∀ st, Holds id (P.mid { s.eps with eQ := 2 ^ s.gq / 2 ^ u } (fun g a got => g → a →
        got fun w => (w = om ∧ Wit st w) ∧ ∃ π, Early P.p1.x tb.1 P.κ 3 A π ∧ w = P.L1.arr π) st tb ω mE ωE yE) := by
  obtain ⟨_, _, _, _, _, _, O1, O2, e0, ez⟩ := E.oks' (front := front) (ck := ck) (val := val) (W := W) H
  have q : (((A + 12 - 1 : ℕ) : ℚ) / Fintype.card (Fin (2 ^ (s.d + clog s.mt)))) ^ s.q ≤ 2 ^ s.gq / 2 ^ u := by
    rw [div_pow, div_le_div_iff₀ (by rw [Fintype.card_fin]; positivity) (by positivity), Fintype.card_fin]
    exact_mod_cast h.2.2.2
  refine T3.early (ε := { s.eps with eQ := 2 ^ s.gq / 2 ^ u }) { O2 with eQ := le_trans ?_ q } O1
    (by rw [E.hK]; exact A_gen E.hF E.hK E.h1.1) e0 ez Wit hf (h.1.trans (Nat.le_add_right ..)) q
  have : s.a - 1 ≤ A + 12 - 1 := by have := h.1; omega
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (Nat.cast_le.2 this) (by positivity)) _
end CommitFirst
#print axioms CommitFirst.eb_rows
#print axioms CommitFirst.Env.list
#print axioms CommitFirst.Env.early
