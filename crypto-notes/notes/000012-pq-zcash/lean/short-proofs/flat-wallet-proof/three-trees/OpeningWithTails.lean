import CommitFirst.CertifiedShapeInstance
/-! The three-tree protocol with the merged residue, for a first table whose rows have tails: k - 1 = 4κJ + 4⌈q/4⌉.
The tree, and the fields of a shape, are those of the commit-first development. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial Finset Module
namespace ThreeTrees
open CommitFirst SampledLists PinProtocolCounts PinRoundKnowledge Pt Fold SampledLists.BuiltInstances
open ByteVerifier (Sh clog)
variable {F K U X S0 : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra (ZMod 2) F]
  [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K] [Fintype U] [DecidableEq U]

lemma certI_width {n k a L D η w w' l0 l1 D' s0 p N0 : ℕ} (h : w' ≤ w) (H : CertI n k a L D η w l0 l1 D' s0 p N0) :
    CertI n k a L D η w' l0 l1 D' s0 p N0 := fun F ι R K _ _ _ _ _ _ _ _ e be A a1 a2 a3 a4 =>
  H F ι R K e be A a1 a2 a3 fun i => (a4 i).trans_le h

section
variable (s : Sh)
def tails : ℕ := 4 * ((s.q + 3) / 4)
/-- k₊ - 1 -/
def kp : ℕ := s.Kmid + tails s
/-- rows of part B, and the width of the second table -/
def rowsB : ℕ := (kp s / 4 + s.G2 - 1) / s.G2
def width2 : ℕ := s.gE + (rowsB s + 3) / 4
/-- the errors of the rounds, given Theorem 1 with errors 2^(-l0), 2^(-l1) for the first table and 2^(-lam), 2^(-l2)
for the second; t bounds norm plus misses -/
def Bounds (l0 l1 l2 t : ℕ) : Prop :=
  (1 ≤ s.J ∧ 1 ≤ s.J2 ∧ 3 ≤ t ∧ kp s + 3 + t < s.a ∧ 4 * s.G2 + 4 ≤ s.a2 ∧ tails s < s.mu) ∧
  (2 ^ 128 * (1 / 2 ^ l0) + (2 ^ 128 * (Sh.laN s.n1 (kp s) s.a 3 t : ℚ)) ^ 2 / 2 *
    Sh.kl (kp s + 4 * s.mu + 6) ((s.RD + 3) / 4) s.p ≤ s.eps.e0 ∧
  (Sh.laN s.n2 (4 * s.G2 - 1) s.a2 2 2 : ℚ) ^ 2 / 2 * Sh.kl (4 * s.G2 - 1 + 4) s.gE s.pE ≤ s.eps.eE ∧
  (8 * s.J + 6) / 2 ^ 128 + (1 / 2 ^ l1 + Sh.w0 s.n1 1 t) ≤ s.eps.ez ∧ 1 / 2 ^ l2 + Sh.w0 s.n2 2 2 ≤ s.eps.eg2) ∧
  (1 / 2 ^ 128 ≤ s.eps.e1 ∧ 6 / 2 ^ 128 ≤ s.eps.e6 ∧ s.q / 2 ^ 128 ≤ s.eps.em ∧ (8 * s.J2) / 2 ^ 128 ≤ s.eps.ez2) ∧
  (((s.a - 1 : ℕ) : ℚ) / 2 ^ (s.d + clog s.mt)) ^ s.q ≤ s.eps.eQ ∧
  (((s.a2 - 1 : ℕ) : ℚ) / 2 ^ (s.d2 + clog s.mt2)) ^ s.q2 ≤ s.eps.eQ2
instance (a b c d) : Decidable (Bounds s a b c d) := by unfold Bounds; infer_instance
def Certified : Prop := ∃ l0 l1 l2 t, Bounds s l0 l1 l2 t ∧
  CertI s.n1 (kp s + 1) s.a 32 4 1 ((s.RD + 3) / 4) l0 l1 4 3 s.p (2 ^ 128 - 2 ^ 64) ∧
  CertI s.n2 (4 * s.G2) s.a2 32 4 2 (width2 s) s.lam l2 4 2 s.pL (2 ^ 128 - 2 ^ 64)
end

variable {s : Sh} (E : Env F K U s)
/-- front: the rounds before the S rounds; ck: they refused no challenge; val, W: the claim that they leave -/
noncomputable def t3 (front : X → Pt S0) (ck : S0 → Prop) (val : S0 → K)
    (W : S0 → Pl (Fin s.RD) s.mu s.J → U → K) :
    T3 (ZMod 2) F K U (Fin 4) (Fin s.RD) (Fin s.rE) (Fin (rowsB s)) (Fin s.p) (Fin s.pE) (Fin s.pL) (Fin s.p → K × K)
      (Fin s.pE → K × K) (Fin s.pL → K × K) (Fin s.n1) (Fin s.n2) (Fin (2 ^ (s.d + clog s.mt)))
      (Fin (2 ^ (s.d2 + clog s.mt2))) X S0 s.mu s.J 7 s.M2 s.J2 2 s.nh where
  L1 := E.L1
  L2 := E.L2
  P1 := raw s.p E.L2.B.e (·.1)
  PE := raw s.pE E.L2.B.e (·.1)
  PL := raw s.pL E.L2.B.e (Sum.elim (·.1) (·.1 + 4 * s.gE))
  p1 := upos E.om _ E.o1.1 E.o1.2
  p2 := upos E.om _ E.o2.1 E.o2.2
  front := front
  ck := ck
  val := val
  W := W
  Zs := (· ∈ Aset K)
  u0 := E.L2.B.es 0
  dy := LinearMap.pi fun j => nth F id j
  dG := ∑ e ∈ range (kp s), (E.L2.B.e.coord ⟨e % 4, by omega⟩ ∘ₗ nth F .inr (e / 4)).smulRight (XX F e)
  r4 := E.r4.dig
  φx ω j u := if num4 u < s.nr then pk4 E.L2.B.e (ω j).2 (num4 u) else 0
  κ := 4 * s.mu * s.J + tails s
  a := s.a
  q := s.q
  κ2 := 4 * s.G2 - 1
  a2 := s.a2
  q2 := s.q2
  η := 2

variable (H : Certified s) {front : X → Pt S0} {ck : S0 → Prop} {val : S0 → K} {W : S0 → Pl (Fin s.RD) s.mu s.J → U → K}
include H in
theorem oks : ∃ t εp εg La kl La2 k2, (t3 E front ck val W).OK1 3 t εp εg La kl ∧
    (t3 E front ck val W).OKLabels s.eps 2 2 La2 k2 ∧
    Fintype.card K * εp + (Fintype.card K * La) ^ 2 / 2 * kl ≤ s.eps.e0 ∧
    (finrank F K + E.L1.dz (4 * s.mu * s.J + tails s) 3) / Fintype.card K + εg ≤ s.eps.ez := by
  obtain ⟨l0, l1, l2, t, ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3, c4⟩, d1, d2⟩, C1, C2⟩ := H
  have cK := cardK E.hF E.hK
  have cq : (Fintype.card K : ℚ) = 2 ^ 128 := by rw [cK]; norm_num
  have g : ∀ ζ, ζ ∈ Aset K → Gen F ζ (finrank F K) := fun ζ h => by rw [E.hK]; exact A_gen E.hF E.hK h
  have e : (t3 E front ck val W).κp = kp s := by rw [T3.κp, E.hK]; exact Nat.add_right_comm _ _ _
  have u0 : E.L2.B.es 0 ≠ 0 := fun e => by simpa [e] using E.L2.B.dual 0 0
  have hk := E.hK
  have m1 : 0 < s.mu := Nat.two_pow_pos _
  have m2 : 0 < s.M2 := Nat.two_pow_pos _
  have m3 : 0 < s.G2 := Nat.mul_pos m2 a2
  refine ⟨t, 1 / 2 ^ l0, 1 / 2 ^ l1 + Sh.w0 s.n1 1 t, Sh.laN s.n1 (kp s) s.a 3 t,
    Sh.kl (kp s + 4 * s.mu + 6) ((s.RD + 3) / 4) s.p, Sh.laN s.n2 (4 * s.G2 - 1) s.a2 2 2,
    Sh.kl (4 * s.G2 - 1 + 4) s.gE s.pE, ⟨by omega, g, fun ω h j => g _ (h j), by omega, u0, fun v => ?p, fun v => ?c,
      ?_, by rw [e]; exact a4, by unfold Sh.w0; positivity⟩,
    ⟨by omega, g, fun ω h j => g _ (h j), fun ω h j => g _ (h j), g _ E.h2.1, by omega, u0, fun v => ?_,
      fun v => ?d, ?e, fun om => ?_, E.r4.inj, fun ω j i => ?_, b2, by rw [cq]; exact c1, by rw [cq]; exact c2,
      by rw [cq]; exact c3, ?_, ?_, ?_⟩, by rw [cq]; exact b1, ?_⟩
  case p => rw [e]; exact pin_raw E.L2.B.e Fin.val_injective (fun i => by omega) E.hF hk C1 (by omega) a3 le_rfl _ v
  case c => rw [e]; exact cntN a4 a3 _ v
  case d => exact cntN (κ := 4 * s.G2 - 1) (a := s.a2) (by omega) le_rfl _ v
  case e => exact kill_raw E.L2.B.e Fin.val_injective (w := s.gE) (fun i => by unfold Sh.gE; omega) cK (4 * s.G2 - 1 + 4)
  · rw [e, hk]; exact kill_raw E.L2.B.e Fin.val_injective (fun i => by omega) cK _
  · have : s.eps.eL = 1 / 2 ^ s.lam := by simp [Sh.eps, Sh.lab]
    rw [this]
    refine pin_raw E.L2.B.e ?_ ?_ E.hF hk C2 (by omega) le_rfl b4 _ v
    · rintro (i | i) (j | j) e <;> simp only [Sum.elim_inl, Sum.elim_inr, Sh.gE] at e
      · exact congrArg _ (Fin.ext e)
      · omega
      · omega
      · exact congrArg _ (Fin.ext (by omega))
    · rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, width2, Sh.gE] <;> omega
  · rw [e, show (t3 E front ck val W).dG om = _ from LinearMap.sum_apply _ _ _]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun e he =>
      (degree_smul_le _ _).trans_lt ?_)
    rw [XX_degree]; exact_mod_cast mem_range.1 he
  · simp only [t3, E.r4.num, i.2.trans_le E.hr.1, ite_true, raw]
  · rw [Fintype.card_fin]; push_cast; exact d1
  · rw [cq]
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) c4
    have : (4 * s.G2 - 1) / s.M2 < 4 * s.J2 := Nat.div_lt_of_lt_mul (by
      have := Nat.mul_pos m2 a2; rw [Sh.G2, mul_left_comm]; rw [mul_left_comm s.M2]; omega)
    have : E.L2.dz (4 * s.G2 - 1) 2 ≤ 8 * s.J2 := by rw [Lv.dz, E.h2.2.1, E.h2.2.2]; omega
    exact_mod_cast this
  · rw [Fintype.card_fin]; push_cast; exact d2
  · rw [cq, hk, Lv.dz, E.h1.2.1, E.h1.2.2, mul_right_comm, add_comm (4 * s.J * s.mu), Nat.add_mul_div_right _ _ m1,
      Nat.div_eq_of_lt a6, show max (8 * s.J - 1) ((3 + 1) * s.J - 1 + (0 + 4 * s.J)) + 3 = 8 * s.J + 2 by omega]
    refine le_trans (le_of_eq ?_) b3
    push_cast; ring

include H in
theorem opening_sound (Wit : X → (Pl (Fin s.RD) s.mu s.J → K) → Prop)
    (hf : ∀ st om, Holds (fun o => ¬ Wit st om → ck o → val o ≠ E.L1.tv (W o) om) (front st)) :
    Holds id ((t3 E front ck val W).tree s.eps fun st g a got => g → a → got (Wit st)) := by
  obtain ⟨t, εp, εg, La, kl, La2, k2, O1, O2, e0, ez⟩ := oks E H (front := front) (ck := ck) (val := val) (W := W)
  exact T3.tree_rbr_knowledge O2 O1 (by rw [E.hK]; exact A_gen E.hF E.hK E.h1.1) e0 ez Wit hf
end ThreeTrees
