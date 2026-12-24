import MaskedHiding.QuantumReductionLaw
/-! Seeded leaves: lifting true-coin bounds with backward queries. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding

variable {B Rq' NS NF Wd' Dg Tag Rd Un : Type} [Fintype B] [Finite NS] [Finite NF] [Finite Wd']
  [Nonempty Wd'] [Finite Dg] [Finite Tag] [Finite Rd] [Nonempty Rd] [Finite Un] [Nonempty Un]
  {X P0 Nn Sn St Wd Rc : Type} [LinearOrder Nn] {W Ω Msg J A V Z : X → Type}
  [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)]
  (I : ∀ x, Iop (W x) (Ω x) (Msg x) (Rd × Un) Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Rd × Un) → ∀ x, Hsh (Msg x) (Rd × Un) Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn] [Finite (Rq I)]
  [LinearOrder (Pts ((Wd' × Wd' × Dg × Tag) ⊕ P0) St Wd Sn Nn)]

/-- the whole table: mask points and all others -/
def whole {M P T Y : Type} (H : (M → Y) × (P ⊕ T → Y)) : (M ⊕ P) ⊕ T → Y :=
  Sum.elim (Sum.elim H.1 fun p => H.2 (.inl p)) fun t => H.2 (.inr t)

/-- The hypothesis KSQ (a straight-line extractor against quantum algorithms) is satisfiable: it holds with
error 0 when every accepted output has a witness and the extractor picks one. -/
theorem example_ksq {B Pt Val α Out Wit : Type} [Fintype B] [Nonempty α] [Nonempty Wit] (ν : Law (Pt → Val))
    (Acc : (Pt → Val) → Out → Prop) (R : Out → Wit → Prop) (h : ∀ H o, Acc H o → ∃ w, R o w) (out : α → Out)
    (ψ : Vec B) (h1 : ‖ψ‖ = 1) (d T C : ℕ) : ∃ Ext, KSQ ν Acc R out ψ Ext d T C 0 0 := by
  refine ⟨fun F => if hF : QAlg d T C F then (ν.bind fun H => (hF.law H ψ).choose).map
    fun a => (a, epsilon (R (out a))) else ret (Classical.arbitrary _), fun F hF => ?_⟩
  have s := fun H => (hF.law H ψ).choose_spec
  simp only [dif_pos hF, Pr, E_map, E_bind]
  refine ⟨fun f _ => (abs_eq_zero.mpr (sub_eq_zero.mpr (E_congr _ fun H => ((s H f).trans (by
      generalize Exists.choose _ = L; rw [h1, one_pow, one_mul])).symm))).le,
    fun flag z => E_le _ fun H => ?_⟩
  have := (s H _).symm.trans (z H)
  rw [mul_eq_zero, or_iff_right (by simp [h1])] at this
  refine le_trans (E_mono _ fun a => ?_) this.le
  split_ifs with u v
  · exact le_rfl
  · exact (v ⟨u.1, fun c => u.2 (epsilon_spec (h _ _ c))⟩).elim
  · norm_num
  · exact le_rfl

/-- a reduction of seeded_pattern_quantum makes no quantum query and at most N calls to its oracle H:
request q reads one point of H, or a value that the reduction holds -/
theorem seeded_reductions_quantum {B Pt Pd Val Y Rq Rc : Type} [Fintype B] (h : Pt → Val)
    (ρ : Rq → Pd ⊕ Y) (ans : Rq → Y → Rc) (A : QAdv B Pt Val Rq Rc Bool) {d T C N : ℕ} (b : A.Total d T C N) :
    QAlg 0 0 N fun (H : Pd → Y) f ψ => A.val (fun _ : Unit => h) (fun s _ => s)
      (fun _ q => ret (ans q (Sum.elim H id (ρ q)), ())) (fun o _ => f o) () ψ := red_compQ h ρ ans A d T C N b

set_option exponentiation.threshold 2000 in
/-- with u ≤ N names, 2^16 tags, 256-bit words and digests, 1,024 bits read of 1,600, the added part of P
is below N 2^-559 -/
theorem numbersBackward_masks (u N : ℝ) (h : u ≤ N) (h0 : 0 ≤ N) :
    N * (2 ^ 16 * (2 ^ 576)⁻¹) + u * (2 ^ 256 * 2 ^ 256) * 2 ^ 16 * ((2 ^ 1024)⁻¹ * (2 ^ 576)⁻¹)
      ≤ N * (2 ^ 559)⁻¹ := by
  have a : (2 ^ 256 * 2 ^ 256 : ℝ) * 2 ^ 16 * ((2 ^ 1024)⁻¹ * (2 ^ 576)⁻¹) ≤ (2 ^ 560)⁻¹ := by norm_num
  have b : (2 ^ 16 * (2 ^ 576)⁻¹ : ℝ) = (2 ^ 560)⁻¹ := by norm_num
  have c : ((2 ^ 559)⁻¹ : ℝ) = 2 * (2 ^ 560)⁻¹ := by norm_num
  have := mul_le_mul h a (by positivity) h0
  rw [b, c]; simp only [mul_assoc] at this ⊢; linarith
end MaskedHiding.HidingStatements
