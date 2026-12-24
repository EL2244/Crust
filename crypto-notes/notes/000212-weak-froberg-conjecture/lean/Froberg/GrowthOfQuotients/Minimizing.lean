import Froberg.GrowthOfQuotients.Mixing
import Froberg.GrowthOfQuotients.Inequalities
/-!
# One module approaches all the infima (Corollary 8.6)

By mixing, one admissible module comes arbitrarily close to any finitely many of the infima. So an inequality between
several dimensions and defects of one module is also an inequality between the infima.
-/
namespace Froberg.Dual
open Module
open Filter (cofinite)
universe u

variable {F : Type u} [Field F]
variable {n : ℕ} {Λ : Type}

/-- Through any two admissible modules runs a line `J`, whose general point satisfies the bounds of both, up to any
error. -/
theorem line_through_modules [Infinite F] (Z Z' : Admissible F n Λ) : ∃ J : F → Admissible F n Λ,
    ∀ (σ : Type) [Fintype σ] (S : Finset Λ) (d : Λ → ℕ) (D j : ℕ) (μ b ε : ℝ), 0 ≤ μ → 0 < ε →
      Z.DefectLE σ S d D j μ b ∨ Z'.DefectLE σ S d D j μ b →
      ∀ᶠ s in cofinite, (J s).DefectLE σ S d D j μ (b + ε) := by
  obtain ⟨r, c, h⟩ := Z'.exists_representedBy
  refine ⟨fun s => Z.mix Z' h fun _ => s, ?_⟩
  intro σ _ S d D j μ b ε hμ hε H
  have hε' : 0 < ε * (Z'.rank * Z.rank) := mul_pos hε (mul_pos Z'.rank_pos Z.rank_pos)
  rcases H with ⟨v, hv, hc⟩ | ⟨v, hv, hc⟩
  · refine (eventually_defectLE_left Z Z' (fun s _ => s) h (fun _ _ => Or.inl fun _ => rfl) hμ hε'
      hc).mono fun s hs => ⟨_, fun q => left_mem_mix Z Z' h _ (hv q), ?_⟩
    rw [Admissible.mix_rank]
    exact hs.mono le_rfl le_rfl (le_of_eq (by ring))
  · refine (eventually_defectLE_right Z Z' (fun s _ => s) h (fun _ _ _ => rfl) Z.free.isGenerated hv hμ hε'
      hc).mono fun s hs => ⟨_, fun q => right_mem_mix Z Z' h _ (hv q), ?_⟩
    rw [Admissible.mix_rank]
    exact hs.mono le_rfl le_rfl (le_of_eq (by unfold Admissible.rank; ring))

/-- So finitely many bounds that are attained separately are nearly attained together. -/
theorem finitely_many_together [Infinite F] {ι : Type} (σ : ι → Type) [∀ q, Fintype (σ q)] (S : ι → Finset Λ)
    (d : ι → Λ → ℕ) (D j : ι → ℕ) (μ b : ι → ℝ) (hμ : ∀ q, 0 ≤ μ q)
    (h : ∀ q, ∃ Z : Admissible F n Λ, Z.DefectLE (σ q) (S q) (d q) (D q) (j q) (μ q) (b q)) (I : Finset ι) :
    ∀ ε : ℝ, 0 < ε → ∃ Z : Admissible F n Λ, ∀ q ∈ I, Z.DefectLE (σ q) (S q) (d q) (D q) (j q) (μ q) (b q + ε) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact fun _ _ => ⟨Admissible.base F n Λ, fun q hq => (Finset.notMem_empty q hq).elim⟩
  | insert a I _ ih =>
    intro ε hε
    obtain ⟨Z, hZ⟩ := ih (ε / 2) (half_pos hε)
    obtain ⟨Z', hZ'⟩ := h a
    obtain ⟨J, hJ⟩ := line_through_modules Z Z'
    obtain ⟨s, latest, earlier⟩ := ((hJ _ _ _ _ _ _ _ _ (hμ a) hε (Or.inr hZ')).and
      ((Filter.eventually_all_finset I).2 fun q hq => hJ _ _ _ _ _ _ _ _ (hμ q) (half_pos hε)
        (Or.inl (hZ q hq)))).exists
    refine ⟨J s, fun q hq => ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact latest
    · exact (earlier q hq).mono le_rfl (le_of_eq (by ring))

/-- **Corollary 8.6.** One admissible module comes within δ of any finitely many of the infima. -/
theorem minimizing_module (F : Type u) [Field F] [Infinite F] (n : ℕ) {ι : Type} [Fintype ι]
    (S : ι → Finset Λ) (d : ι → Λ → ℕ) (D j : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ q, 0 ≤ μ q) {δ : ℝ}
    (hδ : 0 < δ) : ∃ (Z : Admissible F n Λ) (σ : Type) (_ : Fintype σ) (v : σ → End F Z.M),
      (∀ q, v q ∈ Z.maps) ∧ ∀ q, DefectLE v (Z.quotient (S q) (d q) (D q)) (j q) (μ q)
        ((beta F n (S q) (d q) (D q) (j q) (μ q) + δ) * Z.rank) := by
  choose Z σ hσ hZ using fun q =>
    exists_defectLE_beta F n (S q) (d q) (D q) (j q) (hμ q) (half_pos hδ)
  obtain ⟨Z', hZ'⟩ := finitely_many_together σ S d D j μ _ hμ (fun q => ⟨Z q, hZ q⟩) Finset.univ
    _ (half_pos hδ)
  choose v hv hc using fun q => hZ' q (Finset.mem_univ q)
  refine ⟨Z', (q : ι) × σ q, inferInstance, fun p => v p.1 p.2, fun p => hv p.1 p.2, fun q => ?_⟩
  exact ((hc q).more_variables (hμ q) fun i => ⟨⟨q, i⟩, rfl⟩).mono le_rfl le_rfl
    (le_of_eq (by ring))

/-- The function β has the Lipschitz constant hₑ, where `e` is the lower of its two degrees. -/
theorem beta_lipschitz [Infinite F] (S : Finset Λ) (d : Λ → ℕ) (e j : ℕ) (μ μ' : ℝ) (h0 : 0 ≤ μ) (h : μ ≤ μ') :
    beta F n S d (e + j) j μ ≤ beta F n S d (e + j) j μ' + (μ' - μ) * hInf F n S d e :=
  le_of_small (1 + (μ' - μ)) fun δ hδ => by
    obtain ⟨Z, σ, _, v, hv, close⟩ := minimizing_module F n (ι := Bool) (fun _ => S) (fun _ => d)
      (fun q => cond q (e + j) e) (fun q => cond q j 0) (fun q => cond q μ' 0)
      (fun q => by cases q; exacts [le_rfl, h0.trans h]) hδ
    have defect : DefectLE v (Z.quotient S d (e + j)) j μ' ((beta F n S d (e + j) j μ' + δ) * Z.rank) := close true
    have small : dim (Z.quotient S d e) ≤ (hInf F n S d e + δ) * Z.rank := defectLE_zero_iff.1 (close false)
    refine beta_le (Z := Z) (σ := σ) ⟨v, hv, fun P hP => ?_⟩
    have kept := (dim_mono (Z.quotient_lowerBy hv hP)).trans small
    linarith [defect P hP, mul_le_mul_of_nonneg_left kept (sub_nonneg.2 h)]

/-- **Inequality (8.6).** h_D ≥ h_D^(i) - h_{D-dᵢ}^(i). This is the inequality of the obvious induction. -/
theorem one_more_power [DecidableEq Λ] [Infinite F] (S : Finset Λ) (d : Λ → ℕ) (i : Λ) (e : ℕ) :
    hInf F n (S.erase i) d (e + d i) ≤ hInf F n S d (e + d i) + hInf F n (S.erase i) d e := by
  refine le_of_small 2 fun δ hδ => ?_
  obtain ⟨Z, σ, _, v, _, close⟩ := minimizing_module F n (ι := Bool) (fun q => cond q S (S.erase i)) (fun _ => d)
    (fun q => cond q (e + d i) e) (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) hδ
  have cokernel : dim (Z.quotient S d (e + d i)) ≤ (hInf F n S d (e + d i) + δ) * Z.rank :=
    defectLE_zero_iff.1 (close true)
  have source : dim (Z.quotient (S.erase i) d e) ≤ (hInf F n (S.erase i) d e + δ) * Z.rank :=
    defectLE_zero_iff.1 (close false)
  have count := dim_le_add (Z.quotient (S.erase i) d (e + d i)) (Z.quotient S d (e + d i))
    (Z.quotient (S.erase i) d e) (Z.y i ^ d i) (fun m hm h => Z.mem_quotient hm h)
    fun m hm => Z.quotient_lowerBy Z.y_mem le_rfl (pow_mem_lowerBy Z.y i (d i) hm)
  refine hInf_le Z ?_
  linarith

end Froberg.Dual
