import ClosedProofsGrinding
import FrontRows448
import FrontRows528
import FrontRows480
import OneSampleRows

/-! Three shapes of dimension 448, 528 and 480, and one Compress shape. -/
open Finset Module
namespace SampledLists.BuiltInstances
open Pt MaskedFront
variable {F K G Wr Tm I X U V ι : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra Z2 K]
  [Fintype G] [DecidableEq G] [Fintype Wr] [DecidableEq Wr] [Fintype Tm] [DecidableEq Tm] [Fintype I] [Fintype U]
  [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {l N d0 lr : ℕ} (hd : d0 ≤ 32) (Nn : Type)
include hd
section
variable [Algebra Z2 F] [Algebra F K] [IsScalarTower Z2 F K] (bs : F ≃+ (Fin 32 → Z2)) {u1 : K}
  (hu : Algebra.trace F K u1 = 1) {g : ℚ → ℕ}
include hu
theorem wrap448_top (A : WrapData F K G Wr Tm I X U l N 184 lr 27 20971520 d0) (hι : Fintype.card ι = 20971520)
    (hg : ∀ z ∈ wrapTab 27 1 625 7 25 d0 9 14 22 10 (1 / 2 ^ 123) (1 / 2 ^ 118), z.2 ≤ g z.1) {t' t v}
    (w : Wid True (A.tree ι (fun (ω : Fin 121 → K × K) j => (ω j).1 - (low bs (wj 121 7 (j + 1))
      (Algebra.trace F K (ω j).1) - omj bs (j + 1)) • u1) (fun ω j => (ω j).2) 2 625 1 7 25
      (1 / 2 ^ 123) (1 / 2 ^ 118)) t') (hv : SRVal id [grindL Nn True g t'] t v) : v ≤ t * (1 / 2 ^ 132) :=
  A.top (by norm_num) hd (A.pin_cls (w := 46) le_rfl hι bs hu Layered448.rawCoins) (by decide +kernel) hg Nn w hv
theorem wrap528_top (A : WrapData F K G Wr Tm I X U l N 156 lr 32 5242880 d0) (hι : Fintype.card ι = 5242880)
    (hg : ∀ z ∈ wrapTab 32 3 1291 9 23 d0 9 12 18 11 (1 / 2 ^ 123) (1 / 2 ^ 120), z.2 ≤ g z.1) {t' t v}
    (w : Wid True (A.tree ι (fun (ω : Fin 150 → K × K) j => (ω j).1 - (low bs 1
      (Algebra.trace F K (ω j).1) - omj bs 1) • u1) (fun ω j => (ω j).2) 1 1291 3 9 23
      (1 / 2 ^ 123) (1 / 2 ^ 120)) t') (hv : SRVal id [grindL Nn True g t'] t v) : v ≤ t * (1 / 2 ^ 132) :=
  A.top (by norm_num) hd (A.pin_iid (w := 39) le_rfl hι bs hu Layered528.row) (by decide +kernel) hg Nn w hv
theorem wrap480_top (A : WrapData F K G Wr Tm I X U l N 172 lr 29 10485760 d0) (hι : Fintype.card ι = 10485760)
    (hg : ∀ z ∈ wrapTab 29 3 1218 8 24 d0 9 12 22 11 (1 / 2 ^ 123) (1 / 2 ^ 120), z.2 ≤ g z.1) {t' t v}
    (w : Wid True (A.tree ι (fun (ω : Fin 168 → K × K) j => (ω j).1 - (low bs 1
      (Algebra.trace F K (ω j).1) - omj bs 1) • u1) (fun ω j => (ω j).2) 1 1218 3 8 24
      (1 / 2 ^ 123) (1 / 2 ^ 120)) t') (hv : SRVal id [grindL Nn True g t'] t v) : v ≤ t * (1 / 2 ^ 132) :=
  A.top (by norm_num) hd (A.pin_iid (w := 43) le_rfl hι bs hu Layered480.row) (by decide +kernel) hg Nn w hv
end
variable {Kp K0 R : Type} [Field Kp] [Fintype Kp] [Algebra F Kp] [Algebra Z2 Kp] [Fintype R] [DecidableEq R]
  [Field K0] [Algebra F K0] [Fintype K0] (S : TS F Kp (Fin 6) V 16 5) (C : X → Circ K G Wr Tm I l N)
  (hC : ∀ st, max (C st).g (l + (C st).f + 1) = d0) (cell : Cube l → G → Option ((R × Fin 16 × Fin 6) × V))
  (hF : Fintype.card F = 2 ^ 23) (hK : Fintype.card K = 2 ^ 128) (h0 : finrank F K0 = 603)
  (hι : Fintype.card ι = 8388608) (Dom : Finset F) (hD : Dom.card = 8388608) {thr : ℚ → ℕ}
  (hg : ∀ z ∈ compressTab 8388608 720 8 115 60 (Xi F Kp 5).card d0 (2 ^ 47) (2 ^ 47) 1133154177358
    (1 / 2 ^ 116 + 1 / 2 ^ 200) (1 / 2 ^ 116), thr z.1 ≤ z.2)
include hC hF hK h0 hι hD hg
omit hd hC hK hD hg in
lemma oneSample_pin (x : ι → F) (v : ι → R → F) : SampledLists.PinOK (Fin 2 → F) (fun (ω : K0 × (R → K0)) (_ : Unit) => ω.1)
    (fun ω _ => ω.2) x v (16 * (5 * Fintype.card (Fin 6)) - 1) 720 5 2 (1 / 2 ^ 116 + 1 / 2 ^ 200) (1 / 2 ^ 116) :=
  OneSample.row.raw hF h0 hι (by decide +kernel) (by decide +kernel) x v
omit hd hC hF hK h0 hι hD hg in
lemma oneSample_tab : ∀ z ∈ compressTab 8388608 720 8 (23 * 5) (2 * (5 * Fintype.card (Fin 6) - 1) + 2) (xiB (2 ^ 23) 5) 32
    (2 ^ 47) (2 ^ 47) 1133154177358 (1 / 2 ^ 116 + 1 / 2 ^ 200) (1 / 2 ^ 116),
    0 ≤ z.1 ∧ z.1 * z.2 / 2 ^ 64 ≤ 1 / 2 ^ 132 := by
  simp only [compressTab, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
theorem oneSample_top {t' t v} (w : Wid True (S.tree ι (fun st => front (C st).p (C st).top (C st).lay (N + 1))
      (fun st c => upb K ((C st).c0 c)) (embT K cell) (fun Q : powersetCard 8 Dom => Q.1)
      (fun (ω : K0 × (R → K0)) _ => ω.1) (fun ω _ => ω.2) (fun st B => (C st).Rel (rowT (C st).c0 cell B))
      2 720 2 (1 / 2 ^ 116 + 1 / 2 ^ 200) (1 / 2 ^ 116) (((720 - 1).choose 8 : ℚ) / Dom.card.choose 8)) t')
    (hv : SRVal id [grindT Nn True thr t'] t v) : v ≤ t * (1 / 2 ^ 132) := by
  classical
  exact compress_top S Dom hF hK hd (by decide +kernel) (layered_front_t S _ C cell (by norm_num) (oneSample_pin hF h0 hι)
    (query_distinct Dom 8) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (fun _ h st => lab_front _ (hC st) h) (by rw [hD]; exact oneSample_tab) (by rw [hD]; exact hg) Nn w hv
end SampledLists.BuiltInstances
#print axioms SampledLists.BuiltInstances.wrap448_top
#print axioms SampledLists.BuiltInstances.wrap528_top
#print axioms SampledLists.BuiltInstances.wrap480_top
#print axioms SampledLists.BuiltInstances.oneSample_top
