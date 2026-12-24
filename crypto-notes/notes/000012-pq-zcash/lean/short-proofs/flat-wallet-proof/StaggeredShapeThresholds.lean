import StaggeredPinClosed
import StaggeredRows

/-! The Compress proof under the staggered test, at one fixed shape (t = 390, s0 = 4) with its thresholds. It is treated as an oracle proof, with no Merkle tree. -/
open Finset Module
namespace SampledLists.BuiltInstances
open Pt MaskedFront
variable {F K G Wr Tm I X U V ι : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra Z2 K]
  [Fintype G] [DecidableEq G] [Fintype Wr] [DecidableEq Wr] [Fintype Tm] [DecidableEq Tm] [Fintype I] [Fintype U]
  [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {l N d0 lr : ℕ} (hd : d0 ≤ 32) (Nn : Type)
include hd
variable {Kp K0 R : Type} [Field Kp] [Fintype Kp] [Algebra F Kp] [Algebra Z2 Kp] [Fintype R] [DecidableEq R]
  [Field K0] [Algebra F K0] [Fintype K0] (S : TS F Kp (Fin 7) V 15 5) (C : X → Circ K G Wr Tm I l N)
  (hC : ∀ st, max (C st).g (l + (C st).f + 1) = d0) (cell : Cube l → G → Option ((R × Fin 15 × Fin 7) × V))
  (hF : Fintype.card F = 2 ^ 23) (hK : Fintype.card K = 2 ^ 128) (h0 : finrank F K0 = 390)
  (hι : Fintype.card ι = 8388608) (Dom : Finset F) (hD : Dom.card = 8388608) {thr : ℚ → ℕ}
  (hg : ∀ z ∈ (((1001836546 / 2 ^ 145) : ℚ), 2 ^ 47) :: compressTab 8388608 835 8 115 72 (Xi F Kp 5).card d0 (2 ^ 47) 24129957291432 343782383921
    (1001836546 / 2 ^ 145 + 1 / 2 ^ 200) (728321402 / 2 ^ 142), thr z.1 ≤ z.2)
include hC hF hK h0 hι hD hg
omit hd hC hK hD hg in
lemma st_pin (x : ι → F) (v : ι → R → F) : PinST (fun (ω : K0 × (R → K0)) (_ : Unit) => ω.1)
    (fun ω _ => ω.2) x v (15 * (5 * Fintype.card (Fin 7)) - 1) 835 5 4 (5 * 15)
    (1001836546 / 2 ^ 145 + 1 / 2 ^ 200) (1001836546 / 2 ^ 145) (728321402 / 2 ^ 142) :=
  StaggeredRow.row.raw hF h0 hι (by decide +kernel) (by decide +kernel) x v
omit hd hC hF hK h0 hι hD hg in
lemma st_tab : ∀ z ∈ (((1001836546 / 2 ^ 145) : ℚ), 2 ^ 47) :: compressTab 8388608 835 8 (23 * 5) (2 * (5 * Fintype.card (Fin 7) - 1) + 4) (xiB (2 ^ 23) 5) 32
    (2 ^ 47) 24129957291432 343782383921 (1001836546 / 2 ^ 145 + 1 / 2 ^ 200) (728321402 / 2 ^ 142),
    0 ≤ z.1 ∧ z.1 * z.2 / 2 ^ 64 ≤ 1 / 2 ^ 132 := by
  simp only [compressTab, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
theorem staggered_top {t' t v} (w : Wid True (S.treeS ι (fun st => front (C st).p (C st).top (C st).lay (N + 1))
      (fun st c => upb K ((C st).c0 c)) (embT K cell) (fun Q : powersetCard 8 Dom => Q.1)
      (fun (ω : K0 × (R → K0)) _ => ω.1) (fun ω _ => ω.2) (fun st B => (C st).Rel (rowT (C st).c0 cell B))
      835 4 (1001836546 / 2 ^ 145 + 1 / 2 ^ 200) (1001836546 / 2 ^ 145) (728321402 / 2 ^ 142)
      (((835 - 1).choose 8 : ℚ) / Dom.card.choose 8)) t')
    (hv : SRVal id [grindT Nn True thr t'] t v) : v ≤ t * (1 / 2 ^ 132) := by
  classical
  exact st_top S Dom hF hK hd (by decide +kernel) (layered_front_stag S _ (by norm_num) (st_pin hF h0 hι)
    (query_distinct Dom 8) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) cell)
    (fun _ h st => lab_front _ (hC st) h) (by rw [hD]; exact st_tab) (by rw [hD]; exact hg) Nn w hv
end SampledLists.BuiltInstances
#print axioms SampledLists.BuiltInstances.staggered_top
