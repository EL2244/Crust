import RowLevels.TopLevelPassTest
import RowLevels.TopLevelRows
import ProjectedQuotients.ThicknessStatement
import ProjectedQuotients.CertifiedRowConclusion
/-! The hypothesis Names, completeness, existence. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace BlockRowFolds.BlockRowProofs
open PolyMultLevels FoldTowerTests
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]

theorem last_names (L : Last B F) (Dom : Finset B) (U : B → Fin L.w → F) {ℓ As r r₀ : ℕ} {ε' ε'' : ℝ}
    {j : ℕ → ℕ} (hn : #Dom ≤ ℓ) (hℓ : ℓ ≤ Fintype.card B) (h2 : 2 ≤ L.c) (hw : 0 < L.w) (hA : L.d + 1 + r ≤ As)
    (h' : 0 < ε') (h1 : ε' ≤ 1) (h'' : 0 < ε'') (hj : ∀ ν ∈ ProjQuotientTest.costs L.d As r, ν + 2 ≤ j ν ∧ L.d + j ν ≤ As) :
    let Q := Fintype.card B
    let q : ℝ := Fintype.card F
    L.Names Dom U As r r₀ (ProjQuotientTest.epsLongG Q ℓ L.d 1 As r ε' ε'' (ProjQuotientTest.w0 Q ℓ 1)
      (fun db => ProjQuotientTest.Eone L.p L.c #L.Z db (L.w / q)) j fun ν =>
        min (ProjQuotientTest.sp1 Q ν (ProjQuotientTest.Eone L.p L.c #L.Z (j ν - 2) ((L.w - 1 : ℕ) / q)))
          (ProjQuotientTest.spFine Q L.p (2 * L.c ^ 2 - 2 * L.c) (j ν) ν (ProjQuotientTest.Eone L.p L.c #L.Z (j ν) (L.w / q))))
      (ProjQuotientTest.epsG Q ℓ L.d 1 As r r₀ L.c ε' ε'') := by
  intro Q q
  have hc := rank_c L
  have hQ : 0 < Q := Fintype.card_pos
  have w0 : 0 < ProjQuotientTest.w0 Q ℓ 1 := Real.exp_pos _
  have hq : q = (Q : ℝ) ^ L.c := by
    rw [← hc, ← Nat.cast_pow]; exact congrArg Nat.cast (Module.card_eq_pow_finrank (K := B) (V := F))
  have i1 : (1 / Q : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hQ) (by positivity)
  refine ProjQuotientTest.general_sample_names (ω := 1 / Q) ∅ (by simpa using hn) hA h2 h2 (hc ▸ L.short.gap) h' h''
    (h1.trans (Real.one_le_exp (by positivity))) (by positivity) i1
    (.inr ⟨by simpa using hℓ, le_rfl, by rw [pow_one, one_div_mul_cancel (by positivity), one_pow, mul_one]⟩)
    (fun _ _ _ _ => ?_) fun ν hν => ⟨(hj ν hν).1, (hj ν hν).2, ?_⟩
  · convert L.short.col_one (a := #L.Z) (fun _ => rfl) _ (ω := 1 / Q) (by positivity) i1 using 2
    · exact hc.symm
    · rw [hc, one_div_pow, ← hq, ← add_div, Nat.cast_pred hw, sub_add_cancel]
  · rw [min_def]
    split_ifs
    · simpa only [hc, zero_pow (show L.c ≠ 0 by omega), add_zero] using
        ProjQuotientTest.sp_one (fun o => (L.short.gap o).mono (by omega))
          (L.short.col_one (a := #L.Z) (fun _ => rfl) (j ν - 2) le_rfl zero_le_one) ν
    · simpa only [hc] using ProjQuotientTest.spFine_one_packed L.short (hc ▸ h2) hw (a := #L.Z) (fun _ => rfl) ν

theorem last_row {x : TRow} (hx : x.Holds) (hB : Fintype.card B = 2 ^ 32) (L : Last B F) (hc : L.c = 4)
    (hd : L.d = x.ρ.d) (hw : L.w = x.w) (hp : L.p = x.p) (hZ : 2 ^ 128 - 2 ^ 65 ≤ #L.Z) (Dom : Finset B)
    (hn : #Dom ≤ x.ρ.n) (U : B → Fin L.w → F) :
    L.d + 1 + x.ρ.r ≤ x.ρ.A ∧ L.d + 1 + 2 * 13 ≤ x.ρ.A ∧
      L.Names Dom U x.ρ.A x.ρ.r 3 (ProjQuotientTest.dy x.ρ.t₁) (ProjQuotientTest.dy x.ρ.tγ) := by
  obtain ⟨s1, s2, s3, s4, s5, -, s7, s8, -⟩ := hx.shape
  have f := hx.row.1
  have hQ : Fintype.card B = x.ρ.Q := by rw [hB, ProjQuotientTest.Row.Q, s1]
  have hK : finrank B F = x.ρ.c := by rw [rank_c L, hc, s3]
  have cK : (Fintype.card F : ℝ) = x.ρ.Q ^ x.ρ.c := by
    rw [Module.card_eq_pow_finrank (K := B) (V := F), hQ, hK, Nat.cast_pow]
  refine ⟨hd ▸ f.hA, by omega, ?_⟩
  have l := (hx.law ▸ hx.row.2.1 :) _ hZ
  rw [← hw, ← hp] at l
  rw [Last.Names]
  convert ProjQuotientTest.Row.general (x := (Subtype.val : Dom → B)) (U := fun x => L.rows U x.1) hx.row hQ (by simpa using hn) ∅
    (hK ▸ L.short.gap) (fun db => ?_) (fun ν => ?_) l using 1
  · exact s2.symm
  · exact s5.symm
  · exact hc.trans s4.symm
  · simpa only [cK, hK, ProjQuotientTest.Row.ω] using L.short.col_one (a := #L.Z) (fun _ => rfl) db
      (ProjQuotientTest.omega_nonneg (f.h1.trans_le f.h3)) f.hω
  · simpa only [cK, hK, hQ] using ProjQuotientTest.spFine_one_packed L.short (hK ▸ f.hc) (by omega) (a := #L.Z) (fun _ => rfl) ν

theorem last_exists (l : Lvl B F) (hZ : l.Z.Nonempty) {R w : ℕ} (hw : w ≤ 2 ^ R) (p : ℕ) :
    ∃ L : Last B F, L.R = R ∧ L.ν = l.ν ∧ L.H = l.H ∧ L.d + 1 = l.c.k ∧ L.w = w ∧ L.p = p ∧ L.c = finrank B F ∧
      L.Z = l.Z ∧ ∀ j g, L.ent j g = g.coeff j := by
  have : Module.Finite B F := Module.Finite.of_finite
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le (α := Fin w) (β := Fin R → Bool) (by simpa using hw)
  have := l.c.two
  exact ⟨⟨R, l.ν, l.μ, l.H, l.c.k - 1, w, p, _, l.σ, by rw [← l.hk]; omega, finBasis B F, i, fun j => lcoeff F j,
    l.Z, l.hZ, hZ⟩, rfl, rfl, rfl, by show l.c.k - 1 + 1 = _; omega, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem last_complete (L : Last B F) (h2 : 2 ≤ L.c) (f : L.W × (Fin L.ν → Bool) → B[X])
    (hf : ∀ j, (f j).degree < L.H) (s : L.short.Coins) (ρ : Fin L.w → F) (ζ : L.Z) (γ) :
    let row := fun r (x : F) => ∑ a, L.θ a * aeval x (L.σ.asm fun u => f ((r, a), u))
    ∃ g : B[X], g.degree < L.d ∧ ∀ x, L.Pass (fun x r => row r (algebraMap B F x)) s
      (fun i => ∑ r : Fin L.w, (s i).2 ^ (r : ℕ) * row r (s i).1) ρ ζ
      (fun u => ∑ r, ρ r * ∑ a, L.θ a * aeval ζ.1 (f ((r, a), u))) γ g x := by
  intro row
  have g1 := (L.short.gap s).mono (rank_c L ▸ h2)
  have g2 := (md_gap L (L.hZ _ ζ.2)).mono h2
  obtain ⟨g, hg⟩ := ProjQuotientTest.honest_all (d := L.d) (O := ∅) (g1.prod g2) (id : B → B)
    (f := fun i => L.σ.asm fun u => f (i, u)) (fun i => L.hk ▸ L.σ.asm_deg fun u => hf _) (by simp)
    (ψ := fun i => (L.short.psi s i, psi' L ζ ρ i))
    (v := (AEval.of B _ _ fun i => ∑ r : Fin L.w, (s i).2 ^ (r : ℕ) * row r (s i).1, AEval.of B _ _
      (AdjoinRoot.mk _ (L.vpoly fun u => ∑ r, ρ r * ∑ a, L.θ a * aeval ζ.1 (f ((r, a), u)))))) (by
      rw [ProjQuotientTest.defect_pair, L.short.defect_eq]
      refine Prod.ext ((LinearEquiv.map_eq_zero_iff _).2 (funext fun i => ?_)) ?_
      · simp [row, Last.short, Fintype.sum_prod_type, mul_sum, mul_assoc]
      · refine sub_eq_zero.2 ((AEval.of B _ _).symm.injective ?_)
        simp only [Split.asm, sum_smul, mul_comm (L.σ.b _ : B[X]), mul_smul, map_sum, md_smul, one_smul,
          LinearEquiv.symm_apply_apply, Last.vpoly]
        simp only [AEval.of_symm_smul, psi', LinearEquiv.symm_apply_apply, root_ev, Algebra.smul_def,
          Algebra.algebraMap_self, RingHom.id_apply, AdjoinRoot.algebraMap_eq, map_mul, map_sum, AdjoinRoot.mk_C,
          mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [Fintype.sum_prod_type]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring) (Gam L s ζ γ)
  refine ⟨g 0, mem_degreeLT.1 (g 0).2, fun x => (pass_iff L h2 id _ s _ ρ ζ _ γ g x).1 ?_⟩
  convert hg x using 3 with p i
  simp only [Last.rows, row, aeval_algebraMap_apply_eq_algebraMap_eval, mul_comm (L.θ _), ← Algebra.smul_def,
    L.θ.repr_sum_self]
end BlockRowFolds.BlockRowProofs
