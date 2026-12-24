import Join.LaidKnowledgeHiding
import Join.StrataDraw
/-! The laid approval IOP at a row as a Three (Lay.at, Lay.three), and the cover bound of the specified draw (cov_rowP). -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
open ClaimLayer

variable {Hd Port Msg Sym Chal B L H D U I S J Je G0 Gp Wc Qc St Pt Ω : Type} {m w : ℕ} [Field B] [Field L] [Algebra B L]
  [Fintype B] [Fintype L] [Fintype H] [Fintype D] [Fintype U] [Fintype I] [Fintype S] [Fintype J] [Fintype Je]
  [Fintype G0] [Fintype Gp] [Fintype Wc] [Fintype Qc] [Fintype St] [Fintype Pt] [Fintype Ω] [Nonempty (G0 ⊕ Gp)]
  (Y : Lay B L D I S J Je G0 Gp Wc Qc m)
  /- header and ports may set coefficients and constants; classes, cells, points, qb and Rs are the type's -/
  (Yf : Hd → Port → Lay B L D I S J Je G0 Gp Wc Qc m)
def Lay.at (hd : Hd) (q : Port) : Lay B L D I S J Je G0 Gp Wc Qc m :=
  { Yf hd q with τ := Y.τ, je := Y.je, cell := Y.cell, p := Y.p, qb := Y.qb, Rs := Y.Rs }
variable (r : Row) (κ : Module.Basis U B L) (x : I → B) (M : B[X]) (o : S ↪ L) (eh : H ≃ Fin r.η) (ew : Rw D U ≃ Fin w)
  (pt : St × Pt ↪ B) (draw : Ω → Coin7 St Pt r.l) (ix : B → ℕ) (col : Sym → Col B H D U)
  (c1 : Chal → (Fin (r.η + w - 1) → B) × ∀ σ, Y.Rs σ) (c2 : Chal → Coin2 L S J Je) (c3 : Chal → Ω) (mR : Msg → H → B[X])
  (my : Hd → Port → Chal → Msg → Cl Je J × S → L) (mT : Hd → Port → Chal → Msg → Tail L S)
  (mW : Hd → Port → Chal → Msg → Chal → Msg → U → B[X])
noncomputable def Lay.three : Three Hd Port Msg Sym Chal B L :=
  { H, D, U, I, St, Pt, Ω, κ, x, M, pt, draw, ix, col, c1, c2, c3, mR, my, mT, mW
    P := Cl Je J × S, C := ∀ σ, Y.Rs σ, E := Coin2 L S J Je, G := Fin (r.η + w - 1) → B, Tl := Tail L S
    l := r.l, d := r.d, A := r.A, n := fun hd q => (Y.at Yf hd q).inner, chk := fun hd q => (Y.at Yf hd q).chk o
    Γ := hankel eh ew, dl := Y.dl }
/-- The plain set with the specified draw: cov(100) ≤ 9/2^129 (125.83 bits). -/
theorem cov_rowP (pt : Fin 64 × Fin 16 ↪ B) : Cov pt (Draw.spec (N := 2 ^ 32) (l := 37) Draw.shift (by norm_num)
    (Fin.modNat : Fin (4096 * 16) → Fin 16) 0) 101 (9 / 2 ^ 129) := fun Gd h => by
  refine (Draw.cov_exact _ _ _ pt (Draw.near_low 4096 16) 0 101 1 36 28 rfl le_rfl Gd h).trans ?_
  have e : (2 ^ 20 + 1) * bal 1 36 28 37 * 2 ^ 129 ≤ 9 * (2 ^ 20 * (Nat.choose (36 + 28) 37 * 16 ^ 37)) := by
    simp only [bal, ← ch_eq]; decide +kernel
  have c : (0 : ℝ) < Nat.choose (36 + 28) 37 := by exact_mod_cast Nat.choose_pos (by norm_num)
  refine (mul_le_mul_of_nonneg_right (factor20 (n := 64) (l := 37) le_rfl (by norm_num)) (by positivity)).trans ?_
  rw [Fintype.card_fin, one_add_div (by positivity), div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast e
end LoggedLedger.ApprovalProof
