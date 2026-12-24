import FlatHelperRounds

/-! Data and lemmas for the back end of the flat proof after an abstract front end.
S = K[Y]/(sg - et), la0 = top coefficient there, symbols (i; c, j) in K, bits in F0. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts Pt Fold XP
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)

/-- P0.mid is the front end, P0.ck its checks; P0.dB, P0.dh the format bounds -/
structure FD (F0 F R J K Ω X S0 Qs U : Type) [Field F0] [Field F] [Field K] [Algebra F0 K] [Algebra F K]
    [DecidableEq U] (b n l : ℕ) where
  P0 : XP F R J K (Fin 0) Ω X S0 Unit Qs b
  B : BitD F0 K K U l
  sg : F[X]
  hsg : Blk sg n
  et : K
  Xj : Fin n → F[X]
  Xd : Fin n → F[X]
  dual : DualB hsg Xj Xd
  hXd : ∀ j, (Xd j).natDegree < n
  /-- lift [z] of z ∈ K to F[X], with [z](et) = z -/
  br : K → F[X]
  hbr : ∀ z, aeval et (br z) = z
  db : ℕ
  hdb : ∀ z, (br z).natDegree ≤ db
  /-- (0, be1, 1, be3, 0, ..) on row R, 0 elsewhere -/
  be : R → Fin b → F[X]
  hbe : ∀ i c, (be i c).natDegree ≤ P0.dB
  hdB : (db + 1) * n ≤ P0.dB + 1
  /-- places of Y_1.. -/
  yi : Fin l → R × Fin b × Fin n
  /-- weights on bits, on pads, claimed value -/
  W : S0 → R × Fin b × Fin n → U → K
  pw : S0 → R × Fin b × Fin n → K
  val : S0 → K
  ε1 : ℚ

variable {F0 F ι R J K Ω X S0 Qs U : Type} [Field F0] [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]
  [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J] [Field K] [Algebra F K] [Fintype K]
  [Fintype Ω] [Fintype Qs] [Algebra F0 K] [Fintype U] [DecidableEq U]
  {b n l : ℕ} (D : FD F0 F R J K Ω X S0 Qs U b n l)

namespace FD
abbrev S := Rt D.sg D.et
noncomputable abbrev t0 : D.S := th D.sg D.et
noncomputable def la0 : D.S →ₗ[K] K := Fold.co D.hsg D.et (n - 1)
/-- symbol (i; c, j) of an array -/
noncomputable def sym (w : R → Fin b → D.S) (p : R × Fin b × Fin n) : K :=
  D.la0 (aeval D.t0 (D.Xd p.2.2) * w p.1 p.2.1)
noncomputable def del (w : R → Fin b → D.S) : K :=
  D.la0 (∑ i, ∑ c, aeval D.t0 (D.be i c) * w i c) + ∑ β, (D.B.fr ^ 2 ^ (β.rev : ℕ)) (D.sym w (D.yi β))
/-- the value the front end claims: bits, pads, del -/
noncomputable def tv (s : S0) (w : R → Fin b → D.S) : K :=
  ∑ p, ∑ u, D.W s p u * algebraMap F0 K (D.B.e.repr (D.sym w p) u) + ∑ p, D.pw s p * D.sym w p + D.del w
abbrev St (_ : FD F0 F R J K Ω X S0 Qs U b n l) := S0 × (Fin l → K) × K
/-- B_icj -/
def Bw (s : D.St) (p : R × Fin b × Fin n) : K :=
  D.B.wt s.2.1 (D.W s.1 p) + D.pw s.1 p + ∑ β, if D.yi β = p then s.2.1 β else 0
/-- B^_ic -/
noncomputable def BF (s : D.St) (i : R) (c : Fin b) : F[X] :=
  ∑ j, (D.br (D.Bw s (i, c, j))).comp D.sg * D.Xd j + D.be i c
lemma BF_deg (s i c) : (D.BF s i c).natDegree ≤ D.P0.dB :=
  (natDegree_add_le _ _).trans (max_le (natDegree_sum_le_of_forall_le _ _ fun j _ =>
    natDegree_mul_le.trans (by
      rw [natDegree_comp, D.hsg.deg]
      have := Nat.mul_le_mul_right n (D.hdb (D.Bw s (i, c, j)))
      have := D.hXd j
      have := D.hdB
      rw [add_mul] at this
      omega)) (D.hbe i c))
noncomputable def xp : XP F R J K (Fin 0) Ω X D.St F[X] Qs b where
  T := D.P0.T
  hT := D.P0.hT
  Xc := D.P0.Xc
  hX := D.P0.hX
  Xs := D.P0.Xs
  hS := D.P0.hS
  ξ := D.P0.ξ
  φ := D.P0.φ
  mid st ω y := (D.P0.mid st ω y).bind fun s => (D.B.rounds D.ε1 (D.val s)).bind fun o => ret (s, o)
  Bh s i c := (D.BF s i c).map (algebraMap F K)
  dB := D.P0.dB
  hB s i c := natDegree_map_le.trans (D.BF_deg s i c)
  hp h := h.map (algebraMap F K)
  dh := D.P0.dh
  ck st s h := D.P0.ck st s.1 () ∧ D.la0 (aeval D.t0 h) = s.2.2
  Zs := D.P0.Zs
  im := D.P0.im
  pos := D.P0.pos

lemma rd (h1 : 1 / (Fintype.card K : ℚ) ≤ D.ε1) (s w) : Rd (D.B.rounds D.ε1) (fun _ => True) (D.tv s w)
    fun x => D.la0 (∑ i, ∑ c, aeval D.t0 (D.BF (s, x, 0) i c) * w i c) := by
  convert D.B.rd h1 (D.W s) (D.sym w) (fun β => D.sym w (D.yi β))
    (∑ p, D.pw s p * D.sym w p + D.la0 (∑ i, ∑ c, aeval D.t0 (D.be i c) * w i c)) using 1
  · unfold tv del; ring
  funext x
  have e : ∑ p, D.Bw (s, x, 0) p * D.sym w p = ∑ p, D.B.wt x (D.W s p) * D.sym w p +
      ∑ p, D.pw s p * D.sym w p + ∑ β, x β * D.sym w (D.yi β) := by
    simp only [Bw, add_mul, sum_add_distrib, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]; simp
  have e' : D.la0 (∑ i, ∑ c, aeval D.t0 (D.BF (s, x, 0) i c) * w i c) =
      ∑ p, D.Bw (s, x, 0) p * D.sym w p + D.la0 (∑ i, ∑ c, aeval D.t0 (D.be i c) * w i c) := by
    simp only [BF, map_add, map_sum, map_mul, aeval_cmp, D.hbr, add_mul, sum_mul, sum_add_distrib,
      smul_mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul, Fintype.sum_prod_type, sym]
  rw [e', e]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- the honest table f_ic = Σ_j [Om_icj](sg) X_j + m(sg) t_ic has the symbols Om -/
theorem sym_honest (om : R × Fin b × Fin n → K) {m0 : F[X]} (hm : aeval D.et m0 = 0) (t : R → Fin b → F[X]) :
    (D.sym fun i c => aeval D.t0 (∑ j, (D.br (om (i, c, j))).comp D.sg * D.Xj j + m0.comp D.sg * t i c)) =
      om := by
  funext p
  simp only [sym, la0, map_add, map_sum, map_mul, aeval_cmp, D.hbr, hm, map_zero, zero_mul, add_zero,
    mul_sum, ← Algebra.smul_def, mul_smul_comm, map_smul, D.dual K D.et]
  simp

end FD

/-- the flat proof's shape: dh = 8J-1, dB = 4J-1, k = 4 mu J + ta, 1 ≤ ta ≤ mu, s0 = 3 give deg Ψ ≤ 8J+2 -/
theorem fl_deg {mu Jn ta : ℕ} (hJ : 1 ≤ Jn) (h1 : 1 ≤ ta) (h2 : ta ≤ mu) :
    max (8 * Jn - 1) (4 * Jn - 1 + (4 * mu * Jn + ta - 1) / mu) + 3 = 8 * Jn + 2 := by
  have : (4 * mu * Jn + ta - 1) / mu < 4 * Jn + 1 := Nat.div_lt_of_lt_mul (by
    rw [mul_add, ← mul_assoc, mul_comm mu 4]; omega)
  omega

end SampledLists
#print axioms SampledLists.FD.sym_honest
#print axioms SampledLists.fl_deg
