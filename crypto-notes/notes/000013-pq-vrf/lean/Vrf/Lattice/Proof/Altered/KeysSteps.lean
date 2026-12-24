import Vrf.Lattice.Proof.Altered.KeysLaw
import Vrf.Lattice.Proof.Bytes.Message
import Vrf.Lattice.Proof.Bytes.Coef
import Vrf.Math.Negacyclic.Main
/-! # One layer under a uniform matrix: different inputs and equal results -/
noncomputable section
namespace Vrf.Lattice.Altered
open Classical Common Vrf.Lattice.Streams Unpred Vrf.Math Vrf.Math.Negacyclic
open scoped ENNReal
variable {q Δ τ r n n' : ℕ} {P : Params}

def MaskedHit (M : Masked) (s : ℕ) (L : Layer M.ℓ n n') (c : R) (z z' : Vec n') (m : Blocks (M.ℓ + 1) n) : Prop :=
  Cosets.Nonzero (2 ^ s) (z' - z) ∧ ∃ m', M.Hints m' (L.phase c z') ∧ Coding.result M m' (L.phase c z') = Coding.result M m (L.phase c z)
def FanHit (q Δ τ : ℕ) (L : Layer r n n') (c : R) (z z' : ℕ → Vec n') : Prop :=
  (∃ j < τ, Onto 64 (red q (z j - z' j))) ∧ ∀ j < τ, fanLayer q Δ τ L c z j = fanLayer q Δ τ L c z' j
def BindHit (K7 : Binding P) (c : Fin P.T → ℤ) (z z' : ℕ → Vec P.n6) : Prop :=
  (∃ j : Fin P.T, Onto 64 (red P.q (z j - z' j))) ∧ bindCells K7 c z = bindCells K7 c z'
def Differ (K7 : Binding P) (c c' : Fin P.T → ℤ) (z z' : ℕ → Vec P.n6) : Prop :=
  (∀ j, |c j| ≤ 8 ∧ |c' j| ≤ 8) ∧ c ≠ c' ∧ bindCells K7 c z = bindCells K7 c' z'

theorem mean_and {α : Type} {p : PMF α} {A : Prop} {E : α → Prop} {k : ℝ≥0∞} (h : A → mean p (fun a => ind (E a)) ≤ k) :
    mean p (fun a => ind (A ∧ E a)) ≤ k := by
  by_cases a : A
  · simpa [a] using h a
  · simp [a]
theorem apart_same (t : Blocks r n) (c : R) (z z' : Vec n') :
    Apart q (z - z') 0 (fun A => (⟨t, A⟩ : Layer r n n').phase c z) fun A => (⟨t, A⟩ : Layer r n n').phase c z' := fun A a i k => by
  have : (c * t a i + A.app z a i) - (c * t a i + A.app z' a i) = A.app (z - z') a i + 0 := by
    simp only [Mat.app, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  exact congrArg (· % _) (congrFun this k)

theorem maskedHit_le (h : MaskedGiven) (M : Masked) {s : ℕ} {c : R} (z z' : Vec n') (m : Blocks (M.ℓ + 1) n)
    (h1 : M.logB * M.ℓ ≤ M.logq) (h2 : M.logB < M.logq) (h3 : 0 < M.step) (h4 : s + 2 ≤ M.logq) (hc : ∃ u, ¬ 4 ∣ c u) :
    mean (anyMat M.q M.ℓ n n') (fun A => mean (uniformT M.q M.ℓ n) fun t => ind (MaskedHit M s ⟨t, A⟩ c z z' m)) ≤
    (((M.q / M.B + 64 * M.step) ⌈/⌉ 2 ^ (s + 2) : ℕ) / (2 ^ (M.logq - (s + 2)) : ℕ)) ^ (256 * n * M.ℓ) := by
  by_cases a : Cosets.Nonzero (2 ^ s) (z' - z)
  · simpa only [MaskedHit, a, true_and] using h M n n' s c z z' m h1 h2 h3 h4 hc a
  · simp [MaskedHit, a]
theorem fanHit_le (h : FanStep) [NeZero q] (hΔ : 0 < Δ) (hr : r * τ ∣ 256) (t : Blocks r n) (c : R) (z z' : ℕ → Vec n') :
    mean (anyMat q r n n') (fun A => ind (FanHit q Δ τ ⟨t, A⟩ c z z')) ≤ (2 / ((q - 1) / Δ : ℕ)) ^ (r * n * taken τ r 64) :=
  mean_and fun ⟨j, hj, on⟩ => (mean_ind_mono _ fun _ _ e => e j hj).trans
    (h q Δ τ r n n' 64 j (⟨t, ·⟩) (⟨t, ·⟩) c c z z' _ 0 hΔ hr (hj.trans_le (Nat.le_mul_of_pos_left _ (radix_pos hr))) (by norm_num) on
      (by rw [Nat.mod_eq_of_lt hj]; exact apart_same _ _ _ _)).1
variable [NeZero P.q] (hP : P.Sized)
include hP
theorem bindHit_le (h : BindStep) (t : Blocks 1 P.bind) (c : Fin P.T → ℤ) (z z' : ℕ → Vec P.n6) :
    mean (anyMat P.q 1 P.bind P.n6) (fun A => ind (BindHit ⟨t, A⟩ c z z')) ≤ (2 / P.p) ^ (P.bind * 64) :=
  mean_and fun ⟨j, on⟩ => h P 64 (⟨t, ·⟩) (⟨t, ·⟩) c c z z' j _ 0 hP (by norm_num) on (apart_same _ _ _ _)
/-- Different c: the cells differ by a multiple of t_7. -/
theorem differ_le (h : FloorStep) (prime : P.q.Prime) (big : 16 < P.q) (A : Mat 1 P.bind P.n6) (c c' : Fin P.T → ℤ) (z z' : ℕ → Vec P.n6) :
    mean (uniformT P.q 1 P.bind) (fun t => ind (Differ ⟨t, A⟩ c c' z z')) ≤ (2 / P.p) ^ (P.bind * 256) := by
  refine mean_and fun hc => mean_and fun ne => ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
  have co : IsCoprime (c j - c' j) P.q := by
    refine ((Nat.prime_iff_prime_int.1 prime).coprime_iff_not_dvd.2 fun d => hj (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd d ?_))).symm
    have := abs_le.1 (hc j).1; have := abs_le.1 (hc j).2; rw [abs_lt]; omega
  have F := (h P.q P.Δ 1 P.bind 1 256 0 (Finset.range 256) (fun _ => ((c j - c' j : ℤ) : R)) (fun a i => A.app (z j - z' j) a i)
    (fun M => (⟨fun a i => M a i 0, A⟩ : Binding P).phase (c j) (z j)) (fun M => (⟨fun a i => M a i 0, A⟩ : Binding P).phase (c' j) (z' j))
    P.Δ_pos (by simp) (Main.scalar 256 P.q 256 (Fin 1) _ 0 _ rfl co) fun M a i k => by
      have : ((c j : R) * M a i 0 + A.app (z j) a i) - ((c' j : R) * M a i 0 + A.app (z' j) a i) =
          M.app (fun _ => ((c j - c' j : ℤ) : R)) a i + A.app (z j - z' j) a i := by
        simp only [Mat.app, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Fin.sum_univ_one, Int.cast_sub]; ring
      exact congrArg (· % _) (congrFun this k)).1
  rw [one_mul, Finset.card_range] at F
  refine le_trans ?_ F
  rw [uniformT, anyMat, mean_map, mean_map, ← mean_unif_congr (α := Fin 1 → Fin P.bind → Fin 1 → Ring P.q)
    (.piCongrRight fun _ => .piCongrRight fun _ => .funUnique _ _)]
  refine mean_ind_mono _ fun M _ e a i u hu => ?_
  dsimp only
  rw [zero_add, at'_of_lt _ (Finset.mem_range.1 hu), at'_of_lt _ (Finset.mem_range.1 hu), Subsingleton.elim a 0]
  exact bindCells_inj hP e j i _
end Vrf.Lattice.Altered
