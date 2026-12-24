import LossyFunctions.Meter.Program
import LossyFunctions.Meter.Halves
import LossyFunctions.Meter.Assembly
import LossyFunctions.Meter.Polarized
import LossyFunctions.Setting.Permutations

/-!
# The two modes of the claw-free function are indistinguishable

An attacker who told them apart would give a meter, and the meter would decide a hard problem.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime Meter

variable [Regime] [Attackers] [HasGenerator] {u n s k : Scale} {P : PermutableFamily} {α : Type} [Coded α] [Nonempty α]
  {A : PromiseProblem α}

omit [Attackers] [HasGenerator] in
/-- An input consists of the index of a row, of `ℓ` bits, and a much longer position. -/
theorem Meter.exists_rows {ℓ : Scale} (ℓn : ℓ ≪ n) : ∃ v : Scale, ℓ ≪ v ∧ v ≤ n ∧ ∀* i, n i = ℓ i + v i := by
  have large (e : ℕ) : ∀* i, ℓ i ^ e ≤ n i - ℓ i :=
    (Poly.le (f := fun i => ℓ i ^ e + ℓ i) (by small) ℓn).mono fun _ _ => by omega
  exact ⟨.between ℓ n (fun i => n i - ℓ i) ((large 1).mono fun i h => ⟨by simpa using h, Nat.sub_le _ _⟩), large,
    Scale.le_def.2 (.of_forall fun _ => Nat.sub_le _ _),
    (Scale.le_def.1 ℓn.le).mono fun _ h => (Nat.add_sub_cancel' h).symm⟩

/-- An observer that notices neither swaps within a half nor the names of the values cannot tell Disj from Same. -/
theorem modeTable_alike (un : u ≪ n) (ns : n ≪ s) (polarizable : A.Polarizable) (hard : HardAt u A) {N : Index → ℕ}
    (hN : Poly s N) (room : ∀* i, 9 * n i ≤ N i) {F : ∀ i, (Bool × Str (n i) → Str (N i)) → ℝ} (hF : Observer s F)
    (swaps : BlindToSwapsInHalves s F) (names : BlindToNames s F) :
    Alike (fun i => F i (modeTable (N i) true)) fun i => F i (modeTable (N i) false) := by
  obtain ⟨ℓ, uℓ, ℓn⟩ := un.exists_between
  obtain ⟨w, uw, wℓ⟩ := uℓ.exists_between
  obtain ⟨v, ℓv, vn, rows⟩ := exists_rows ℓn
  obtain ⟨m, m', D, hD, far, close⟩ := exists_polarized polarizable uℓ.le
  -- The observer gives a test, the test gives a meter, and the meter has no noticeable range.
  obtain ⟨Ψ, meter⟩ := exists_meter (Ω := fun i => (F2 × Str (m i) × Str (m' i)) × Str (3 * v i))
    (V := fun i => Str (m i + m' i) × Str (3 * v i)) uw wℓ.le ℓv (ns.of_le vn) (by small) (by small) fun Y _ _ short =>
      exists_test hF swaps names uℓ ℓv.le (vn.trans ns.le) hN rows (by
        filter_upwards [short, rows, room, Poly.le (f := fun i => 2 * (m i + m' i) + 6) (by small) ℓn]
          with i short _ _ _
        simp at short
        omega)
  exact (meter.alike wℓ ℓv.le hard D hD far close).symm.of_le_mul (.const 1) (by simp)

/-- **Proposition 9.1.** If a problem that can be polarized is hard, then no observer tells the two modes apart. -/
theorem modes_alike (un : u ≪ n) (nk : n ≪ k) (hP : P.Hides) (polarizable : A.Polarizable) (hard : HardAt u A)
    {F : ∀ i, (Str (n i + 1) → Str (clawLength (n i))) → ℝ} (hF : Observer k F) :
    Alike (fun i => (unif _).ex fun K => F i (clawProgram P true (n i) (k i) K))
      fun i => (unif _).ex fun K => F i (clawProgram P false (n i) (k i) K) := by
  obtain ⟨s, ns, sk⟩ := nk.exists_between
  have length (n : ℕ) : clawLength n = n * n + 4 * n + 4 := by rw [clawLength]; ring
  -- Read the table as two halves. Between the permutations, neither swaps nor names can be seen.
  let F' (i) (g : Bool × Str (n i) → Str (clawLength (n i))) := F i fun x => g (decide (x 0 = 1), Fin.tail x)
  have hF' : Observer k F' := fun g _ => hF _ (by small)
  obtain ⟨observer, swaps, names⟩ := blind_scrambled_halves (m := fun i => clawLength (n i) - 1) (F := F')
    (hP.isPermutable (m := n) sk (by small)) (hP.isPermutable (m := fun i => clawLength (n i)) sk (by small))
    sk.le (by small) (.of_forall fun i => by rw [length]; omega) hF'
  have room : ∀* i, 9 * n i ≤ clawLength (n i) - 1 := ((Poly.const 5).le un).mono fun i h => by
    have := Nat.mul_le_mul_right (n i) h
    rw [length]
    omega
  have program (i disjoint) : ((unif _).ex fun K => F i (clawProgram P disjoint (n i) (k i) K)) =
      permuteHalves (fun i => P.perm (k i) (n i))
        (permuteOutputs (fun i => P.perm (k i) (clawLength (n i))) F' fun i => clawLength (n i) - 1)
        i (modeTable _ disjoint) := by
    refine (ex_unif_pair _).trans (Law.ex_congr _ fun K => Law.ex_congr _ fun K' => congrArg (F i) (funext fun x => ?_))
    simp only [clawProgram, pairOfPermutations, modeTable]
    rw [fit_fit (.inl (by rw [length]; omega))]
    rcases F2.eq_zero_or_one (x 0) with h | h <;> simp [h]
  simp only [program]
  exact modeTable_alike un ns polarizable hard (by small) room observer swaps names

end LossyFunctions
