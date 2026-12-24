import Unlinkability.CompilationExamples
import CosetLeafHiding.SaltedChallenges
/-! What the real runs show: opened leaves verify, and plain salts (T = 0) lose. -/
set_option linter.unusedSectionVars false
namespace HashProofs.CompileCore
open Finset HashProofs.AdaptiveIndist Classical

section
variable {J M V K K0 Z W Ω : Type*} [Fintype K0] [Fintype J] [DecidableEq J] [AddCommGroup M]
  [Fintype M] [Fintype V] [Fintype K] [Fintype Z] [DecidableEq Z] [DecidableEq V] [Nonempty V]
  [Nonempty K] [Fintype Ω] [Nonempty Ω] {T : K0 → V → M} {key : J → K → K0} {h : J → M × V → Z}
  {opened : W → J → Bool} {ans : W → J → M}

theorem Prover.real_const (P : Prover T key h opened ans Ω) (φ) (c : ℝ)
    (H : ∀ k r s, φ k (P.D k r s) (P.view k r (P.D k r s))
      (mask (opened (P.view k r (P.D k r s))) s) = c) : P.real φ = c := by
  have := cardV_pos (V := K); have := cardV_pos (V := Ω); have := cardV_pos (V := J → V)
  simp only [Prover.real, H, sum_const, card_univ, nsmul_eq_mul]; field_simp

/-- the real output holds the salt of each opened leaf, and it gives that leaf's digest -/
theorem Prover.real_verifies (P : Prover T key h opened ans Ω) :
    P.real (fun k d v t => if ∀ j, opened v j →
      ∃ s, t j = some s ∧ h j (ans v j + T (key j k) s, s) = d j then 1 else 0) = 1 :=
  P.real_const _ _ fun k r s => if_pos fun j hj =>
    ⟨s j, by simp [mask, hj], by rw [P.hans k r _ j hj]; exact (P.hD k r s _).mp rfl j⟩
end

theorem seq_last {O : Type*} (P : List O → (O → ℝ) → ℝ) (hP : ∀ l, IsEx (P l)) (φ : List O → ℝ)
    (m : ℕ) (c : ℝ) (H : ∀ l, l.length = m → P l (fun o => φ (o :: l)) = c) :
    ∀ j l, l.length + j = m → seq P (j + 1) l φ = c
  | 0, l, e => H l e
  | j + 1, l, e => by
    have := (hP l).aff c 0 fun _ => 0
    rw [seq]
    simp only [fun o => seq_last P hP φ m c H j (o :: l) (by simp; omega)]
    simpa using this

variable {M V : Type} [AddCommGroup M] [Fintype M] [DecidableEq M] [Fintype V] [Nonempty V]
  [DecidableEq V]

/-- The leaves r and r + w under plain salts and the hash that outputs the leaf: the test
"a view is shown, and the digests differ by w" accepts w always and w' never. -/
theorem plain_salt_loses (H : Unit → (Bool → M) → List M → Bool) (w w' : M) (hw : w' ≠ w) :
    let run := fun u => ((ex1 u).attempts (fun (_ : Unit) (_ : V) => 0) (fun _ k => k)
      (fun (_ : Unit) _ => Prod.fst) (fun _ => ex1_causal H) (by simp) (fun _ => True)
      (fun _ _ => rfl)).real fun _ d v _ =>
        if (v ()).isSome ∧ d ((), true) - d ((), false) = w then 1 else 0
    run w = 1 ∧ run w' = 0 := by
  have D : ∀ (u : M) k r s, ((ex1 u).attempts (fun (_ : Unit) (_ : V) => 0) (fun _ k => k)
      (fun (_ : Unit) _ => Prod.fst) (fun _ => ex1_causal H) (by simp) (fun _ => True)
      (fun _ _ => rfl)).D k r s = fun j => share u (r j.1) j.2 := fun u k r s =>
    (Prover.hD _ k r s _).mpr fun j => add_zero _
  refine ⟨Prover.real_const _ _ _ fun k r s => ?_, Prover.real_const _ _ _ fun k r s => ?_⟩
  · rw [D, if_pos ⟨rfl, by simp [share]⟩]
  · rw [D, if_neg fun e => hw (by simpa [share] using e.2)]

/-- the same leaves, with no opening -/
def shares (w : M) : IOP1 (Msg := Unit) M (fun _ (_ : Bool) => false) (fun _ _ => (0 : M)) M where
  msg _ _ := ()
  leaf r j := share w r j
  leaf_uniform j g := by rw [share_sum]
  hans _ _ _ h := by simp at h

/-- The same in the sequential game: only the last of m + 1 requests uses w, and only its
challenge is tested. -/
theorem plain_salt_loses_late (m : ℕ) (w : M) (hw : w ≠ 0) :
    let run := fun u => seq (fun l => (shares (if l.length = m then u else 0)).real
      (fun (_ : Unit) (_ : V) => 0) (fun _ k => k) (fun _ => Prod.fst)
      (fun _ d _ _ => d true - d false) 1 fun _ => True) (m + 1) [] fun l =>
        if (l.head?.bind fun o => o.2.2.map fun v => v.1.2) = some [w] then 1 else 0
    run w = 1 ∧ run 0 = 0 := by
  constructor <;> refine seq_last _ (fun l => IOP1.real_isEx _ _ _ _ _ _ _) _ m _ (fun l e => ?_) m []
    (by simp)
  · simp [IOP1.real, outOf, run, shares, share, e]
  · simp [IOP1.real, outOf, run, shares, share, hw.symm]
end HashProofs.CompileCore
#print axioms HashProofs.CompileCore.Prover.real_verifies
#print axioms HashProofs.CompileCore.plain_salt_loses
#print axioms HashProofs.CompileCore.plain_salt_loses_late
