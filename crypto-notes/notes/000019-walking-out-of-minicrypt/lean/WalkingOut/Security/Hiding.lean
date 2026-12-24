import WalkingOut.Codes.Circuits
import WalkingOut.Runs.Hybrids
import WalkingOut.Security.NoTrace
import WalkingOut.Security.Systematic

/-!
# The top level hides Alice's bit (Section 8.3)

This is the only use of the assumption. An answer at level 0 is a masked copy of `x₀ φ`, where `φ` is a mask followed by
a move if `a = 1`, and the identity if `a = 0`. For every invertible `φ`, such a copy looks like a code that is
unrelated to `x₀`. Nothing at this level is computed from an answer, so the answers can be changed one at a time.

Below, `s` is the size of a circuit that applies a fixed invertible matrix to a code.
-/

noncomputable section
namespace WalkingOut.Security
open Complexity Cryptography
open Fintype (card)
open scoped RightActions

/-- The reduction computes the requests and the answers, tests whether a code is systematic, and undoes one `φ`. -/
def reductionSize (F : Type) [Fintype F] [Bits F] (n k s : ℕ) : ℕ :=
  (k + 1) * s + (k + 1) * numMoves F n * s + (k * (k * len F) + 1) + s

section
variable {F : Type} [Field F] [Fintype F] {n : ℕ} (k : ℕ) [Fact (k ≤ n)] {D : ℕ}

/-- The base code `x₀`, and a masked copy of `x₀ φ`. -/
def maskedCopy (φ : GL (Fin n) F) : Law (Code F n k × Code F n k) :=
  law fun ((A, h) : _ × Mask F n) => (baseCode A, baseCode A <• φ <• h)

/-- The same for a list of matrices, with one base code and independent masks. -/
def maskedCopies (φ : Fin D → GL (Fin n) F) : Law (Code F n k × (Fin D → Code F n k)) :=
  law fun ((A, h) : _ × (Fin D → Mask F n)) => (baseCode A, fun i => baseCode A <• φ i <• h i)

variable {k} [Bits F] {S s : ℕ} {ε : ℝ} (acts : ∀ φ : GL (Fin n) F, HasCirc (fun x : Code F n k => x <• φ) s)
include acts

/-- `(x, x φ h) ≈ (x, x')` for a uniform code `x`, because `x φ` is uniform too. The reduction undoes `φ` on the first
code of its challenge. -/
theorem moved_code_looks_unrelated (assumption : DCE F n k (S + s) ε) (φ : GL (Fin n) F) :
    (law fun ((x, h) : Code F n k × Mask F n) => (x, x <• φ <• h)) ≈[S, ε] unif (Code F n k × Code F n k) := by
  let onFirst (Y : Type) : Equiv.Perm (Code F n k × Y) := (MulAction.toPerm (MulOpposite.op φ)).prodCongr (.refl Y)
  have undo : HasCirc (onFirst (Code F n k)).symm (s + 0) :=
    ((acts φ⁻¹).comp_proj IsProj.id.fst).prodMk IsProj.id.snd.hasCirc
  have fooled := (dce_iff.1 assumption).map undo le_rfl
  rw [unif_map, law_bijective (Equiv.bijective _), law_map, ← law_equiv (onFirst (Mask F n))] at fooled
  simpa [onFirst] using fooled

variable [Faithful F] (field : 3 ≤ card F)
include field

/-- **One answer.** A masked copy of `x φ` looks like one of `x ψ`, since both look unrelated to `x`. This costs `2ε`
for a uniform code, and twice that for a base code. -/
theorem one_answer (assumption : DCE F n k (S + (k * (k * len F) + 1) + s) ε) (φ ψ : GL (Fin n) F) :
    maskedCopy k φ ≈[S, 4 * ε] maskedCopy k ψ := by
  have unrelated := moved_code_looks_unrelated acts assumption
  have alike := (unrelated φ).trans (unrelated ψ).symm
  exact (indist_on_base_codes field (· <• φ <• ·) (· <• ψ <• ·) alike).mono le_rfl (by linarith)

/-- **Many answers** are changed one at a time. The reduction computes the others from `x₀`, with their masks wired
in. -/
theorem many_answers (assumption : DCE F n k (S + D * s + (k * (k * len F) + 1) + s) ε) (φ ψ : Fin D → GL (Fin n) F) :
    maskedCopies k φ ≈[S, D * (4 * ε)] maskedCopies k ψ := by
  have size (φ : GL (Fin n) F) (h : Mask F n) : HasCircWith noGates (fun x : Code F n k => x <• φ <• h) s :=
    ((acts (φ * h.toGL)).congr fun x => op_smul_op_smul x φ h.toGL).with
  exact indistWith_noGates.1 <| indist_given (z := baseCode) (fun i => size (φ i)) (fun i => size (ψ i)) fun i =>
    indistWith_noGates.2 (one_answer acts field assumption (φ i) (ψ i))

/-- With the masks `g` on the requests fixed, the transcript at level 0 is built from `(L + 1) |U|` masked copies. -/
theorem top_is_hidden (assumption : DCE F n k (S + reductionSize F n k s) ε) (g : Fin (k + 1) → Mask F n) :
    (law fun (A, h) => idealView true 0 (A, g, h)) ≈[S, 4 * (k + 1) * numMoves F n * ε]
      law fun (A, h) => idealView false 0 (A, g, h) := by
  -- Number the places `(t, u)` of the answers.
  let D := (k + 1) * numMoves F n
  have place : Fin D ≃ Fin (k + 1) × MoveIndex F n :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod, card_moveIndex, Fintype.card_fin, Fintype.card_fin])
  let φ (a : Bool) (i : Fin D) : GL (Fin n) F := if a then (g (place i).1).toGL * move (place i).2 else 1
  have answers : maskedCopies k (φ true) ≈[S + (k + 1) * s, D * (4 * ε)] maskedCopies k (φ false) :=
    many_answers acts field (assumption.mono (by simp only [reductionSize, D]; omega) le_rfl) _ _
  -- The requests are computed from the base code.
  let build (x : Code F n k × (Fin D → Code F n k)) : CodeTranscript F n k :=
    (x.1, fun t => (x.1 <• g t, fun u => x.2 (place.symm (t, u))))
  have size : HasCirc build (0 + card (Fin (k + 1)) * (s + 0)) := IsProj.id.fst.hasCirc.prodMk <| .pi_const fun t =>
    ((acts (g t).toGL).comp_proj IsProj.id.fst).prodMk (IsProj.hasCirc (by fun_prop))
  have built (a : Bool) : (law fun (A, h) => idealView a 0 (A, g, h)) = (maskedCopies k (φ a)).map build := by
    let renumber : (Fin D → Mask F n) ≃ AliceMasks F n k := (place.arrowCongr (.refl _)).trans (Equiv.curry ..)
    rw [← law_equiv ((Equiv.refl _).prodCongr renumber)]
    refine law_congr fun (A, h) => ?_
    cases a <;> simp [idealView, build, renumber, φ, Code.smul_mask, mul_smul]
  rw [built, built]
  exact (answers.map size (by simp)).mono le_rfl (by push_cast [D]; linarith)

end

/-- The whole reduction has size `poly(n, q)`. -/
theorem reduction_is_polynomial : ∃ c, ∀ p : Parameters, ∃ s,
    (∀ φ : GL (Fin p.n) p.F, HasCirc (fun x : Code p.F p.n p.k => x <• φ) s) ∧
      reductionSize p.F p.n p.k s ≤ p.size ^ c := by
  obtain ⟨d, acts⟩ := (Parameters.hasCirc fun p (φ : GL (Fin p.n) p.F) (x : Code p.F p.n p.k) => x <• φ).exists
  obtain ⟨c, small⟩ := (Parameters.le_pow (fun p => reductionSize p.F p.n p.k (p.size ^ d))
    (PTime.pbound (by unfold reductionSize numMoves; ptime))).exists
  exact ⟨c, fun p => ⟨_, acts p, small p⟩⟩

/-- **Lemma 8.4 (hiding at level 0).** Even given the masks on the requests, no small circuit tells `a = 1` from
`a = 0`. -/
theorem hiding_at_level_zero : ∃ c : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F] (n k S : ℕ) (ε : ℝ)
    [Fact (k < n)], 3 ≤ card F → DCE F n k (S + (n + card F + len F) ^ c) ε →
      (law fun ω : Omega F n k => (idealView true 0 ω, ω.2.1)) ≈[S, 4 * (k + 1) * numMoves F n * ε]
        law fun ω : Omega F n k => (idealView false 0 ω, ω.2.1) := by
  obtain ⟨c, polynomial⟩ := reduction_is_polynomial
  refine ⟨c, fun F _ _ _ _ n k S ε _ field assumption => ?_⟩
  obtain ⟨s, acts, small⟩ := polynomial { F, n, k, lam := 0 }
  have hidden := top_is_hidden acts field (assumption.mono (Nat.add_le_add_left small S) le_rfl)
  -- Draw the masks on the requests first, and wire them into the distinguisher.
  rw [law_left_comm, law_left_comm fun ω : Omega F n k => (idealView false 0 ω, ω.2.1)]
  exact .law_prod fun g => (hidden g).map_proj (f := (·, g)) (by fun_prop)

end WalkingOut.Security
