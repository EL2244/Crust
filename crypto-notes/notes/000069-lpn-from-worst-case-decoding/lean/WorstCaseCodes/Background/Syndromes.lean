import Shared.Cryptography.Noise.LPN

/-!
# LPN as a search problem about syndromes

If LPN is hard, then it is hard to find noise `z` from `H z`, for a wide uniform matrix `H`. The shared library shows that
`H z` looks uniform. A circuit that found `z` could check its answer on one more row, and so tell the difference.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Cryptography.Noise Matrix

variable {n k t g S T : ℕ} {τ ε : ℝ}

/-- A uniform row exposes a wrong answer half of the time. -/
private theorem pr_exposed (answer z : Str n) :
    ((unif (Str n)).pr fun row => row ⬝ᵥ answer + row ⬝ᵥ z = 1) = if answer = z then 0 else 1 / 2 := by
  split_ifs with right
  · exact Law.pr_eq_zero _ fun row => by simp [right, LinearBits.add_self]
  · simpa using pr_eq_of_unif (Noise.law_dotProduct (s := answer + z) (mt LinearBits.add_eq_zero.1 right)) 1

theorem syndrome_search_of_decision {χ : Law (Str n)} (h : Pseudorandom ((syndromeDecoding (t + 1) χ).map Prod.fst) T ε)
    (size : S + 2 * n + 1 ≤ T) : Unpredictable (syndromeDecoding t χ) S (2 * ε) := by
  intro D hD
  let test (p : Matrix (Fin (t + 1)) (Fin n) F2 × Str (t + 1)) : F2 :=
    p.1 0 ⬝ᵥ D (p.1.submatrix Fin.succ id, Fin.tail p.2) + p.2 0
  have circuit : HasCirc test T := by
    have p := IsProj.id (α := Matrix (Fin (t + 1)) (Fin n) F2 × Str (t + 1))
    exact ((ringCirc_F2.dotProduct ((IsProj.pi (isProj_entry p.fst 0)).hasCirc (s := 0))
      (hD.comp_proj ((p.fst.submatrix Fin.succ id).prodMk p.snd.tail))).add
      (((IsProj.apply 0).comp p.snd).hasCirc (s := 0))).mono (by simpa using size)
  have split : (law fun p : Matrix (Fin t) (Fin n) F2 × Str n => (of (Fin.cons p.2 p.1) : Matrix (Fin (t + 1)) _ F2))
      = unif _ := law_bijective (Function.bijective_iff_has_inverse.2
    ⟨fun H => (H.submatrix Fin.succ id, H 0), fun _ => rfl, fun H => Fin.cons_self_tail (α := fun _ => Str n) H⟩)
  have real : (((syndromeDecoding (t + 1) χ).map Prod.fst).pr fun p => test p = 1) =
      (syndromeDecoding t χ).ex fun p => if D p.1 = p.2 then 0 else 1 / 2 := by
    simp only [syndromeDecoding, ← split, ← pr_exposed, Law.pr_eq, Law.ex_map, Law.ex_bind, ex_law, ex_unif_pair]
    exact Law.ex_congr _ fun H => Law.ex_comm _ χ _
  have uniform : ((unif _).pr fun p => test p = 1) = 1 / 2 := by
    refine (pr_eq_of_unif (Y := test) (law_prod_const fun H => ?_) 1).trans (by simp)
    rw [law_finCons]
    refine ((unif F2).bind_comm (unif (Str t)) fun b y => .pure (test (H, Fin.cons b y))).trans ?_
    exact (Law.bind_congr _ fun y => law_add_left (H 0 ⬝ᵥ D (H.submatrix Fin.succ id, y))).trans (Law.bind_const _ _)
  have advantage := h test circuit
  rw [real, uniform, Law.ex_ite] at advantage
  linarith [(abs_le.1 advantage).1]

theorem syndrome_search_of_lpn (hard : (lpn k n τ).DecisionHard T ε) (enough : k + (t + 1) + 2 * g ≤ n)
    (size : S + 2 * n + 1 + 4 * n ^ 3 + 32 * n ^ 5 ≤ T) :
    Unpredictable (syndromeDecoding t (bernoulliBits (Fin n) τ)) S (2 * (ε + 3 / 2 ^ g)) :=
  syndrome_search_of_decision (syndrome_pseudorandom hard enough size) le_rfl

end WorstCaseCodes
