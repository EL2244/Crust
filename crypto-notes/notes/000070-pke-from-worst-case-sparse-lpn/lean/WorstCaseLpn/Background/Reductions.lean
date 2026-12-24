import Shared.Complexity.Bits.Renaming
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.Definitions.Algorithms
import Shared.Cryptography.Indist

/-! # Rules for circuits and for reductions between search problems -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography

variable {X X' Y Y' Ω : Type} [Bits X] [Bits X'] [Bits Y] [Bits Y'] {S S' s t : ℕ} {p ε : ℝ} {μ ν : Law (X × Y)}

theorem hasCirc_apply {ι : Type} [Finite ι] {f : X → ι → Y} (hf : HasCirc f s) (i : ι) : HasCirc (f · i) s :=
  (IsProj.apply i).comp_circ hf

theorem hasCirc_entry {n : ℕ} {M : X → Matrix (Fin n) (Fin n) F2} (hM : HasCirc M s) (i j : Fin n) : HasCirc (M · i j) s :=
  hasCirc_apply (hasCirc_apply (Y := Str n) hM i) j

theorem hasCirc_sum_mul {ι : Type} [Fintype ι] {f g : X → ι → F2} (hf : ∀ i, HasCirc (f · i) s) (hg : ∀ i, HasCirc (g · i) t) :
    HasCirc (fun x => ∑ i, f x i * g x i) (Fintype.card ι * (s + t + 2)) :=
  (HasCirc.sum Finset.univ fun i _ => (hf i).mul (hg i)).mono (by simp)

/-- The coins of a circuit may be arranged in any shape. -/
theorem hasRandomCirc_of_coins [AddCommGroup Ω] [Bits Ω] [LinearBits Ω] [Finite Ω] {g : X × Ω → Y} (small : HasCirc g S)
    (few : len Ω ≤ S) : HasRandomCirc (fun x => law fun ω => g (x, ω)) S :=
  let ⟨e, wires⟩ := exists_isRenaming Ω
  ⟨len Ω, few, fun q => g (q.1, e.symm q.2), small.comp_proj (IsProj.id.fst.prodMk (wires.proj_symm.comp IsProj.id.snd)),
    fun x => (law_equiv e.symm fun ω => g (x, ω)).symm⟩

/-- The coins of a reduction can be fixed, whether or not anybody can sample them. -/
theorem unpredictable_bind (coins : Law Ω) {μ : Ω → Law (X × Y)} (hard : ∀ ω ∈ coins.support, Unpredictable (μ ω) S p) :
    Unpredictable (coins.bind μ) S p :=
  fun A small => coins.ex_le_const_support fun ω possible => hard ω possible A small

/-- A reduction translates the instance by `f`, and translates the solution back. -/
theorem unpredictable_map (hard : Unpredictable μ S' p) {f : X → X'} {g : Y → Y'} {back : Y' → Y} (hf : HasCirc f s)
    (hback : HasCirc back t) (undo : ∀ y, back (g y) = y) (size : S + (s + t) ≤ S') :
    Unpredictable (μ.map fun q => (f q.1, g q.2)) S p := fun A small =>
  (μ.pr_mono fun q (found : A (f q.1) = g q.2) => (congrArg back found).trans (undo q.2)).trans
    (hard _ ((hback.comp (small.comp hf)).mono (by omega)))

/-- A test that is shown the solution can check the attacker's answer. -/
theorem unpredictable_of_indist [Faithful Y] (hard : Unpredictable μ S p) (alike : μ ≈[S + 2 * len Y, ε] ν) :
    Unpredictable ν S (p + ε) := fun A small => by
  classical
  have same := alike _ ((small.comp_proj (IsProj.id (α := X × Y)).fst).eqTest (IsProj.id.snd.hasCirc (s := 0)))
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not] at same
  linarith [hard A small, (abs_le.1 same).1]

end WorstCaseLpn
