import DepthThree.Definitions
import Shared.Complexity.Boolean.DecisionTree
import Shared.Probability.Basic
import Shared.Probability.Fourier.Cube
import Shared.Probability.Part

/-!
# Solution sets of CNFs, subcubes, and correlation

The proofs describe a CNF of width `k` by its set of solutions, which they call `Narrow k`. They describe a subcube by
its set of free variables and one of its points.
-/

noncomputable section

namespace DepthThree

open Complexity ProofSystems Finset

variable {ι κ Ω : Type} {j k : ℕ}

/-! ## Narrow sets -/

/-- Every point outside `S` has `k` bits that prove it to be outside. These are the solution sets of the CNFs of width
`k` (`narrow_iff_cnf`). -/
def Narrow (k : ℕ) (S : (ι → Bool) → Prop) : Prop :=
  ∀ x, ¬S x → ∃ I : Finset ι, #I ≤ k ∧ ∀ y, (∀ i ∈ I, y i = x i) → ¬S y

namespace Narrow

variable {S T : (ι → Bool) → Prop}

theorem mono (h : Narrow j S) (le : j ≤ k) : Narrow k S :=
  fun x hx => (h x hx).imp fun _ hI => ⟨hI.1.trans le, hI.2⟩

theorem congr (h : Narrow k S) (iff : ∀ x, T x ↔ S x) : Narrow k T :=
  (funext fun x => propext (iff x) : T = S) ▸ h

theorem all {σ : Sort*} {S : σ → (ι → Bool) → Prop} (h : ∀ s, Narrow k (S s)) : Narrow k fun x => ∀ s, S s x := by
  intro x hx
  obtain ⟨s, hs⟩ := not_forall.1 hx
  exact (h s x hs).imp fun I hI => ⟨hI.1, fun y same hy => hI.2 y same (hy s)⟩

theorem and (hS : Narrow k S) (hT : Narrow k T) : Narrow k fun x => S x ∧ T x :=
  (all (S := fun b => cond b T S) (Bool.forall_bool.2 ⟨hS, hT⟩)).congr (by simp)

theorem of_dependsOn {I : Finset ι} (small : #I ≤ k) (h : DependsOn S I) : Narrow k S :=
  fun _ hx => ⟨I, small, fun _ same hy => hx ((h same).mp hy)⟩

theorem const (p : Prop) : Narrow k fun _ : ι → Bool => p :=
  of_dependsOn (I := ∅) (Nat.zero_le k) fun _ _ _ => rfl

/-- Substituting literals and constants for the variables does not increase the width. -/
theorem comp (h : Narrow k S) {φ : (κ → Bool) → ι → Bool} (hφ : ∀ i, HasDecisionTree (fun z => φ z i) 1) :
    Narrow k fun z => S (φ z) := by
  classical
  intro z hz
  obtain ⟨I, small, hI⟩ := h _ hz
  choose J one hJ using fun i => (hφ i).exists_certificate z
  refine ⟨I.biUnion J, (card_biUnion_le_card_mul I J 1 fun i _ => one i).trans (by omega), ?_⟩
  exact fun y same => hI _ fun i hi => hJ i y fun v hv => same v (mem_biUnion.2 ⟨i, hi, hv⟩)

end Narrow

/-- A clause depends only on its variables. -/
theorem exists_variables (C : Clause ι) : ∃ V : Finset ι, #V ≤ C.length ∧ DependsOn C.Holds V := by
  classical
  refine ⟨(C.map Prod.fst).toFinset, (List.toFinset_card_le _).trans (by simp), fun x y same => propext ?_⟩
  exact exists_congr fun l => and_congr_right fun hl => by rw [same _ (List.mem_toFinset.2 (List.mem_map_of_mem hl))]

variable [Fintype ι] [Fintype κ] {S T : (ι → Bool) → Prop} {g : (ι → Bool) → ℝ} {ε : ℝ}

theorem narrow_iff_cnf : Narrow k S ↔ ∃ F : CNF ι, F.WidthAtMost k ∧ F.Holds = S := by
  classical
  constructor
  · intro h
    choose I small hI using fun x : {x // ¬S x} => h x.1 x.2
    let C (x : {x // ¬S x}) : Clause ι := (I x).toList.map fun i => (i, !x.1 i)
    have fails (x y) : ¬(C x).Holds y ↔ ∀ i ∈ I x, y i = x.1 i := by
      simp only [Clause.Holds, not_exists, not_and, C, List.forall_mem_map, mem_toList]
      exact forall₂_congr fun i _ => by cases y i <;> cases x.1 i <;> simp
    refine ⟨univ.toList.map C, List.forall_mem_map.2 fun x _ => by simpa [C] using small x, funext fun y => propext ?_⟩
    simp only [CNF.Holds, List.forall_mem_map, mem_toList, mem_univ, true_implies]
    exact ⟨fun hy => by_contra fun out => (fails ⟨y, out⟩ y).2 (fun _ _ => rfl) (hy _),
      fun hy x => by_contra fun out => hI x y ((fails x y).1 out) hy⟩
  · rintro ⟨F, width, rfl⟩
    refine Narrow.all fun C => Narrow.all fun hC => ?_
    obtain ⟨V, small, hV⟩ := exists_variables C
    exact .of_dependsOn (small.trans (width C hC)) hV

/-! ## Correlation -/

theorem abs_sign_le {ι : Type} (f : (ι → 𝔽₂) → 𝔽₂) (x : ι → Bool) : |sign f x| ≤ 1 := (abs_bitSign _).le

theorem correlation_eq (g : (ι → Bool) → ℝ) (S : (ι → Bool) → Prop) [DecidablePred S] :
    correlation g S = |(unif (ι → Bool)).ex fun x => if S x then g x else 0| :=
  congrArg abs (Law.ex_congr _ fun x => by split_ifs <;> rfl)

theorem correlation_congr (h : ∀ x, S x ↔ T x) : correlation g S = correlation g T :=
  congrArg _ (funext fun x => propext (h x))

theorem bddAbove_correlation (g : (ι → Bool) → ℝ) (S : Ω → (ι → Bool) → Prop) :
    BddAbove (Set.range fun t => correlation g (S t)) :=
  (Finite.bddAbove_range (correlation g)).mono (Set.range_comp_subset_range S (correlation g))

theorem correlation_le_pr (hg : ∀ x, |g x| ≤ 1) (S : (ι → Bool) → Prop) : correlation g S ≤ (unif (ι → Bool)).pr S :=
  (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun x => by split_ifs <;> simp [hg])

theorem Narrow.correlation_le (h : Narrow k S) (g : (ι → Bool) → ℝ) : correlation g S ≤ cnfCorrelation k g := by
  obtain ⟨F, width, rfl⟩ := narrow_iff_cnf.1 h
  exact le_ciSup (bddAbove_correlation g fun F : {F : CNF ι // F.WidthAtMost k} => F.1.Holds) ⟨F, width⟩

theorem cnfCorrelation_le (h : ∀ S, Narrow k S → correlation g S ≤ ε) : cnfCorrelation k g ≤ ε :=
  have : Nonempty {F : CNF ι // F.WidthAtMost k} := ⟨⟨[], nofun⟩⟩
  ciSup_le fun F => h _ (narrow_iff_cnf.2 ⟨F.1, F.2, rfl⟩)

theorem abs_ex_le_cnfCorrelation (k : ℕ) (g : (ι → Bool) → ℝ) : |(unif (ι → Bool)).ex g| ≤ cnfCorrelation k g := by
  simpa [correlation] using (Narrow.const (k := k) True).correlation_le g

theorem cnfCorrelation_le_one (hg : ∀ x, |g x| ≤ 1) : cnfCorrelation k g ≤ 1 :=
  cnfCorrelation_le fun S _ => (correlation_le_pr hg S).trans (Law.pr_le_one _ _)

section Averaging

variable {μ : Law Ω} {φ : Ω → (κ → Bool) → ι → Bool}

/-- If a uniform point of a random subcube is uniform, a correlation is at most the mean of those on the subcubes. -/
theorem correlation_le_ex (uniform : unif (ι → Bool) = μ.bind fun ω => law (φ ω)) (g : (ι → Bool) → ℝ)
    (S : (ι → Bool) → Prop) :
    correlation g S ≤ μ.ex fun ω => correlation (fun z => g (φ ω z)) fun z => S (φ ω z) := by
  rw [correlation, uniform]
  exact μ.abs_ex_le _

theorem cnfCorrelation_le_ex (uniform : unif (ι → Bool) = μ.bind fun ω => law (φ ω))
    (hφ : ∀ ω i, HasDecisionTree (fun z => φ ω z i) 1) (g : (ι → Bool) → ℝ) :
    cnfCorrelation k g ≤ μ.ex fun ω => cnfCorrelation k fun z => g (φ ω z) :=
  cnfCorrelation_le fun S hS =>
    (correlation_le_ex uniform g S).trans (μ.ex_mono fun ω => (hS.comp (hφ ω)).correlation_le _)

end Averaging

/-- **Inequality (7.2).** Keep the variables `e v` and fix the others at random. On average this can only increase the
correlation with CNFs. -/
theorem cnfCorrelation_le_ex_extend {e : κ → ι} (he : Function.Injective e) (g : (ι → Bool) → ℝ) :
    cnfCorrelation k g ≤ (unif (ι → Bool)).ex fun x => cnfCorrelation k fun z => g (Function.extend e z x) := by
  refine cnfCorrelation_le_ex (φ := fun x z => Function.extend e z x)
    (law_id.symm.trans ((isPart_extend he).law_eq fun x => x)) (fun x i => ?_) g
  by_cases h : ∃ v, e v = i
  · obtain ⟨v, rfl⟩ := h
    exact (HasDecisionTree.input v).congr fun z => he.extend_apply _ _ _
  · exact (HasDecisionTree.const (x i)).congr fun z => Function.extend_apply' _ _ _ h

/-! ## Subcubes

`P.piecewise y x` takes the variables in `P` from `y` and the others from `x`. As `y` varies, it ranges over the subcube
through `x` in which `P` is free. -/

variable [DecidableEq ι]

omit [Fintype ι] in
theorem hasDecisionTree_piecewise (P : Finset ι) (x : ι → Bool) (i : ι) :
    HasDecisionTree (fun y => P.piecewise y x i) 1 := by
  unfold piecewise
  split_ifs
  exacts [.input i, .const _]

omit [Fintype ι] in
theorem fill_eq_piecewise (P : Finset ι) (x : ι → Bool) :
    Restriction.fill (fun i => if i ∈ P then none else some (x i)) = (P.piecewise · x) := by
  funext y i
  by_cases h : i ∈ P <;> simp [Restriction.fill, piecewise, h]

theorem unif_eq_bind_piecewise (P : Finset ι) :
    unif (ι → Bool) = (unif (ι → Bool)).bind fun x => law (P.piecewise · x) :=
  (law_piecewise (K := fun _ : ι => Bool) (· ∈ P)).symm.trans (law_prod _)

theorem ex_piecewise (P : Finset ι) (φ : (ι → Bool) → ℝ) :
    ((unif (ι → Bool)).ex fun x => (unif (ι → Bool)).ex fun y => φ (P.piecewise y x)) = (unif (ι → Bool)).ex φ :=
  (congrArg (·.ex φ) (unif_eq_bind_piecewise P)).symm

end DepthThree
