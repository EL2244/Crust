import Shared.Probability.Basic
import Shared.Probability.Independence

/-!
# Independent cells

An oracle is determined by a table of independent random cells. There are infinitely many cells, of which only finitely
many are random in any one argument. So we work with laws on tables that do not change when any set of cells is drawn
again.
-/

noncomputable section
namespace EvaluationWithoutOT
variable {ι κ V α β : Type}

/-- The cells are independent under `μ`: those of any set `T` may be taken from a second table. -/
def IndepCells (μ : Law (ι → V)) : Prop :=
  ∀ (T : Set ι) [∀ i, Decidable (i ∈ T)] (φ : (ι → V) → ℝ), (μ.ex fun x => μ.ex fun y => φ (T.piecewise y x)) = μ.ex φ

open Classical in
/-- The cells in `C` are independent with the laws `ν`. The others have the default value, which for numbers is zero. -/
def randomCells [Inhabited V] (C : Finset ι) (ν : ι → Law V) : Law (ι → V) :=
  (Law.pi fun i : C => ν i).map fun x i => if h : i ∈ C then x ⟨i, h⟩ else default

theorem indepCells_randomCells [Inhabited V] (C : Finset ι) (ν : ι → Law V) : IndepCells (randomCells C ν) := by
  intro T _ φ
  simp only [randomCells, Law.ex_map]
  conv_rhs => rw [← Law.pi_resample (fun i : C => ν i) fun i => i.1 ∈ T]
  simp only [Law.ex_bind, Law.ex_map]
  refine Law.ex_congr _ fun x => Law.ex_congr _ fun y => congrArg φ (funext fun i => ?_)
  simp only [Set.piecewise]
  split_ifs <;> rfl

theorem randomCells_map_of_mem [Inhabited V] {C : Finset ι} (ν : ι → Law V) {i : ι} (h : i ∈ C) :
    (randomCells C ν).map (· i) = ν i := by
  simp [randomCells, h]

theorem randomCells_map_of_notMem {C : Finset ι} (ν : ι → Law ℕ) {i : ι} (h : i ∉ C) :
    (randomCells C ν).map (· i) = .pure 0 := by
  simp [randomCells, h]

/-- Finitely many cells can be given any laws. -/
theorem exists_indepCells [Nonempty V] (C : Finset ι) (ν : ι → Law V) :
    ∃ μ : Law (ι → V), IndepCells μ ∧ ∀ i ∈ C, μ.map (· i) = ν i := by
  inhabit V
  exact ⟨_, indepCells_randomCells C ν, fun _ => randomCells_map_of_mem ν⟩

namespace IndepCells
variable {μ ν : Law (ι → V)} {T : Set ι}

/-- Functions of disjoint sets of cells may be evaluated on two independent tables. -/
theorem ex_split (h : IndepCells μ) {f : (ι → V) → α} {g : (ι → V) → β} (hf : DependsOn f T) (hg : DependsOn g Tᶜ)
    (φ : α → β → ℝ) : (μ.ex fun x => φ (f x) (g x)) = μ.ex fun x => μ.ex fun y => φ (f x) (g y) := by
  classical
  rw [← h T, Law.ex_comm]
  refine Law.ex_congr _ fun x => Law.ex_congr _ fun y => ?_
  rw [hf (T.piecewise_eqOn x y), hg (T.piecewise_eqOn_compl x y)]

theorem indep (h : IndepCells μ) {f : (ι → V) → α} {g : (ι → V) → β} (hf : DependsOn f T) (hg : DependsOn g Tᶜ) :
    μ.Indep f g :=
  Law.ext' fun φ => by simpa [Law.ex_prod] using h.ex_split hf hg fun a b => φ (a, b)

theorem pr_and (h : IndepCells μ) {E F : (ι → V) → Prop} (hE : DependsOn E T) (hF : DependsOn F Tᶜ) :
    (μ.pr fun x => E x ∧ F x) = μ.pr E * μ.pr F :=
  (h.indep hE hF).pr_and id id

/-- Events on pairwise disjoint sets of cells are independent. -/
theorem pr_forall (h : IndepCells μ) (s : Finset κ) {E : κ → (ι → V) → Prop} {T : κ → Set ι}
    (dep : ∀ k ∈ s, DependsOn (E k) (T k)) (disj : ∀ k ∈ s, ∀ l ∈ s, ∀ i, i ∈ T k → i ∈ T l → k = l) :
    (μ.pr fun x => ∀ k ∈ s, E k x) = ∏ k ∈ s, μ.pr (E k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, ← ih (fun l hl => dep l (by simp [hl]))
      fun a ha b hb => disj a (by simp [ha]) b (by simp [hb]), ← h.pr_and (dep k (by simp))]
    · simp
    · refine fun x y e => propext (forall₂_congr fun l hl => Eq.to_iff (dep l (by simp [hl]) fun i hi => e i ?_))
      exact fun hi' => hk (disj k (by simp) l (by simp [hl]) i hi' hi ▸ hl)

/-- Two independent tables may exchange any set of cells. -/
theorem ex_swap (h : IndepCells μ) (T : Set ι) [∀ i, Decidable (i ∈ T)] (φ : (ι → V) → (ι → V) → ℝ) :
    (μ.ex fun x => μ.ex fun y => φ (T.piecewise y x) (T.piecewise x y)) = μ.ex fun x => μ.ex fun y => φ x y := by
  have split (ψ : (ι → V) → (ι → V) → ℝ) : (μ.ex fun x => μ.ex fun y => ψ x y) =
      μ.ex fun a => μ.ex fun c => μ.ex fun b => μ.ex fun d => ψ (T.piecewise b a) (T.piecewise d c) := by
    rw [← h T]
    refine Law.ex_congr _ fun a => ?_
    rw [Law.ex_comm μ μ fun c b => μ.ex fun d => ψ (T.piecewise b a) (T.piecewise d c)]
    exact Law.ex_congr _ fun b => (h T _).symm
  have twice (a b c d : ι → V) : T.piecewise (T.piecewise d c) (T.piecewise b a) = T.piecewise d a :=
    funext fun i => by by_cases hi : i ∈ T <;> simp [hi]
  rw [split, split φ]
  simp only [twice]
  exact Law.ex_congr _ fun a => Law.ex_congr _ fun c => Law.ex_comm ..

/-- Functions of disjoint blocks of cells are independent. -/
theorem blocks (h : IndepCells μ) (f : κ → (ι → V) → α) (T : κ → Set ι) (dep : ∀ k, DependsOn (f k) (T k))
    (disj : ∀ k l i, i ∈ T k → i ∈ T l → k = l) : IndepCells (μ.map fun x k => f k x) := by
  classical
  intro K _ φ
  simp only [Law.ex_map]
  rw [← h (⋃ k ∈ K, T k) fun x => φ fun k => f k x]
  refine Law.ex_congr _ fun x => Law.ex_congr _ fun y => congrArg φ (funext fun k => ?_)
  have mem (i : ι) (hi : i ∈ T k) : i ∈ ⋃ k ∈ K, T k ↔ k ∈ K :=
    Set.mem_iUnion₂.trans ⟨fun ⟨l, hl, hi'⟩ => disj l k i hi' hi ▸ hl, fun hk => ⟨k, hk, hi⟩⟩
  rw [Set.piecewise]
  split_ifs with hk <;> exact dep k fun i hi => by simp only [Set.piecewise, mem i hi, hk, ite_true, ite_false]

/-- Any part of the table has independent cells. -/
theorem comp (h : IndepCells μ) {e : κ → ι} (he : Function.Injective e) : IndepCells (μ.map fun x k => x (e k)) :=
  h.blocks (fun k x => x (e k)) (fun k => {e k}) (fun _ _ _ same => same _ rfl) fun _ _ _ hk hl => he (hk.symm.trans hl)

/-- The law is determined by the laws of the single cells. -/
theorem ext (hμ : IndepCells μ) (hν : IndepCells ν) (same : ∀ i, μ.map (· i) = ν.map (· i)) : μ = ν := by
  classical
  refine Law.ext_pr fun a => ?_
  -- Finitely many cells tell `a` from every other table that can occur.
  have (s : Finset (ι → V)) : ∃ C : Finset ι, ∀ x ∈ s, (∀ i ∈ C, x i = a i) → x = a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨∅, by simp⟩
    | insert x s _ ih =>
      obtain ⟨C, hC⟩ := ih
      by_cases hx : x = a
      · exact ⟨C, by simpa [hx] using hC⟩
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
        refine ⟨insert i C, fun y hy e => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hy
        exacts [absurd (e i (by simp)) hi, hC y hy fun j hj => e j (by simp [hj])]
  obtain ⟨C, hC⟩ := this (μ.support ∪ ν.support)
  have formula (ρ : Law (ι → V)) (hρ : IndepCells ρ) (sub : ρ.support ⊆ μ.support ∪ ν.support) :
      ρ.pr (· = a) = ∏ i ∈ C, (ρ.map (· i)).pr (· = a i) := by
    simp only [Law.pr_map]
    rw [← hρ.pr_forall C (T := fun i => {i}) (fun i _ x y e => by simp only [e i rfl]) (by simp)]
    exact ρ.pr_congr_support fun x hx => ⟨fun e => by simp [e], hC x (sub hx)⟩
  rw [formula μ hμ Finset.subset_union_left, formula ν hν Finset.subset_union_right]
  simp only [same]

end IndepCells
end EvaluationWithoutOT
