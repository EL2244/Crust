import Lueck.Topology.Chains

/-!
# Acyclic carriers

Two Δ-sets that are put together from acyclic pieces in the same pattern have the same homology. Chain maps between
them, and homotopies, are built one dimension at a time, by filling in a cycle inside the smallest possible piece.
-/

noncomputable section

open Finsupp

namespace Lueck.DeltaSet

variable (A : DeltaSet) (k : Type) [Field k]

/-- The sum of the coefficients of a chain of vertices. -/
def augmentation : (A.Simplex 0 →₀ k) →ₗ[k] k := linearCombination k 1

/-- The cycles of reduced homology. -/
def reducedCycles : ∀ n, Submodule k (A.Simplex n →₀ k)
  | 0 => LinearMap.ker (A.augmentation k)
  | n + 1 => LinearMap.ker (A.boundary k n)

theorem augmentation_boundary (c : A.Simplex 1 →₀ k) : A.augmentation k (A.boundary k 0 c) = 0 := by
  suffices A.augmentation k ∘ₗ A.boundary k 0 = 0 from LinearMap.congr_fun this c
  ext
  simp [boundary_single, augmentation]

/-- The simplices in `S` have the homology of a point. -/
structure AcyclicOn (S : ∀ n, Set (A.Simplex n)) : Prop where
  nonempty : (S 0).Nonempty
  fill : ∀ n, ∀ z ∈ supported k k (S n), z ∈ A.reducedCycles k n →
    ∃ c ∈ supported k k (S (n + 1)), A.boundary k n c = z

variable {A k} in
theorem AcyclicOn.range {B : DeltaSet} (h : A.AcyclicOn k fun _ => .univ) (f : Hom A B)
    (injective : ∀ n, (f.map n).Injective) : B.AcyclicOn k fun n => .range (f.map n) := by
  have image (n) : supported k k (.range (f.map n)) = LinearMap.range ((f.chains k).map n) := by
    rw [← Set.image_univ, ← lmapDomain_supported, supported_univ, Submodule.map_top]; rfl
  refine ⟨⟨_, h.nonempty.some, rfl⟩, ?_⟩
  simp only [image]
  rintro n _ ⟨z, rfl⟩ cycle
  obtain ⟨c, -, rfl⟩ := h.fill n z (by simp) <| by
    obtain _ | n := n
    · simpa [reducedCycles, augmentation, Hom.chains] using cycle
    · exact mapDomain_injective (injective n) (((f.chains k).boundary_map n z).symm.trans cycle)
  exact ⟨_, ⟨c, rfl⟩, (f.chains k).boundary_map n c⟩

/-- A division of `A` into overlapping acyclic pieces, one for each element of `P`. The `span` of a simplex is the
smallest piece that contains it. -/
structure Carrier (P : Type) [Preorder P] where
  span {n} : A.Simplex n → P
  span_face {n} (i) (σ : A.Simplex (n + 1)) : span (A.face i σ) ≤ span σ
  acyclic (p) : A.AcyclicOn k fun _ => {σ | span σ ≤ p}

namespace Carrier

variable {A k} {B : DeltaSet} {P : Type} [Preorder P] (a : Carrier A k P) (b : Carrier B k P) {m n : ℕ}

/-- The chains in the piece `p`. -/
abbrev piece (p : P) (n : ℕ) : Submodule k (A.Simplex n →₀ k) := supported k k {σ | a.span σ ≤ p}

/-- The map sends every piece of `A` into the corresponding piece of `B`. -/
def Carries (f : (A.Simplex m →₀ k) →ₗ[k] B.Simplex n →₀ k) : Prop := ∀ p, ∀ c ∈ a.piece p m, f c ∈ b.piece p n

theorem carries_linearCombination {f : A.Simplex m → B.Simplex n →₀ k} (h : ∀ σ, f σ ∈ b.piece (a.span σ) n) :
    Carries a b (linearCombination k f) := fun _ _ hc => map_mem_of_supported _ hc fun σ hσ => by
  rw [linearCombination_single, one_smul]
  exact supported_mono (fun _ hτ => le_trans hτ hσ) (h σ)

theorem carries_boundary : Carries a a (A.boundary k n) :=
  a.carries_linearCombination a fun σ => sum_mem fun i _ => single_mem_supported _ _ (a.span_face i σ)

variable {a b} in
/-- A carried map whose values are cycles is the boundary of a carried map. -/
theorem Carries.lift {f : (A.Simplex m →₀ k) →ₗ[k] B.Simplex n →₀ k} (h : Carries a b f)
    (cycle : ∀ c, f c ∈ B.reducedCycles k n) : ∃ g, Carries a b g ∧ ∀ c, B.boundary k n (g c) = f c := by
  choose g inside fills using fun σ =>
    (b.acyclic (a.span σ)).fill n _ (h (a.span σ) (single σ 1) (single_mem_supported _ _ le_rfl)) (cycle _)
  have : B.boundary k n ∘ₗ linearCombination k g = f := by ext : 2; simp [fills]
  exact ⟨_, a.carries_linearCombination b inside, LinearMap.congr_fun this⟩

/-- There is a carried chain map that sends vertices to vertices. -/
theorem exists_chainMap : ∃ f : ChainMap A B k,
    (∀ n, Carries a b (f.map n)) ∧ ∀ c, B.augmentation k (f.map 0 c) = A.augmentation k c := by
  let Stage (n) := {f // Carries a b f ∧ ∀ c, f (A.boundary k n c) ∈ B.reducedCycles k n}
  obtain ⟨start, augmented⟩ : ∃ f : Stage 0, ∀ c, B.augmentation k (f.1 c) = A.augmentation k c := by
    choose vertex inside using fun σ : A.Simplex 0 => (b.acyclic (a.span σ)).nonempty
    have : B.augmentation k ∘ₗ linearCombination k (fun σ => single (vertex σ) 1) = A.augmentation k := by
      ext; simp [augmentation]
    exact ⟨⟨_, a.carries_linearCombination b fun σ => single_mem_supported _ 1 (inside σ),
      fun c => (LinearMap.congr_fun this _).trans (A.augmentation_boundary k c)⟩, LinearMap.congr_fun this⟩
  have step (n) (f : Stage n) : ∃ g : Stage (n + 1), ∀ c, B.boundary k n (g.1 c) = f.1 (A.boundary k n c) := by
    have : Carries a b (f.1 ∘ₗ A.boundary k n) := fun p c hc => f.2.1 p _ (a.carries_boundary p c hc)
    obtain ⟨g, carried, fills⟩ := this.lift f.2.2
    exact ⟨⟨g, carried, fun c => (fills _).trans (by simp)⟩, fills⟩
  choose next commutes using step
  let f (n) : Stage n := Nat.rec start next n
  exact ⟨⟨fun n => (f n).1, fun n => commutes n (f n)⟩, fun n => (f n).2.1, augmented⟩

/-- A carried chain map from `A` to itself is homotopic to the identity. -/
theorem exists_homotopy (f : ChainMap A A k) (carried : ∀ n, Carries a a (f.map n))
    (augmented : ∀ c, A.augmentation k (f.map 0 c) = A.augmentation k c) (n : ℕ) :
    ∃ h, Carries a a h ∧ ∀ z ∈ A.cycles k n, A.boundary k n (h z) = f.map n z - z := by
  induction n with
  | zero =>
    have : Carries a a (f.map 0 - .id) := fun p c hc => sub_mem (carried 0 p c hc) hc
    obtain ⟨h, inside, fills⟩ := this.lift fun c => by simp [reducedCycles, augmented]
    exact ⟨h, inside, fun z _ => fills z⟩
  | succ n ih =>
    obtain ⟨h, inside, fills⟩ := ih
    have : Carries a a (f.map (n + 1) - .id - h ∘ₗ A.boundary k n) := fun p c hc =>
      sub_mem (sub_mem (carried _ p c hc) hc) (inside p _ (a.carries_boundary p c hc))
    obtain ⟨h', inside', fills'⟩ := this.lift fun c => by
      simp [reducedCycles, f.boundary_map, fills (A.boundary k n c) (by cases n <;> simp [cycles])]
    exact ⟨h', inside', fun z (cycle : A.boundary k n z = 0) => by simp [fills', cycle]⟩

include a b in
/-- **The acyclic carrier theorem.** -/
theorem betti_eq (n : ℕ) : A.betti k n = B.betti k n := by
  obtain ⟨f, hf, f₀⟩ := a.exists_chainMap b
  obtain ⟨g, hg, g₀⟩ := b.exists_chainMap a
  obtain ⟨h, -, there⟩ := a.exists_homotopy ⟨fun n => g.map n ∘ₗ f.map n, by simp [ChainMap.boundary_map]⟩
    (fun n p c hc => hg n p _ (hf n p c hc)) (fun c => (g₀ _).trans (f₀ c)) n
  obtain ⟨h', -, back⟩ := b.exists_homotopy ⟨fun n => f.map n ∘ₗ g.map n, by simp [ChainMap.boundary_map]⟩
    (fun n p c hc => hf n p _ (hg n p c hc)) (fun c => (f₀ _).trans (g₀ c)) n
  refine f.betti_eq (fun z hz ⟨c, hc⟩ => ⟨g.map _ c - h z, ?_⟩) fun z hz => ⟨_, g.map_mem_cycles z hz, _, back z hz⟩
  simp [g.boundary_map, hc, there z hz]

end Carrier

end Lueck.DeltaSet
