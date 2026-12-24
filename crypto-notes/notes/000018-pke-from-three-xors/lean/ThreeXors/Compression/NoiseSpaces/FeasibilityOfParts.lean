import ThreeXors.Compression.NoiseSpaces.PlainStates

/-! # Each group of atoms is feasible

Sheet-feasible sets are feasible, as are the sets listed in Lemma 24.30: output grids, base terms, factor cores and the
members of a base datum. So they describe thick sets, and counting the feasible sets counts them all. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise

open Finset Keys BiasedNoise

variable {Nd : Type} {C : Codes} {X A : Type} [Fintype X] [DecidableEq X] [DecidableEq A] {w : Ground Nd C X A}
  {c : Bool} {θ : Finset A}

/-- A sheet-feasible set is feasible. -/
theorem Ground.feasible_of_real (h : w.Real c θ) : w.Feasible θ :=
  ⟨∅, fun c' => if c' = c then θ else ∅, by cases c <;> simp, .empty, fun c' => by
    beta_reduce
    split_ifs with e
    exacts [e ▸ h, real_empty]⟩

/-- An output grid is feasible. -/
theorem Ground.Terminal.feasible {φ} (h : w.Terminal c φ) : w.Feasible {φ} :=
  feasible_of_real (w.real_terminal c {φ} (by simp) (by simpa))

/-- The intersection of a feasible set of atoms is thick. -/
theorem Ground.Feasible.thick_meet (h : w.Feasible θ) : w.Thick (w.meet θ) :=
  (thick (t := (true, θ)) h).mono ztermSet_subset_meet

variable (w c) in
/-- The base datum of the sheet `c` that has no windows. -/
private def Base.bare : Base w :=
  ⟨c, ∅, ∅, by simpa using ⟨⟨∅, .empty⟩, ∅, .empty⟩⟩

private theorem Base.Simple.feasible {b : Base w} (h : b.Simple (fun _ => True) θ) : w.Feasible θ := by
  simpa using feasible_simple (L := fun _ => False) Ground.real_empty h simple_empty simple_empty .empty
    (fun _ => False.elim) (fun _ _ => False.elim) .empty (Set.mem_insert _ _) .empty

private theorem Base.feasible_base (b : Base w) {𝔰} (h : w.IsBase b.me 𝔰 θ) : w.Feasible θ := by
  obtain ⟨o, s⟩ := 𝔰
  have key {β₀ β₁} (h₀ : w.IsBase b.me (o, false) β₀) (h₁ : w.IsBase b.me (o, true) β₁) : w.Feasible (β₀ ∪ β₁) := by
    simpa using b.feasible_upper (S := fun _ => False) Ground.real_empty (.inl rfl) (.inl rfl) (.inl rfl) h₀ h₁
      (fun _ _ => False.elim) (Set.mem_insert _ _) .empty
  cases s
  · simpa using key h (w.isBase_empty _ _)
  · simpa using key (w.isBase_empty _ _) h

/-- The atoms of a base term form a feasible set. -/
theorem Ground.IsBase.feasible {𝔰} (h : w.IsBase c 𝔰 θ) : w.Feasible θ := by
  simpa using (Base.bare w c).feasible_base h

/-- A factor core is feasible. -/
theorem Ground.IsLaneCore.feasible {k} (h : w.IsLaneCore c k θ) : w.Feasible θ :=
  Base.Simple.feasible (b := .bare w c) ⟨θ, ∅, ∅, by simp, (h.term_windowLit trivial).mono Subset.rfl (fun _ => id)
    (by decide), .empty, Set.mem_insert _ _⟩

/-- The further windows of the frame g_* are feasible. -/
theorem Base.feasible_of_mem_KK (b : Base w) (h : θ ∈ b.KK) : w.Feasible θ :=
  Simple.feasible ⟨∅, ∅, θ, by simp, .empty, .empty, Set.mem_insert_of_mem _ h⟩

/-- A window of the space P stays feasible when it is cut by an output grid of the other sheet. -/
theorem Base.feasible_insert (b : Base w) (h : θ ∈ b.PP) {φ} (hφ : w.Terminal (!b.me) φ) : w.Feasible (insert φ θ) := by
  have e := Set.mem_insert ∅ b.KK
  simpa using b.feasible_split Ground.real_empty .empty ⟨by simpa using hφ, (card_singleton φ).le.trans (by decide)⟩
    (Set.mem_insert_of_mem _ h) e e e .empty

/-- The windows of the space P are feasible. -/
theorem Base.feasible_of_mem_PP (b : Base w) (h : θ ∈ b.PP) : w.Feasible θ :=
  let ⟨_, hφ⟩ := w.exists_terminal (!b.me)
  (b.feasible_insert h hφ).mono (subset_insert _ _)

end Pke.IndependentFactors.Noise
