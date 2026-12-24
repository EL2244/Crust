import OneHardCode.Rules.Pseudorandom
import OneHardCode.Ring.Experiments

/-!
# A list that looks like a fresh sample

Step 2 garbles twice, first with structured lists and then with uniform ones. To treat both at once, "pseudorandom given
something" is generalized from the uniform law to any law. The main rule, `LooksLike.triangular`, is the hybrid argument that
replaces the gates of a garbled program one after the other.
-/

noncomputable section
namespace OneHardCode.Planting

variable {Ω A A' B B' C ι : Type} [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B] [AddCommGroup B'] [AddCommGroup C]
  {ε δ : ℝ}

/-- The hybrid argument for independent samples, when entry `i` also depends on the samples of higher rank. -/
theorem near_triangular [Fintype ι] {μ : Law Ω} {ν : ι → Law A} (rank : ι → ℕ) (X : (ι → Ω) → ι → Ω → A)
    (later : ∀ i ω ω', (∀ j, rank i < rank j → ω j = ω' j) → X ω i = X ω' i) (h : ∀ ω i, μ.map (X ω i) ∼[ε] ν i) :
    ((μ.iid ι).map fun ω i => X ω i (ω i)) ∼[Fintype.card ι * ε] Law.pi ν := by
  classical
  suffices ∀ S : Finset ι, (∀ i ∈ S, ∀ j ∉ S, rank i ≤ rank j) → ((μ.iid ι).map fun ω i => X ω i (ω i)) ∼[S.card * ε]
      (Law.pi ν).bind fun U => (μ.iid ι).map fun ω i => if i ∈ S then U i else X ω i (ω i) by
    exact (this Finset.univ (by simp)).congr rfl ((Law.bind_congr _ fun U => by simp).trans (Law.bind_pure _))
  intro S
  induction S using Finset.strongInduction with | _ S ih => ?_
  intro lower
  rcases S.eq_empty_or_nonempty with rfl | ne
  · exact .of_eq (by simp) (by simp)
  obtain ⟨i, hi, top⟩ := S.exists_max_image rank ne
  have before := ih (S.erase i) (Finset.erase_ssubset hi) fun a ha j hj => by
    by_cases e : j = i
    · exact e ▸ top a (Finset.mem_of_mem_erase ha)
    · exact lower a (Finset.mem_of_mem_erase ha) j fun m => hj (Finset.mem_erase.2 ⟨e, m⟩)
  rw [← Finset.card_erase_add_one hi, Nat.cast_succ, add_mul, one_mul]
  have step := Near.bind (Law.pi ν) fun U _ => Near.bind (μ.iid ι) fun ω _ =>
    (h ω i).map fun y j => if j = i then y else if j ∈ S then U j else X ω j (ω j)
  refine before.trans (step.congr (Law.bind_congr _ fun U => ?_) ?_)
  · conv_rhs => rw [Law.iid, ← Law.pi_resample_one _ i, Law.bind_map]
    nest
    refine Law.bind_congr _ fun ω => μ.map_congr fun a => funext fun j => ?_
    have same (j) (le : rank i ≤ rank j) : X (Function.update ω i a) j = X ω j :=
      later _ _ _ fun k lt => Function.update_of_ne (by rintro rfl; omega) _ _
    by_cases e : j = i
    · simp [e, same]
    · by_cases m : j ∈ S
      exacts [by simp [e, m], by simp [e, m, same j (lower i hi j m)]]
  · conv_rhs => rw [← Law.pi_resample_one ν i, Law.bind_bind]
    nest
    refine Law.bind_congr _ fun U => (Law.bind_comm _ _ _).trans
      ((ν i).bind_congr fun y => (μ.iid ι).map_congr fun ω => funext fun j => ?_)
    by_cases e : j = i
    · subst e; simp [hi]
    · simp [e]

/-- Given the first component of `π`, the second looks like a fresh sample of `L`. -/
def LooksLike (ε : ℝ) (π : Law (A × B)) (L : Law B) : Prop := ∃ ρ : Law A, π ∼[ε] ρ.prod L

namespace LooksLike
variable {π π' : Law (A × B)} {L L' : Law B}

theorem nonneg (h : LooksLike ε π L) : 0 ≤ ε := let ⟨_, h⟩ := h; h.nonneg

theorem mono (h : LooksLike ε π L) (le : ε ≤ δ) : LooksLike δ π L := Exists.imp (fun _ h => h.mono le) h

theorem congr (h : LooksLike ε π L) (hπ : π = π') (hL : L = L') : LooksLike ε π' L' := hπ ▸ hL ▸ h

theorem of_near (h : LooksLike ε π L) (near : π' ∼[δ] π) : LooksLike (δ + ε) π' L := Exists.imp (fun _ => near.trans) h

theorem near_snd (h : LooksLike ε π L) : π.map Prod.snd ∼[ε] L :=
  let ⟨ρ, h⟩ := h
  (h.map fun x => x.2).congr rfl (ρ.prod_map_snd L)

/-- The first component may as well keep its true law. -/
theorem near_prod (h : LooksLike ε π L) : π ∼[2 * ε] (π.map Prod.fst).prod L :=
  let ⟨ρ, h⟩ := h
  (h.trans ((h.symm.process' L fun x y => (x.1, y)).congr (by reorder) (by rfl))).mono (two_mul ε).ge

/-- Coins can be fixed, even if they affect the first component. -/
theorem bind (coins : Law Ω) {π : Ω → Law (A × B)} (h : ∀ ω, LooksLike ε (π ω) L) : LooksLike ε (coins.bind π) L := by
  choose ρ h using h
  exact ⟨coins.bind ρ, Near.bind coins fun ω _ => h ω⟩

/-- Affine maps can be applied to the two components separately. -/
theorem map (h : LooksLike ε π L) (f : A → A') (g : B → B') (hf : Affine f := by affine) (hg : Affine g := by affine) :
    LooksLike ε (π.map fun x => (f x.1, g x.2)) (L.map g) :=
  let ⟨ρ, h⟩ := h
  ⟨ρ.map f, h.map _ (((AffineIn.refl _).fst.map hf).pair ((AffineIn.refl _).snd.map hg))⟩

/-- Less is given. -/
theorem given (h : LooksLike ε π L) (f : A → A') (hf : Affine f := by affine) : LooksLike ε (π.map fun x => (f x.1, x.2)) L :=
  h.map f (fun y => y) hf (.refl _)

/-- Append a coin that only the second component depends on. -/
theorem with_coin {μ : Law Ω} {σ : Ω → A} {X : Ω → C → B} (h : ∀ c, LooksLike ε (μ.map fun ω => (σ ω, X ω c)) L) (ν : Law C) :
    LooksLike (2 * ε) (μ.bind fun ω => ν.map fun c => (σ ω, X ω c, c)) (L.prod ν) :=
  ⟨μ.map σ, (Near.bind ν fun c _ => (h c).near_prod.map fun x => (x.1, x.2, c)).congr (by reorder) (by reorder)⟩

/-- Independent samples, each changed by a symmetry of `L` that the samples of higher rank choose. -/
theorem triangular [Fintype ι] {μ : Law Ω} {σ : ι → Ω → A} {X : ι → Ω → B}
    (h : ∀ i, LooksLike ε (μ.map fun ω => (σ i ω, X i ω)) L)
    (rank : ι → ℕ) (shift : (ι → Ω) → ι → B) (invariant : ∀ ω i, L.map (· + shift ω i) = L)
    (later : ∀ i ω ω', (∀ j, rank i < rank j → ω j = ω' j) → shift ω i = shift ω' i) :
    LooksLike (Fintype.card ι * ε) ((μ.iid ι).map fun ω => (fun i => σ i (ω i), fun i => X i (ω i) + shift ω i))
      (L.iid ι) := by
  choose ρ h using h
  have all := near_triangular (μ := μ) (ν := fun i => (ρ i).prod L) rank (fun ω i a => (σ i a, X i a + shift ω i))
    (fun i ω ω' same => by simp only [later i ω ω' same]) fun ω i =>
      ((h i).map fun x => (x.1, x.2 + shift ω i)).congr rfl (congrArg (ρ i).prod (invariant ω i))
  rw [Law.pi_prod] at all
  exact ⟨Law.pi ρ, all.map fun x => (fun i => (x i).1, fun i => (x i).2)⟩

/-- Independent samples. -/
theorem pi [Fintype ι] {μ : Law Ω} {σ : ι → Ω → A} {X : ι → Ω → B} (h : ∀ i, LooksLike ε (μ.map fun ω => (σ i ω, X i ω)) L) :
    LooksLike (Fintype.card ι * ε) ((μ.iid ι).map fun ω => (fun i => σ i (ω i), fun i => X i (ω i))) (L.iid ι) := by
  simpa using triangular h (fun _ => 0) (fun _ _ => 0) (by simp) fun _ _ _ _ => rfl

end LooksLike
end OneHardCode.Planting
