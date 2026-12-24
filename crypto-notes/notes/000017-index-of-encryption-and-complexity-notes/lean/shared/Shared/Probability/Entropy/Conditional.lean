import Shared.Probability.Entropy.Shannon

/-!
# Conditional entropy and mutual information

The lemmas whose names end in `_mono` or `_congr` replace variables by ones that they determine. Their side
conditions are tried by `grind`, which handles tuples and functions of variables.
-/

noncomputable section

open Real

namespace Law

variable {Ω Ω' α α' β β' γ γ' δ : Type*} (μ : Law Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (W : Ω → δ)

/-! ## Conditional entropy -/

theorem condEntropy_map (ν : Law Ω') (f : Ω' → Ω) (X : Ω → α) (Y : Ω → β) :
    (ν.map f).condEntropy X Y = ν.condEntropy (fun ω => X (f ω)) fun ω => Y (f ω) := rfl
/-- The chain rule: `H(X, Y) = H(X) + H(Y | X)`. -/
theorem entropy_pair : (μ.map fun ω => (X ω, Y ω)).entropy = (μ.map X).entropy + μ.condEntropy Y X := by
  rw [condEntropy, entropy_pair_comm, add_sub_cancel]
theorem entropy_pair' : (μ.map fun ω => (X ω, Y ω)).entropy = (μ.map Y).entropy + μ.condEntropy X Y :=
  (add_sub_cancel _ _).symm
/-- The chain rule: `H(X, Y | Z) = H(X | Z) + H(Y | X, Z)`. -/
theorem condEntropy_pair :
    μ.condEntropy (fun ω => (X ω, Y ω)) Z = μ.condEntropy X Z + μ.condEntropy Y fun ω => (X ω, Z ω) := by
  simp only [condEntropy]
  linarith [μ.entropy_pair_assoc X Y Z, μ.entropy_pair_left_comm X Y Z]
theorem condEntropy_pair' :
    μ.condEntropy (fun ω => (X ω, Y ω)) Z = μ.condEntropy Y Z + μ.condEntropy X fun ω => (Y ω, Z ω) := by
  simp only [condEntropy]
  linarith [μ.entropy_pair_assoc X Y Z]
theorem condEntropy_nonneg : 0 ≤ μ.condEntropy X Y := sub_nonneg.2 (μ.entropy_snd_le_pair X Y)
/-- Conditioning does not increase entropy. -/
theorem condEntropy_le_entropy : μ.condEntropy X Y ≤ (μ.map X).entropy := sub_le_iff_le_add.2 (μ.entropy_pair_le X Y)
theorem entropy_sub_entropy_le_condEntropy : (μ.map X).entropy - (μ.map Y).entropy ≤ μ.condEntropy X Y :=
  sub_le_sub_right (μ.entropy_fst_le_pair X Y) _
@[simp] theorem condEntropy_const (b : β) : (μ.condEntropy X fun _ => b) = (μ.map X).entropy := by
  rw [condEntropy, Law.map_const, entropy_pure, sub_zero]
  exact μ.entropy_map_congr _ _

theorem condEntropy_eq_ex_logb : μ.condEntropy X Y = μ.ex fun ω => -logb 2 ((μ.cond (Y · = Y ω)).pr (X · = X ω)) := by
  rw [condEntropy, entropy_map_eq_ex, entropy_map_eq_ex, ← ex_sub]
  refine μ.ex_congr_support fun ω h => ?_
  rw [pr_cond (pr_fiber_pos Y h), μ.pr_congr (E := fun a => Y a = Y ω ∧ X a = X ω)
    (F := fun a => (X a, Y a) = (X ω, Y ω)) (by grind),
    logb_div (pr_fiber_pos (fun ω => (X ω, Y ω)) h).ne' (pr_fiber_pos Y h).ne']
  ring
/-- `H(X | Y)` is the mean, over `y`, of the entropy of `X` given `Y = y`. -/
theorem condEntropy_eq_ex : μ.condEntropy X Y = (μ.map Y).ex fun y => ((μ.cond (Y · = y)).map X).entropy :=
  (μ.condEntropy_eq_ex_logb X Y).trans (μ.ex_ex_cond Y fun y ω => -logb 2 ((μ.cond (Y · = y)).pr (X · = X ω))).symm
theorem condEntropy_given_pair_eq_ex :
    (μ.condEntropy X fun ω => (Y ω, Z ω)) = (μ.map Z).ex fun z => (μ.cond (Z · = z)).condEntropy X Y := by
  rw [eq_sub_of_add_eq' (μ.condEntropy_pair' X Y Z).symm, condEntropy_eq_ex, μ.condEntropy_eq_ex Y Z, ← ex_sub]
  rfl
theorem condEntropy_given_pair_le_snd : (μ.condEntropy X fun ω => (Y ω, Z ω)) ≤ μ.condEntropy X Z := by
  rw [condEntropy_given_pair_eq_ex, μ.condEntropy_eq_ex X Z]
  exact ex_mono _ fun _ => condEntropy_le_entropy _ X Y
/-- Submodularity: `H(X, Y, Z) + H(Z) ≤ H(X, Z) + H(Y, Z)`. -/
theorem entropy_submodular : (μ.map fun ω => (X ω, Y ω, Z ω)).entropy + (μ.map Z).entropy ≤
    (μ.map fun ω => (X ω, Z ω)).entropy + (μ.map fun ω => (Y ω, Z ω)).entropy := by
  have h := μ.condEntropy_given_pair_le_snd X Y Z
  simp only [condEntropy] at h
  linarith
/-- Submodularity, for a variable `Z` that each of `X` and `Y` determines, and a variable `W` that they determine
together. -/
theorem entropy_add_entropy_le
    (hX : ∀ ω ∈ μ.support, ∀ ω' ∈ μ.support, X ω = X ω' → Z ω = Z ω' := by grind)
    (hY : ∀ ω ∈ μ.support, ∀ ω' ∈ μ.support, Y ω = Y ω' → Z ω = Z ω' := by grind)
    (hW : ∀ ω ∈ μ.support, ∀ ω' ∈ μ.support, X ω = X ω' → Y ω = Y ω' → W ω = W ω' := by grind) :
    (μ.map Z).entropy + (μ.map W).entropy ≤ (μ.map X).entropy + (μ.map Y).entropy := by
  linarith [μ.entropy_submodular X Y Z,
    μ.entropy_map_mono (fun ω => (X ω, Z ω)) X fun ω a ω' b e => Prod.ext e (hX ω a ω' b e),
    μ.entropy_map_mono (fun ω => (Y ω, Z ω)) Y fun ω a ω' b e => Prod.ext e (hY ω a ω' b e),
    μ.entropy_map_mono W (fun ω => (X ω, Y ω, Z ω)) fun ω a ω' b e => hW ω a ω' b (congrArg (·.1) e) (congrArg (·.2.1) e)]
/-- `H(X | Y) ≤ H(X' | Y')` if `Y` determines `Y'`, and `X'` and `Y` together determine `X`. -/
theorem condEntropy_mono (X' : Ω → α') (Y' : Ω → β')
    (h : ∀ ω ∈ μ.support, ∀ ω' ∈ μ.support, Y ω = Y ω' → Y' ω = Y' ω' ∧ (X' ω = X' ω' → X ω = X ω') := by grind) :
    μ.condEntropy X Y ≤ μ.condEntropy X' Y' := by
  have := μ.entropy_add_entropy_le (fun ω => (X' ω, Y' ω)) Y Y' (fun ω => (X ω, Y ω))
    (fun _ _ _ _ => congrArg Prod.snd) (fun ω a ω' b e => (h ω a ω' b e).1)
    fun ω a ω' b e e' => Prod.ext ((h ω a ω' b e').2 (congrArg Prod.fst e)) e'
  simp only [condEntropy]
  linarith
theorem condEntropy_congr (X' : Ω → α') (Y' : Ω → β')
    (hY : ∀ ω ∈ μ.support, ∀ ω' ∈ μ.support, Y ω = Y ω' ↔ Y' ω = Y' ω' := by grind)
    (hX : ∀ ω ∈ μ.support, ∀ ω' ∈ μ.support, Y ω = Y ω' → (X ω = X ω' ↔ X' ω = X' ω') := by grind) :
    μ.condEntropy X Y = μ.condEntropy X' Y' :=
  le_antisymm (μ.condEntropy_mono X Y X' Y' fun ω a ω' b e => ⟨(hY ω a ω' b).1 e, (hX ω a ω' b e).2⟩)
    (μ.condEntropy_mono X' Y' X Y fun ω a ω' b e => ⟨(hY ω a ω' b).2 e, (hX ω a ω' b ((hY ω a ω' b).2 e)).1⟩)
theorem condEntropy_given_pair_le_fst : (μ.condEntropy X fun ω => (Y ω, Z ω)) ≤ μ.condEntropy X Y :=
  μ.condEntropy_mono _ _ _ _
theorem condEntropy_given_pair_comm : (μ.condEntropy X fun ω => (Y ω, Z ω)) = μ.condEntropy X fun ω => (Z ω, Y ω) :=
  μ.condEntropy_congr _ _ _ _
theorem condEntropy_comp_le (f : α → γ) : μ.condEntropy (fun ω => f (X ω)) Y ≤ μ.condEntropy X Y :=
  μ.condEntropy_mono _ _ _ _
theorem condEntropy_le_given_comp (f : β → γ) : μ.condEntropy X Y ≤ μ.condEntropy X fun ω => f (Y ω) :=
  μ.condEntropy_mono _ _ _ _
theorem condEntropy_pair_le : μ.condEntropy (fun ω => (X ω, Y ω)) Z ≤ μ.condEntropy X Z + μ.condEntropy Y Z := by
  linarith [μ.condEntropy_pair X Y Z, μ.condEntropy_given_pair_le_snd Y X Z]
theorem condEntropy_triangle : μ.condEntropy X Z ≤ μ.condEntropy X Y + μ.condEntropy Y Z := by
  linarith [μ.condEntropy_mono X Z (fun ω => (X ω, Y ω)) Z, μ.condEntropy_pair' X Y Z,
    μ.condEntropy_given_pair_le_fst X Y Z]
/-- `H(X | Y) = 0` exactly when `Y` determines `X`. -/
theorem condEntropy_eq_zero_iff {μ : Law Ω} {X : Ω → α} {Y : Ω → β} :
    μ.condEntropy X Y = 0 ↔ ∀ ω ∈ μ.support, ∀ ω' ∈ μ.support, Y ω = Y ω' → X ω = X ω' := by
  refine ⟨fun h ω hω ω' hω' e => ?_, fun h => sub_eq_zero.2 (μ.entropy_map_congr _ _ fun ω a ω' b =>
    ⟨congrArg Prod.snd, fun e => Prod.ext (h ω a ω' b e) e⟩)⟩
  rw [condEntropy_eq_ex, ex_map, ex_eq_zero_iff _ fun _ => entropy_nonneg _] at h
  obtain ⟨x, hx⟩ := entropy_eq_zero_iff.1 (h ω' hω')
  have value (a) (ha : a ∈ μ.support) (e : Y a = Y ω') : X a = x := by
    have := (mem_support_map (f := X)).2 ⟨a, (mem_support_cond (pr_fiber_pos Y hω')).2 ⟨ha, e⟩, rfl⟩
    rwa [hx, support_pure, Finset.mem_singleton] at this
  rw [value ω hω e, value ω' hω' rfl]
theorem condEntropy_comp_self (f : β → α) : μ.condEntropy (fun ω => f (Y ω)) Y = 0 :=
  condEntropy_eq_zero_iff.2 fun _ _ _ _ => congrArg f
@[simp] theorem condEntropy_self : μ.condEntropy X X = 0 := μ.condEntropy_comp_self X fun x => x
/-- If `X` lies in a list `L Y`, its entropy given `Y` is at most the mean logarithm of the list's size. -/
theorem condEntropy_le_ex_logb_card (L : β → Finset α) (h : ∀ ω ∈ μ.support, X ω ∈ L (Y ω)) :
    μ.condEntropy X Y ≤ μ.ex fun ω => logb 2 (L (Y ω)).card := by
  rw [condEntropy_eq_ex, ex_map]
  refine μ.ex_mono_support fun ω hω => entropy_le_logb_card_of_subset _ fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := mem_support_map.1 hx
  rw [mem_support_cond (pr_fiber_pos Y hω)] at ha
  exact ha.2 ▸ h a ha.1
theorem condEntropy_le_logb_card [Fintype α] : μ.condEntropy X Y ≤ logb 2 (Fintype.card α) :=
  (μ.condEntropy_le_entropy X Y).trans (entropy_le_logb_card _)

/-! ## Mutual information -/

theorem mutualInfo_map (ν : Law Ω') (f : Ω' → Ω) (X : Ω → α) (Y : Ω → β) :
    (ν.map f).mutualInfo X Y = ν.mutualInfo (fun ω => X (f ω)) fun ω => Y (f ω) := rfl
theorem mutualInfo_eq :
    μ.mutualInfo X Y = (μ.map X).entropy + (μ.map Y).entropy - (μ.map fun ω => (X ω, Y ω)).entropy := by
  rw [mutualInfo, condEntropy]
  ring
theorem mutualInfo_comm : μ.mutualInfo X Y = μ.mutualInfo Y X := by
  rw [mutualInfo_eq, mutualInfo_eq, entropy_pair_comm, add_comm]
theorem mutualInfo_nonneg : 0 ≤ μ.mutualInfo X Y := sub_nonneg.2 (μ.condEntropy_le_entropy X Y)
theorem mutualInfo_le_entropy_left : μ.mutualInfo X Y ≤ (μ.map X).entropy := sub_le_self _ (μ.condEntropy_nonneg X Y)
theorem mutualInfo_le_entropy_right : μ.mutualInfo X Y ≤ (μ.map Y).entropy :=
  μ.mutualInfo_comm Y X ▸ μ.mutualInfo_le_entropy_left Y X
@[simp] theorem mutualInfo_self : μ.mutualInfo X X = (μ.map X).entropy := by rw [mutualInfo, condEntropy_self, sub_zero]
@[simp] theorem mutualInfo_const (b : β) : (μ.mutualInfo X fun _ => b) = 0 := by rw [mutualInfo, condEntropy_const, sub_self]
theorem mutualInfo_eq_zero_iff {μ : Law Ω} {X : Ω → α} {Y : Ω → β} : μ.mutualInfo X Y = 0 ↔ μ.Indep X Y := by
  rw [mutualInfo_eq, sub_eq_zero, eq_comm, entropy_pair_eq_add_iff]
theorem Indep.condEntropy_eq {μ : Law Ω} {X : Ω → α} {Y : Ω → β} (h : μ.Indep X Y) :
    μ.condEntropy X Y = (μ.map X).entropy := (sub_eq_zero.1 (mutualInfo_eq_zero_iff.2 h)).symm
/-- Data processing: `I(X ; Y) ≤ I(X' ; Y')` if `X'` determines `X` and `Y'` determines `Y`. -/
theorem mutualInfo_mono (X' : Ω → α') (Y' : Ω → β')
    (hX : ∀ ω ∈ μ.support, ∀ ω' ∈ μ.support, X' ω = X' ω' → X ω = X ω' := by grind)
    (hY : ∀ ω ∈ μ.support, ∀ ω' ∈ μ.support, Y' ω = Y' ω' → Y ω = Y ω' := by grind) :
    μ.mutualInfo X Y ≤ μ.mutualInfo X' Y' :=
  calc μ.mutualInfo X Y ≤ μ.mutualInfo X Y' :=
        sub_le_sub_left (μ.condEntropy_mono X Y' X Y fun ω a ω' b e => ⟨hY ω a ω' b e, id⟩) _
    _ = μ.mutualInfo Y' X := μ.mutualInfo_comm _ _
    _ ≤ μ.mutualInfo Y' X' := sub_le_sub_left (μ.condEntropy_mono Y' X' Y' X fun ω a ω' b e => ⟨hX ω a ω' b e, id⟩) _
    _ = μ.mutualInfo X' Y' := μ.mutualInfo_comm _ _
theorem mutualInfo_comp_le (f : α → α') (g : β → β') :
    (μ.mutualInfo (fun ω => f (X ω)) fun ω => g (Y ω)) ≤ μ.mutualInfo X Y := μ.mutualInfo_mono _ _ _ _

/-! ## Conditional mutual information -/

theorem condMutualInfo_map (ν : Law Ω') (f : Ω' → Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    (ν.map f).condMutualInfo X Y Z = ν.condMutualInfo (fun ω => X (f ω)) (fun ω => Y (f ω)) fun ω => Z (f ω) := rfl
theorem condMutualInfo_eq :
    μ.condMutualInfo X Y Z = μ.condEntropy X Z + μ.condEntropy Y Z - μ.condEntropy (fun ω => (X ω, Y ω)) Z := by
  rw [condMutualInfo, condEntropy_pair']
  ring
/-- `I(X ; Y | Z)` is the mean, over `z`, of the mutual information given `Z = z`. -/
theorem condMutualInfo_eq_ex : μ.condMutualInfo X Y Z = (μ.map Z).ex fun z => (μ.cond (Z · = z)).mutualInfo X Y := by
  rw [condMutualInfo, condEntropy_given_pair_eq_ex, μ.condEntropy_eq_ex X Z, ← ex_sub]
  rfl
theorem condMutualInfo_given_pair_eq_ex :
    (μ.condMutualInfo X Y fun ω => (Z ω, W ω)) = (μ.map W).ex fun w => (μ.cond (W · = w)).condMutualInfo X Y Z := by
  simp only [condMutualInfo, ex_sub, ← condEntropy_given_pair_eq_ex]
  rw [μ.condEntropy_congr X (fun ω => (Y ω, Z ω, W ω)) X fun ω => ((Y ω, Z ω), W ω)]
theorem condMutualInfo_comm : μ.condMutualInfo X Y Z = μ.condMutualInfo Y X Z := by
  simp only [condMutualInfo_eq_ex, mutualInfo_comm _ X]
theorem condMutualInfo_nonneg : 0 ≤ μ.condMutualInfo X Y Z := sub_nonneg.2 (μ.condEntropy_given_pair_le_snd X Y Z)
positivity_lemma condEntropy_nonneg mutualInfo_nonneg condMutualInfo_nonneg
theorem condMutualInfo_le_condEntropy_left : μ.condMutualInfo X Y Z ≤ μ.condEntropy X Z :=
  sub_le_self _ (μ.condEntropy_nonneg X _)
theorem condMutualInfo_le_condEntropy_right : μ.condMutualInfo X Y Z ≤ μ.condEntropy Y Z :=
  μ.condMutualInfo_comm Y X Z ▸ μ.condMutualInfo_le_condEntropy_left Y X Z
@[simp] theorem condMutualInfo_const (c : γ) : (μ.condMutualInfo X Y fun _ => c) = μ.mutualInfo X Y := by
  simp [condMutualInfo_eq_ex]
theorem condMutualInfo_eq_zero_iff {μ : Law Ω} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} :
    μ.condMutualInfo X Y Z = 0 ↔ μ.CondIndep X Y Z := by
  rw [condMutualInfo_eq_ex, ex_eq_zero_iff _ fun _ => mutualInfo_nonneg _ X Y]
  simp only [mem_support_iff_pos, mass_map, mutualInfo_eq_zero_iff, CondIndep]
/-- The chain rule: `I(X ; Y, Z) = I(X ; Y) + I(X ; Z | Y)`. -/
theorem mutualInfo_pair_right : (μ.mutualInfo X fun ω => (Y ω, Z ω)) = μ.mutualInfo X Y + μ.condMutualInfo X Z Y := by
  rw [mutualInfo, mutualInfo, condMutualInfo, condEntropy_given_pair_comm, sub_add_sub_cancel]
theorem mutualInfo_pair_right' : (μ.mutualInfo X fun ω => (Y ω, Z ω)) = μ.mutualInfo X Z + μ.condMutualInfo X Y Z :=
  (sub_add_sub_cancel _ _ _).symm
theorem mutualInfo_pair_left : μ.mutualInfo (fun ω => (X ω, Y ω)) Z = μ.mutualInfo X Z + μ.condMutualInfo Y Z X := by
  rw [mutualInfo_comm, mutualInfo_pair_right, mutualInfo_comm, condMutualInfo_comm]
/-- The chain rule: `I(X ; Y, Z | W) = I(X ; Y | W) + I(X ; Z | Y, W)`. -/
theorem condMutualInfo_pair_right : μ.condMutualInfo X (fun ω => (Y ω, Z ω)) W =
    μ.condMutualInfo X Y W + μ.condMutualInfo X Z fun ω => (Y ω, W ω) := by
  simp only [condMutualInfo]
  linarith [μ.condEntropy_congr X (fun ω => ((Y ω, Z ω), W ω)) X fun ω => (Z ω, Y ω, W ω)]
theorem condMutualInfo_pair_left : μ.condMutualInfo (fun ω => (X ω, Y ω)) Z W =
    μ.condMutualInfo X Z W + μ.condMutualInfo Y Z fun ω => (X ω, W ω) := by
  rw [condMutualInfo_comm, condMutualInfo_pair_right, μ.condMutualInfo_comm Z X, μ.condMutualInfo_comm Z Y]
/-- Data processing, given a variable `Z` that may be replaced by an equivalent `Z'`. -/
theorem condMutualInfo_mono (X' : Ω → α') (Y' : Ω → β') (Z' : Ω → γ')
    (hZ : ∀ ω ∈ μ.support, ∀ ω' ∈ μ.support, Z ω = Z ω' ↔ Z' ω = Z' ω' := by grind)
    (h : ∀ ω ∈ μ.support, ∀ ω' ∈ μ.support, Z ω = Z ω' →
      (X' ω = X' ω' → X ω = X ω') ∧ (Y' ω = Y' ω' → Y ω = Y ω') := by grind) :
    μ.condMutualInfo X Y Z ≤ μ.condMutualInfo X' Y' Z' :=
  calc μ.condMutualInfo X Y Z ≤ μ.condMutualInfo X Y' Z :=
        sub_le_sub_left (μ.condEntropy_mono _ _ _ _ fun ω a ω' b => by have := h ω a ω' b; clear h hZ; grind) _
    _ = μ.condMutualInfo Y' X Z := μ.condMutualInfo_comm _ _ _
    _ ≤ μ.condMutualInfo Y' X' Z' := sub_le_sub (μ.condEntropy_congr _ _ _ _ hZ fun _ _ _ _ _ => Iff.rfl).le
        (μ.condEntropy_mono _ _ _ _ fun ω a ω' b => by have := h ω a ω' b; have := hZ ω a ω' b; clear h hZ; grind)
    _ = μ.condMutualInfo X' Y' Z' := μ.condMutualInfo_comm _ _ _
theorem condMutualInfo_congr (X' : Ω → α') (Y' : Ω → β') (Z' : Ω → γ')
    (hZ : ∀ ω ∈ μ.support, ∀ ω' ∈ μ.support, Z ω = Z ω' ↔ Z' ω = Z' ω' := by grind)
    (h : ∀ ω ∈ μ.support, ∀ ω' ∈ μ.support, Z ω = Z ω' →
      (X ω = X ω' ↔ X' ω = X' ω') ∧ (Y ω = Y ω' ↔ Y' ω = Y' ω') := by grind) :
    μ.condMutualInfo X Y Z = μ.condMutualInfo X' Y' Z' :=
  le_antisymm (μ.condMutualInfo_mono X Y Z X' Y' Z' hZ fun ω a ω' b e => (h ω a ω' b e).imp Iff.mpr Iff.mpr)
    (μ.condMutualInfo_mono X' Y' Z' X Y Z (fun ω a ω' b => (hZ ω a ω' b).symm)
      fun ω a ω' b e => (h ω a ω' b ((hZ ω a ω' b).2 e)).imp Iff.mp Iff.mp)

/-! ## Markov chains `X → Z → Y` -/

variable {μ X Y Z}

theorem CondIndep.condEntropy_given_pair (h : μ.CondIndep X Y Z) :
    (μ.condEntropy X fun ω => (Y ω, Z ω)) = μ.condEntropy X Z := (sub_eq_zero.1 (condMutualInfo_eq_zero_iff.2 h)).symm
theorem CondIndep.condEntropy_le (h : μ.CondIndep X Y Z) : μ.condEntropy X Z ≤ μ.condEntropy X Y :=
  h.condEntropy_given_pair ▸ μ.condEntropy_given_pair_le_fst X Y Z
/-- The data processing inequality. -/
theorem CondIndep.mutualInfo_le (h : μ.CondIndep X Y Z) : μ.mutualInfo X Y ≤ μ.mutualInfo X Z :=
  sub_le_sub_left h.condEntropy_le _

end Law
