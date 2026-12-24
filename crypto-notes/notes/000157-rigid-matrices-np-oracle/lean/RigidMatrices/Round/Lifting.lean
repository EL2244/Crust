import RigidMatrices.Round.Implementable

/-!
# Lifting a decomposed family to the curve

Each entry of the sparse part and of the two factors is replaced by a function with the same values at the places. The
verifier checks the few functions of the sparse part itself. Those of the factors are checked by membership equations of
the new system, `k` factors at a time. The sparse part plus the product of the factors is then a matrix of functions.
This is the construction in the paper's lemma "Shortening".
-/

noncomputable section

set_option synthInstance.maxSize 2000

namespace RigidMatrices.Round

open Finset

variable {K V : Type} [Field K] {φ : Format} {ν : ℕ} {S : Stage K φ ν}

/-- The families `X' k` hold the coefficients of functions that lift the packed factors `X`. -/
def LiftsFactor (X : S.NewFamily) (X' : Fin φ.length → S.NewFamily) : Prop :=
  X' 0 = X ∧ ∀ ℓ, S.tables.Member .factor fun k => X' k ℓ

/-- The same for a sparse matrix. Only the positions with a nonzero coefficient are looked at. -/
def LiftsKnown (G : S.Known) (G' : Fin φ.length → S.Known) : Prop :=
  (G' 0).toMatrix = G.toMatrix ∧
    ∀ k u v, (G' k).toMatrix u v ≠ 0 → S.tables.IsWord .product fun k => (G' k).toMatrix u v

/-- The registers `Z k` lift the three parts of `H`. -/
def IsLift (H : Register S) (Z : Fin φ.length → Register S) : Prop :=
  (LiftsFactor H.left fun k => (Z k).left) ∧ (LiftsFactor H.right fun k => (Z k).right) ∧
    ∀ σ ℓ, LiftsKnown (H.sparse σ ℓ) fun k => (Z k).sparse σ ℓ

variable (S) in
/-- The words of a code. -/
def words (c : CodeName) : AddSubmonoid (Fin φ.length → Fin S.n → K) where
  carrier := {x | S.tables.IsWord c x}
  zero_mem' _ := by simp
  add_mem' {x y} hx hy r := by simp only [Pi.add_apply, mul_add, sum_add_distrib, hx r, hy r, add_zero]

/-- A matrix is lifted entry by entry, and zeros stay zeros. -/
theorem exists_entrywise_lift {c : CodeName} (lift : ∀ a, ∃ x, S.tables.IsWord c x ∧ x 0 = a) (M : S.Matrix) :
    ∃ M' : Fin φ.length → S.Matrix, M' 0 = M ∧ S.tables.Member c M' ∧ ∀ k u v, M u v = 0 → M' k u v = 0 := by
  classical
  choose x word first using lift
  refine ⟨fun k => .of fun u v => if M u v = 0 then 0 else x (M u v) k, ?_, fun u v => ?_, fun _ _ _ => (ite_eq_left ·)⟩
  · exact Matrix.ext fun u v => by simp +contextual [first]
  · by_cases zero : M u v = 0 <;> simp only [Matrix.of_apply, zero, ite_true, ite_false]
    exacts [(words S c).zero_mem, word _]

theorem exists_isLift (lifts : S.tables.Lifts) (H : Register S) : ∃ Z, IsLift H Z := by
  choose X firstX memberX _ using exists_entrywise_lift lifts.lift_factor
  choose G firstG memberG support using exists_entrywise_lift lifts.lift_product
  choose known same using fun k σ ℓ => KnownMatrix.exists_eq ((H.sparse σ ℓ).sparse.of_support (support _ k))
  refine ⟨fun k => ⟨known k, fun ℓ => X (H.left ℓ) k, fun ℓ => X (H.right ℓ) k⟩,
    ⟨funext fun _ => firstX _, fun _ => memberX _⟩, ⟨funext fun _ => firstX _, fun _ => memberX _⟩, fun σ ℓ => ?_⟩
  simp only [LiftsKnown, same]
  exact ⟨firstG _, fun _ u v _ => memberG _ u v⟩

/-- The pairs of coefficients that contribute to coefficient `k` of a product. -/
def pairs (k : Fin φ.length) : Finset (Fin φ.length × Fin φ.length) := {a | a.1.val + a.2.val = k.val}

/-- Coefficient `k` of the sparse part plus the product of the factors. -/
def lifted (Z : Fin φ.length → Register S) (σ : BitVec S.κ) (ℓ : BitVec S.j) (k : Fin φ.length) : S.Matrix :=
  ((Z k).sparse σ ℓ).toMatrix + ∑ a ∈ pairs k, (Z a.1).left ℓ * Δ σ * (Z a.2).right ℓ

variable {H : Register S} {Z : Fin φ.length → Register S}

/-- An entry is that of the sparse part, plus products of entries of the factors. -/
theorem lifted_apply (σ ℓ u v) : (fun k => lifted Z σ ℓ k u v) = (fun k => ((Z k).sparse σ ℓ).toMatrix u v) +
    ∑ w : Fin (2 ^ ν) with BitVec.ofNat S.κ w.val = σ,
      convolution (fun k => (Z k).left ℓ u w) fun k => (Z k).right ℓ w v := by
  funext k
  have entry (X Y : S.Matrix) :
      (X * Δ σ * Y : S.Matrix) u v = ∑ w : Fin (2 ^ ν) with BitVec.ofNat S.κ w.val = σ, X u w * Y w v := by
    rw [Matrix.mul_apply, sum_filter]
    simp [Δ]
  simp only [lifted, Matrix.add_apply, Pi.add_apply, Matrix.sum_apply, Finset.sum_apply, entry]
  rw [sum_comm]
  simp only [pairs, convolution, sum_filter, Fintype.sum_prod_type]

/-- The lifted matrix has the right values at the places. -/
theorem IsLift.first (h : IsLift H Z) (σ ℓ) : lifted Z σ ℓ 0 = H.value σ ℓ := by
  obtain ⟨⟨left, -⟩, ⟨right, -⟩, sparse⟩ := h
  rw [Register.value, ← left, ← right, ← (sparse σ ℓ).1, lifted,
    sum_eq_single_of_mem (0, 0) (by simp [pairs]) fun a mem ne => (ne (by simpa [pairs, Prod.ext_iff] using mem)).elim]

/-- Its entries are functions. -/
theorem IsLift.member (h : IsLift H Z) (lifts : S.tables.Lifts) (σ ℓ) : S.tables.Member .product (lifted Z σ ℓ) := by
  obtain ⟨⟨-, left⟩, ⟨-, right⟩, sparse⟩ := h
  intro u v
  rw [lifted_apply]
  refine (words S .product).add_mem ?_ ((words S .product).sum_mem fun w _ => lifts.mul (left ℓ u w) (right ℓ w v))
  by_cases zero : ∀ k, ((Z k).sparse σ ℓ).toMatrix u v = 0
  · simp only [zero]
    exact (words S .product).zero_mem
  · exact (not_forall.1 zero).elim fun k => (sparse σ ℓ).2 k u v

variable [Fintype K]

section
variable {Γ : Type} [Context Γ] {S : Stages K φ Γ} {e : Γ → ℕ}

@[checkable] theorem checks_liftsKnown {G : ∀ γ, (S γ).Known} {G' : ∀ γ, Fin φ.length → (S γ).Known} (hS : Accessible S)
    (hG : Accessible G) (hG' : Accessible G') (le : ∀ γ, 9 * logOrder γ / 8 ≤ e γ) :
    Checkable e fun γ => LiftsKnown (G γ) (G' γ) := by checkable

@[checkable] theorem liftsKnown_inNP {G : ∀ γ, (S γ).Known} {G' : ∀ γ, Fin φ.length → (S γ).Known}
    (hS : PolyAccessible S) (hG : PolyAccessible G) (hG' : PolyAccessible G') :
    InNP fun γ => LiftsKnown (G γ) (G' γ) := by unfold LiftsKnown; checkable

@[checkable] theorem liftsFactor_inNP {X : ∀ γ, (S γ).NewFamily} {X' : ∀ γ, Fin φ.length → (S γ).NewFamily}
    (hS : PolyAccessible S) (hX : PolyAccessible X) (hX' : PolyAccessible X') :
    InNP fun γ => LiftsFactor (X γ) (X' γ) := by checkable

end

/-- In each batch, the new registers lift the register `source`. -/
abbrev AllLift (source : V) : JointProperty K φ (V ⊕ Fin φ.length) :=
  fun _ _ H => ∀ w, IsLift (H (.inl source) w) fun k => H (.inr k) w

/-- This takes a constant number of equations for each batch. -/
theorem costs_allLift (source : V) : Costs 0 (AllLift (K := K) (φ := φ) source) := by
  intro Γ _ S H hS hH
  choose G a b hG ha hb same using hH
  obtain rfl := funext same
  have new := reads_new hG
  dsimp only [AllLift, IsLift, LiftsFactor]
  refine .of_cheap (expressible_all (fun γ => (S γ).batches_le) (.and ?_ (.and ?_ (expressible_known (by checkable)))))
  all_goals exact .and (.same (by checkable) (by checkable)) (.member (by checkable) _ fun _ => .unknown (by checkable))

theorem supplies_lift (source : V) :
    Supplies (K := K) (φ := φ) (fun _ _ H => IsLift (H source)) fun _ _ H => IsLift (H source) := by
  refine fun _ _ _ h => h.step (Honest := AllLift source) (costs_allLift source)
    (fun Γ _ S H hS hH => by checkable [reads_new hH]) (fun _ _ _ H _ _ => .of_ready fun γ ready _ => ?_)
    (fun _ _ _ _ lift w post => ⟨_, lift w, post⟩) fun _ _ _ _ pre lift => ⟨lift, fun w => pre w _ (lift w)⟩
  choose Z lift using fun w => exists_isLift ready.lifts (H source γ w)
  exact ⟨fun k w => Z w k, lift⟩

/-- **Lifting can be implemented.** -/
theorem implementable_lift (source : V) :
    Implementable (K := K) (φ := φ) fun _ S _ x z => S.tables.Member .product z ∧ z 0 = x source := by
  let terms (k : Fin φ.length) : List (Summand φ (V ⊕ Fin φ.length)) :=
    .sparsePart (.inr k) :: (pairs k).toList.map fun a => .factors (.inr a.1) (.inr a.2)
  have result {ν} (S : Stage K φ ν) (H : V → Register S) (Z σ ℓ) (lifts : S.tables.Lifts) (lift : IsLift (H source) Z) :
      (S.tables.Member .product fun k => sumOf (terms k) (Sum.elim H Z) σ ℓ) ∧
        sumOf (terms 0) (Sum.elim H Z) σ ℓ = (H source).value σ ℓ := by
    simp only [sumOf, terms, List.map_cons, List.sum_cons, List.map_map, sum_map_toList]
    exact ⟨lift.member lifts σ ℓ, lift.first σ ℓ⟩
  refine (supplies_lift source).implementable terms (fun ν S G k σ ℓ _ => ?_) (fun _ => result) fun _ => result
  simp only [knownSum, terms, List.map_cons, List.sum_cons, List.map_map, sum_map_toList, Function.comp_def,
    Summand.known, sum_const_zero, add_zero]
  exact (G (.inr k) σ ℓ).sparse.mono (Nat.pow_le_pow_right two_pos (by omega))

end RigidMatrices.Round
