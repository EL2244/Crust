import SumsOfProducts.Views.OneAxis

/-!
# The transfer system (Steps 2 and 3 of Proposition 11.8)

Every axis of an old player's tensor is cut as in Lemma 11.7, so the tensor falls into pieces that are indexed by one
long word. The labels are encoded by a list-decodable code. For all but a few labels, the long word is far from the
codeword on all but a few axes, and a collector with such a label has the piece, if it may disregard those axes.
-/

noncomputable section

namespace SumsOfProducts.Views

open Module Finset Submodule TensorFamily

/-- A way to carry spaces of vectors on the alphabet over to the axis. It multiplies dimensions by at most `E`, and any
function that the symbol `a` allows can stand for the unit vector of `a`. -/
structure Carrier {A : Type} [DecidableEq A] {W : ℕ} (E : ℕ) (allowed : A → View (Fin W)) where
  image : View A → View (Fin W)
  finrank_image : ∀ D, finrank 𝔽₂ (image D) ≤ E * finrank 𝔽₂ D
  exists_map : ∀ a f, ∃ T : (A → 𝔽₂) →ₗ[𝔽₂] (Fin W → 𝔽₂),
    T (Pi.single a 1) = f ∧ (f ∈ allowed a → ∀ D : View A, ∀ x ∈ D, T x ∈ image D)

theorem nonempty_carrier {A : Type} [Fintype A] [DecidableEq A] {W E : ℕ} {allowed : A → View (Fin W)}
    (small : ∀ a, finrank 𝔽₂ (allowed a) ≤ E) : Nonempty (Carrier E allowed) := by
  have spanning (a) : ∃ g : Fin E → Fin W → 𝔽₂, allowed a ≤ span 𝔽₂ (Set.range g) := by
    obtain ⟨basis, -, spans⟩ := (allowed a).exists_linearIndependent_span_eq rfl
    obtain ⟨g, -, longer⟩ := (IsList.range (m := E) (S := Set.univ) (g := basis) (by simpa using small a)
      fun _ => trivial).exists_tuple trivial
    exact ⟨g, spans.ge.trans (span_mono longer)⟩
  choose g spans using spanning
  let T (k : Fin E) : (A → 𝔽₂) →ₗ[𝔽₂] (Fin W → 𝔽₂) := Fintype.linearCombination 𝔽₂ (g · k)
  have unit (k a) : T k (Pi.single a 1) = g a k := by simp [T]
  refine ⟨fun D => ⨆ k, D.map (T k), fun D => (finrank_iSup_le _).trans ?_, fun a f => ?_⟩
  · simpa using sum_le_card_nsmul univ _ _ fun k _ => finrank_map_le (T k) D
  by_cases hf : f ∈ allowed a
  · obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun 𝔽₂).1 (spans a hf)
    refine ⟨∑ k, c k • T k, by simp [unit], fun _ D x hx => ?_⟩
    rw [LinearMap.sum_apply]
    exact sum_mem_iSup fun k => smul_mem _ (c k) (mem_map_of_mem hx)
  · exact ⟨(LinearMap.proj a).smulRight f, by simp, fun h => absurd h hf⟩

variable {X S J : Type} {W l Q N E z n q h b Δ : ℕ} {F : TensorFamily X W l} [DecidableEq F.Symbol]
  (carrier : ∀ φ i, Carrier E (F.allowed φ i))

/-- The family with the charts of `F` and a new alphabet, in which the symbol `a` stands for the space `D a`. -/
abbrev carried {A : Type} [Fintype A] (D : A → View F.Symbol) (z : ℕ) : TensorFamily X W l where
  Chart := F.Chart
  Symbol := A
  tolerance := z
  position := F.position
  rest := F.rest
  allowed φ i a := (carrier φ i).image (D a)

theorem bounded_carried [Fintype X] {A : Type} [Fintype A] {D : A → View F.Symbol} {N' w z' : ℕ}
    (bounded : F.Bounded Q N E z) (hA : Fintype.card A ≤ N') (hD : ∀ a, finrank 𝔽₂ (D a) ≤ w) :
    (carried carrier D z').Bounded Q N' (E * w) z' :=
  ⟨bounded.charts, hA, fun φ i a => ((carrier φ i).finrank_image _).trans (Nat.mul_le_mul_left E (hD a)), bounded.rest,
    le_rfl⟩

variable [Fintype J]

/-- If two long words agree in few positions, then there are few axes on which they agree in many. -/
theorem few_close_axes (hb : 0 < b) (agree : Fin l × J → Prop) [DecidablePred agree]
    (far : h * b * #{k | agree k} ≤ Fintype.card (Fin l × J)) :
    #{i | Fintype.card J < h * #{j | agree (i, j)}} ≤ l / b := by
  have total : #{k | agree k} = ∑ i, #{j | agree (i, j)} := by simp only [card_filter, Fintype.sum_prod_type]
  have markov : #{i | Fintype.card J < h * #{j | agree (i, j)}} * (Fintype.card J + 1) ≤ h * #{k | agree k} := by
    rw [total, mul_sum]
    exact (card_nsmul_le_sum _ (fun i => h * #{j | agree (i, j)}) _ fun i hi => (mem_filter.1 hi).2).trans
      (sum_le_sum_of_subset (subset_univ _))
  rw [Fintype.card_prod, Fintype.card_fin] at far
  refine (Nat.le_div_iff_mul_le hb).2 (Nat.le_of_mul_le_mul_right (c := Fintype.card J + 1) ?_ (Nat.succ_pos _))
  nlinarith [Nat.mul_le_mul_right b markov]

variable [DecidableEq J] (C : Cutting F.Symbol J n q h)

/-- An intermediary's space on an axis is spanned by all the pieces for its symbol and class. -/
def Cutting.allPieces (k : F.Symbol × C.Class) : View F.Symbol :=
  span 𝔽₂ (Set.range fun x : Fin n × (J → Option (Fin q)) => C.piece k.1 k.2 x.1 x.2)

theorem Cutting.finrank_allPieces (k : F.Symbol × C.Class) :
    finrank 𝔽₂ (C.allPieces k) ≤ n * (q + 1) ^ Fintype.card J :=
  (finrank_range_le_card _).trans (by simp)

/-- Step 3 of Proposition 11.8. -/
theorem isTransferSystem_carried [Fintype S] (hb : 0 < b) (hz : F.tolerance ≤ z) {code : S → Fin l × J → Fin q}
    (decodable : IsListDecodable (h * b) Δ code) :
    IsTransferSystem Δ F.view (fun a (θ : Fin l → C.Class) => (carried carrier C.allPieces z).view fun i => (a i, θ i))
      fun s : Fin n → S => (carried carrier C.space (z + l / b)).view fun i p j => code (s p) (i, j) := by
  refine ⟨fun a s i => C.classOf (a i) fun p j => code (s p) (i, j), fun a θ p => span_le.2 ?_⟩
  rintro _ ⟨φ, Z, few, r, hr, f, allowed, rfl⟩
  choose T unit carries using fun i => (carrier φ i).exists_map (a i) (f i)
  have cut : r * ∏ i, f i ∘ F.position φ i =
      ∑ η : Fin l → J → Option (Fin q), r * ∏ i, T i (C.piece (a i) (θ i) p (η i)) ∘ F.position φ i := by
    rw [← mul_sum, ← Fintype.prod_sum fun i η => T i (C.piece (a i) (θ i) p η) ∘ F.position φ i]
    refine congrArg _ (prod_congr rfl fun i _ => funext fun x => ?_)
    rw [← unit i, ← C.sum_piece (a i) (θ i) p, map_sum]
    simp only [Function.comp_apply, Finset.sum_apply]
  rw [cut]
  refine Submodule.sum_mem _ fun η _ => subset_span ⟨?_, ?_⟩
  · exact mem_view (F := carried carrier C.allPieces z) φ Z (few.trans hz) hr fun i hi =>
      carries i (allowed i hi) _ _ (subset_span ⟨(p, η i), rfl⟩)
  -- A collector whose label in the place `p` is far from `η` has the piece.
  refine le_trans (Set.ncard_le_ncard fun label missed => ?_) (decodable fun k => η k.1 k.2)
  refine Nat.lt_of_not_le fun far => missed ?_
  simp only [mem_iInf]
  rintro s rfl rfl
  refine mem_view (F := carried carrier C.space (z + l / b)) φ (Z ∪ _)
    ((card_union_le _ _).trans (Nat.add_le_add (few.trans hz) (few_close_axes hb _ far))) hr fun i hi => ?_
  simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_lt] at hi
  exact carries i (allowed i hi.1) _ _ (C.piece_mem (a i) _ p (η i) hi.2)

end SumsOfProducts.Views
