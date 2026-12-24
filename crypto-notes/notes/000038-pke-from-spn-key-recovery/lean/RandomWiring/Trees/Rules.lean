import RandomWiring.Codewords

/-!
# What a tree can produce at its root

A family of words at the root port of a tree is extended outwards, node by node, and each node replaces the demand at
one of its ports by simpler demands at the others. We fix the condition `leaf` that the families at the leaf ports have
to meet, and write the paper's relation `≼` as rules of inference. The rules of this file (Lemma 10.2) hold for every
S-box and every MDS matrix.
-/

namespace RandomWiring
open Complexity Finset Function

variable {F Ω Ω' α β : Type} [Words F] {a s t : ℕ}

section
variable (S : Equiv.Perm F) (M : Matrix (Fin a) (Fin a) F) (leaf : (Ω → F) → Prop)

/-- The family `σ` of words at the root port `p` extends to every tree of radius above `t`. -/
def ExtendableAt (t : ℕ) (p : Port a) (σ : Ω → F) : Prop := ∀ n, t < n → ∀ T : Tree F a n, T.Extends S M leaf p σ

/-- Every tree of radius above `t` can produce any function of `f` at any root port. -/
def Produces (t : ℕ) (f : Ω → α) : Prop := ∀ p (σ : Ω → F), σ.FactorsThrough f → ExtendableAt S M leaf t p σ

end

variable {S : Equiv.Perm F} {M : Matrix (Fin a) (Fin a) F} {leaf : (Ω → F) → Prop} {p : Port a} {σ : Ω → F}

/-! ## Weakening and composing -/

theorem NodeExtends.comp {P : Port a → (Ω → F) → Prop} {Q : Port a → (Ω' → F) → Prop} (node : NodeExtends M p σ P)
    (π : Ω' → Ω) (imp : ∀ q τ, q ≠ p → P q τ → Q q fun x => τ (π x)) : NodeExtends M p (fun x => σ (π x)) Q := by
  obtain ⟨z, root, others⟩ := node
  exact ⟨fun x => z (π x), fun x => root _, fun q ne => imp q _ ne (others q ne)⟩

theorem NodeExtends.mono {P Q : Port a → (Ω → F) → Prop} (node : NodeExtends M p σ P)
    (imp : ∀ q τ, q ≠ p → P q τ → Q q τ) : NodeExtends M p σ Q :=
  node.comp id imp

/-- A family of configurations can be indexed anew. -/
theorem Tree.Extends.comp {leaf' : (Ω' → F) → Prop} {T : Tree F a t} (extend : T.Extends S M leaf p σ) (π : Ω' → Ω)
    (imp : ∀ τ, leaf τ → leaf' fun x => τ (π x)) : T.Extends S M leaf' p fun x => σ (π x) := by
  induction T generalizing p σ with
  | node => exact NodeExtends.comp extend π fun _ τ _ => imp τ
  | attach key far subtree ih => exact NodeExtends.comp extend π fun q _ _ beyond => ih q beyond

theorem ExtendableAt.mono (extend : ExtendableAt S M leaf s p σ) (le : s ≤ t) : ExtendableAt S M leaf t p σ :=
  fun n lt => extend n (by omega)

theorem Produces.mono {f : Ω → α} (produces : Produces S M leaf s f) (le : s ≤ t) : Produces S M leaf t f :=
  fun p σ determined => (produces p σ determined).mono le

/-- A function can be replaced by one that it determines. -/
theorem Produces.of_determines {f : Ω → α} {g : Ω → β} (produces : Produces S M leaf t f)
    (determines : ∀ x y, f x = f y → g x = g y) : Produces S M leaf t g :=
  fun p σ determined => produces p σ fun x y same => determined (determines x y same)

theorem Produces.map {f : Ω → α} (produces : Produces S M leaf t f) (φ : α → β) :
    Produces S M leaf t fun x => φ (f x) :=
  produces.of_determines fun _ _ => congrArg φ

theorem Produces.extendableAt {f : Ω → α} (produces : Produces S M leaf t f) (p : Port a) (φ : α → F) :
    ExtendableAt S M leaf t p fun x => φ (f x) :=
  produces p _ fun _ _ => congrArg φ

/-- A large tree consists of a small tree and further trees at its leaf ports. -/
theorem Tree.exists_top (s : ℕ) {n : ℕ} (T : Tree F a n) (large : t + s + 1 < n) :
    ∃ top : Tree F a (s + 1), ∀ p σ, top.Extends S M (Produces S M leaf t) p σ → T.Extends S M leaf p σ := by
  induction T generalizing s with
  | node => omega
  | attach key far subtree ih =>
    cases s with
    | zero =>
      exact ⟨.node, fun p σ node => NodeExtends.mono node fun q τ _ produces =>
        produces.extendableAt _ (across S (key q) q) _ (by omega) _⟩
    | succ s =>
      choose top beyond using fun q => ih q s (by omega)
      exact ⟨.attach key far top, fun p σ node => NodeExtends.mono node fun q τ _ => beyond q _ _⟩

/-- **Lemma 10.2(b).** Trees can be composed. -/
theorem ExtendableAt.of_trees (trees : ∀ T : Tree F a (s + 1), T.Extends S M (Produces S M leaf t) p σ) :
    ExtendableAt S M leaf (t + s + 1) p σ := by
  intro n large T
  obtain ⟨top, beyond⟩ := T.exists_top (S := S) (M := M) (leaf := leaf) s large
  exact beyond p σ (trees top)

/-- One step outwards. The codewords of the root node may depend on its wires. -/
theorem ExtendableAt.of_node (node : ∀ (key : Port a → F) (far : Port a → Fin a), NodeExtends M p σ fun q τ =>
    ExtendableAt S M leaf t (opposite q (far q)) fun x => across S (key q) q (τ x)) :
    ExtendableAt S M leaf (t + 1) p σ := by
  intro n large T
  cases T with
  | node => omega
  | attach key far subtree => exact (node key far).mono fun q τ _ beyond => beyond _ (by omega) _

/-! ## The rules for one node -/

/-- Every word at one port extends to a codeword. -/
theorem IsMDS.nodeExtends (mds : IsMDS M) (p : Port a) (σ : Ω → F) :
    NodeExtends M p σ fun _ τ => τ.FactorsThrough σ := by
  obtain ⟨z, one, -⟩ := mds.exists_unit_codeword p (I := ∅) (p.elim Fin.pos Fin.pos) (by simp)
  exact ⟨fun x => σ x • z, fun x => by rw [codeword_smul, one, mul_one], fun q _ x y same => by simp only [same]⟩

/-- **Lemma 10.2(a).** A demand can be passed on unchanged. -/
theorem Produces.of_leaf (mds : IsMDS M) {f : Ω → α} (simple : ∀ σ : Ω → F, σ.FactorsThrough f → leaf σ) :
    Produces S M leaf t f := by
  rintro p σ determined n - T
  induction T generalizing p σ with
  | node => exact (mds.nodeExtends p σ).mono fun q τ _ hτ => simple τ fun x y same => hτ (determined same)
  | attach key far subtree ih =>
    exact (mds.nodeExtends p σ).mono fun q τ _ hτ => ih q _ _ fun x y same => congrArg _ (hτ (determined same))

/-- A node can add three words while each of its other ports depends on only two of them. -/
theorem IsMDS.nodeExtends_sum (mds : IsMDS M) (three_le : 3 ≤ a) (p : Port a) (σ₁ σ₂ σ₃ : Ω → F) :
    NodeExtends M p (fun x => σ₁ x + σ₂ x + σ₃ x) fun _ τ => τ.FactorsThrough (fun x => (σ₁ x, σ₂ x)) ∨
      τ.FactorsThrough (fun x => (σ₁ x, σ₃ x)) ∨ τ.FactorsThrough (fun x => (σ₂ x, σ₃ x)) := by
  -- Cover the other ports by three sets of fewer than `a` ports, and let each word vanish on one of them.
  let k : Fin a := ⟨0, by omega⟩
  have unit (I : Finset (Port a)) (small : I.card < a) :=
    mds.exists_unit_codeword p (card_erase_le.trans_lt small) (notMem_erase p I)
  obtain ⟨z₁, one₁, zero₁⟩ := unit (disjSum (univ.erase k) ∅) (by simp; omega)
  obtain ⟨z₂, one₂, zero₂⟩ := unit (disjSum ∅ (univ.erase k)) (by simp; omega)
  obtain ⟨z₃, one₃, zero₃⟩ := unit (disjSum {k} {k}) (by simp; omega)
  refine ⟨fun x => σ₁ x • z₁ + σ₂ x • z₂ + σ₃ x • z₃, fun x => ?_, fun q ne => ?_⟩
  · simp only [codeword_add, codeword_smul, one₁, one₂, one₃, mul_one]
  have vanishes : codeword M z₃ q = 0 ∨ codeword M z₂ q = 0 ∨ codeword M z₁ q = 0 := by
    refine Or.imp (zero₃ q) (Or.imp (zero₂ q) (zero₁ q)) ?_
    rcases q with j | j <;> by_cases first : j = k <;> simp_all
  simp only [codeword_add, codeword_smul, FactorsThrough, Prod.mk.injEq]
  refine vanishes.imp ?_ (Or.imp ?_ ?_) <;> intro zero x y same <;> simp [zero, same.1, same.2]

theorem ExtendableAt.sum (mds : IsMDS M) (three_le : 3 ≤ a) (σ₁ σ₂ σ₃ : Ω → F) (sum : ∀ x, σ x = σ₁ x + σ₂ x + σ₃ x)
    (h₁₂ : Produces S M leaf t fun x => (σ₁ x, σ₂ x)) (h₁₃ : Produces S M leaf t fun x => (σ₁ x, σ₃ x))
    (h₂₃ : Produces S M leaf t fun x => (σ₂ x, σ₃ x)) : ExtendableAt S M leaf (t + 1) p σ := by
  obtain rfl := funext sum
  refine .of_node fun key far => (mds.nodeExtends_sum three_le p σ₁ σ₂ σ₃).mono fun q τ _ two => ?_
  refine Produces.extendableAt (f := τ) ?_ _ _
  rcases two with two | two | two
  · exact h₁₂.of_determines two
  · exact h₁₃.of_determines two
  · exact h₂₃.of_determines two

/-- Every function of one bit is affine. -/
theorem apply_add_add (φ : F2 → F) (b c d : F2) : φ (b + c + d) = φ b + φ c + φ d := by
  have two_equal : b = c ∨ b = d ∨ c = d := by clear φ; decide +revert
  rcases two_equal with rfl | rfl | rfl
  · simp only [CharTwo.add_self_eq_zero, zero_add]
  · simp only [LinearBits.add_add_cancel_middle]
  · simp only [CharTwo.add_cancel_right]

/-- **Lemma 10.2(c).** A sum of three bits reduces to the pairs of these bits. -/
theorem Produces.sum (mds : IsMDS M) (three_le : 3 ≤ a) {f₁ f₂ f₃ : Ω → F2}
    (h₁₂ : Produces S M leaf t fun x => (f₁ x, f₂ x)) (h₁₃ : Produces S M leaf t fun x => (f₁ x, f₃ x))
    (h₂₃ : Produces S M leaf t fun x => (f₂ x, f₃ x)) : Produces S M leaf (t + 1) fun x => f₁ x + f₂ x + f₃ x := by
  intro p σ determined
  obtain ⟨φ, rfl⟩ := (factorsThrough_iff σ).1 determined
  exact .sum mds three_le (φ ∘ f₁) (φ ∘ f₂) (φ ∘ f₃) (fun _ => apply_add_add φ ..) (h₁₂.map (Prod.map φ φ))
    (h₁₃.map (Prod.map φ φ)) (h₂₃.map (Prod.map φ φ))

/-- The function that tells the points of `A` apart and is constant elsewhere. -/
def identityOn [DecidableEq α] (A : Finset α) (u : α) : Option α := Option.guard (· ∈ A) u

theorem identityOn_eq_iff [DecidableEq α] {A : Finset α} {u v : α} :
    identityOn A u = identityOn A v ↔ u = v ∨ u ∉ A ∧ v ∉ A := by
  simp only [identityOn, Option.guard_eq_ite]
  grind

/-- **Lemma 10.2(d).** If a demand is constant outside a set of at least three points, then one node makes the set
smaller. -/
theorem Produces.of_erase [DecidableEq α] (mds : IsMDS M) (three_le : 3 ≤ a) {f : Ω → α} {A : Finset α}
    (large : 2 < A.card) (smaller : ∀ u ∈ A, Produces S M leaf t fun x => identityOn (A.erase u) (f x)) :
    Produces S M leaf (t + 1) fun x => identityOn A (f x) := by
  obtain ⟨u, v, w, hu, hv, hw, uv, uw, vw⟩ := two_lt_card_iff.1 large
  intro p σ determined
  obtain ⟨φ, rfl⟩ := (factorsThrough_iff σ).1 determined
  -- One summand deals with `u`, one with `v`, and one with all other points.
  let point (u y : α) : F := if y = u then φ (some u) - φ none else 0
  let rest (y : α) : F := φ (identityOn ((A.erase u).erase v) y)
  have point_eq {u k y y' : α} (mem : u ∈ A) (ne : u ≠ k)
      (same : identityOn (A.erase k) y = identityOn (A.erase k) y') : point u y = point u y' := by
    have : y = u ↔ y' = u := by rw [identityOn_eq_iff, mem_erase, mem_erase] at same; grind
    simp only [point, this]
  have rest_eq {k y y' : α} (mem : k = u ∨ k = v) (same : identityOn (A.erase k) y = identityOn (A.erase k) y') :
      rest y = rest y' := by
    refine congrArg φ ?_
    simp only [identityOn_eq_iff, mem_erase] at same ⊢
    grind
  refine .sum mds three_le (fun x => point u (f x)) (fun x => point v (f x)) (fun x => rest (f x)) (fun x => ?_)
    ((smaller w hw).of_determines fun x y same => Prod.ext (point_eq hu uw same) (point_eq hv vw same))
    ((smaller v hv).of_determines fun x y same => Prod.ext (point_eq hu uv same) (rest_eq (.inr rfl) same))
    ((smaller u hu).of_determines fun x y same => Prod.ext (point_eq hv uv.symm same) (rest_eq (.inl rfl) same))
  simp only [Function.comp_apply, point, rest, identityOn, Option.guard_eq_ite]
  by_cases is_u : f x = u
  · simp [is_u, uv, hu]
  by_cases is_v : f x = v
  · simp [is_v, uv.symm, hv]
  · simp [is_u, is_v]

end RandomWiring
