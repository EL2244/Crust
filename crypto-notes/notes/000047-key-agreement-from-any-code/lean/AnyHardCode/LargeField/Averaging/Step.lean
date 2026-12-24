import AnyHardCode.LargeField.Averaging.Counting
import AnyHardCode.LargeField.Averaging.Like
import AnyHardCode.LargeField.Averaging.Orbit
import AnyHardCode.LargeField.Averaging.Transfer

/-! # One averaging step

**Lemma 8.1.** Suppose that no projector is preserved by the symmetries of a marked code `y`. Then none is preserved by the
symmetries that also keep a new mark `o`, since such a projector could be averaged over the orbit of `o`.

All that matters about projectors is that they form an affine space `Ψ y` of functions on the pairs, which moves with `y`
under masks. -/

noncomputable section
namespace AnyHardCode.LargeField
open Complexity Finset Gate

variable {F : Type} [Field F] [Fintype F] [Coded F] {G Y ι Ω : Type} [Group G] [Finite G] [Coded G] [MulAction G Y] [Finite Y]
  [Coded Y] [MulAction G Ω] [Fintype Ω] [Coded Ω] [DecidableEq Ω] [Fintype ι] [Coded ι] [DecidableEq ι]

/-- The paper's line `A_j`: no function of `Ψ` is preserved by the symmetries of `y`. A share is written for each two pairs,
in the alphabet of `y` marked at the one and `y` marked at the other. -/
@[efficient] def noneFits (H : Masking G) (Ψ : Gate F Ω) (y : Y) : Line F :=
  gate (chains Ψ) fun e => literal F H (y, e.1) (y, e.2)

/-- The ways `mark y i` of adding a mark to `y` travel with a mask `g`, which renames them by `σ g`. There are so few that one
can divide by their number. -/
structure IsMarking (F : Type) [Field F] (y : Y) (mark : Y → ι → Y) (σ : G → ι → ι) : Prop where
  injective : ∀ g, Function.Injective (σ g)
  travels : ∀ g i, g • mark y i = mark (g • y) (σ g i)
  few : Fintype.card ι < ringChar F

/-- The functions of `Ψ y` move with `y`. -/
def IsCovariant (G : Type) [Group G] [MulAction G Y] [MulAction G Ω] (Ψ : Y → Gate F Ω) : Prop :=
  ∀ (g : G) y t f, (Ψ (g • y)).Shares t f ↔ (Ψ y).Shares t fun γ => f (g • γ)

/-- The matrices in which every row and every column has the sum `w`. -/
@[efficient] def stochastic (ι : Type) [Fintype ι] [Coded ι] (w : F) : Gate F (ι × ι) :=
  ofEquations (fun s M i => ∑ k, M (i, k) - w * s) (fun _ _ _ _ _ _ => by simp only [sum_add_distrib, ← mul_sum]; ring) ⊓
    ofEquations (fun s M k => ∑ i, M (i, k) - w * s) fun _ _ _ _ _ _ => by simp only [sum_add_distrib, ← mul_sum]; ring

omit [DecidableEq ι] in
theorem shares_stochastic {w s : F} {M : ι × ι → F} :
    (stochastic ι w).Shares s M ↔ (∀ i, ∑ k, M (i, k) = w * s) ∧ ∀ k, ∑ i, M (i, k) = w * s := by
  simp only [stochastic, shares_inf, shares_ofEquations, sub_eq_zero]

/-- **Step (1).** The chain is copied onto the pairs with a new mark, which may be anywhere, and is divided by `b`. -/
@[efficient] def markAnywhere (H : Masking G) (Ψ : Gate F Ω) (y : Y) (mark : Y → ι → Y) (σ : G → ι → ι)
    (marking : IsMarking F y mark σ) (b : F) (nonzero : b ≠ 0) :
    noneFits H Ψ y ⊢ gate (chains (summing ι Ψ b)) fun e => literal F H (mark y e.1.1, e.1.2) (mark y e.2.1, e.2.2) :=
  (inGate (chains Ψ) fun e => addMark H (y, e.1) (y, e.2) (fun z i => (mark z.1 i, z.2)) σ (fun _ => stochastic ι b⁻¹)
    marking.injective (fun g i => Prod.ext (marking.travels g i) rfl) (fun g i => Prod.ext (marking.travels g i) rfl)
    ⟨b⁻¹, by simp [shares_stochastic]⟩ fun g _ s M => by
      have bijective := Finite.injective_iff_bijective.1 (marking.injective g)
      simp only [shares_stochastic]
      exact and_congr (forall_congr' fun i => by rw [bijective.sum_comp fun k => M (i, k)]) bijective.2.forall) ≫
  flatten (κ := (ι × Ω) × ι × Ω) (chains Ψ) (fun _ => stochastic ι b⁻¹)
    (fun e p => literal F H (mark y p.1, e.1) (mark y p.2, e.2)) _ (fun e => (e.1.2, e.2.2)) (fun e => (e.1.1, e.2.1))
    fun s c θ chain matrices => shares_chains.2 fun t f shares => by
      have edge (e : Ω × Ω) :
          ∑ p, θ e p * (f (p.1, e.1) - f (p.2, e.2)) = b⁻¹ * (c e * (∑ i, f (i, e.1) - ∑ i, f (i, e.2))) := by
        obtain ⟨rows, columns⟩ := shares_stochastic.1 (matrices e)
        simp only [mul_sub, sum_sub_distrib]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
        simp only [← sum_mul, rows, columns, mul_sum, mul_assoc]
      calc _ = ∑ q : (Ω × Ω) × ι × ι, θ q.1 q.2 * (f (q.2.1, q.1.1) - f (q.2.2, q.1.2)) :=
            Fintype.sum_equiv ⟨fun e => ((e.1.2, e.2.2), e.1.1, e.2.1), fun q => ((q.2.1, q.1.1), q.2.2, q.1.2), fun _ => rfl,
              fun _ => rfl⟩ _ _ fun _ => rfl
        _ = s * t := by
          rw [Fintype.sum_prod_type, sum_congr rfl fun e _ => edge e, ← mul_sum,
            shares_chains.1 chain _ _ (shares_pullback.1 shares), mul_left_comm s, inv_mul_cancel_left₀ nonzero]

section
variable (H : Masking G) (z : ι → Y) (o : ι)

/-- The claim that the mark `i` is in the orbit of `o`, where `z i` is the code with the mark `i`. -/
abbrev inOrbit (F : Type) [Field F] [Fintype F] [Coded F] (i : ι) : Line F := literal F H (z o) (z i)

variable (F) (t : ℕ)

/-- The orbit is larger than we thought. -/
@[efficient] abbrev larger : Line F := gate (moreThan F ι (t + 1)) fun i => inOrbit H z o F i

/-- What an entry of the matrix claims: a pair with the mark `o` is like a pair with the mark `i`, or `i` is no member. -/
@[efficient] def related (k : (Ω ⊕ Unit) × ι × Ω) : Line F :=
  Sum.elim (fun γ => literal F H (z o, γ) (z k.2.1, k.2.2)) (fun _ => others (fun i => inOrbit H z o F i) t k.2.1) k.1

/-- What an edge of the averaged chain claims. An edge to the extra vertex joins a member to a non-member. -/
@[efficient] def averagedEdge (e : (Ω ⊕ Unit) × (Ω ⊕ Unit)) : Line F :=
  Sum.elim (fun γ => Sum.elim (fun δ => literal F H (z o, γ) (z o, δ)) (fun _ => larger F H z o t) e.2)
    (fun _ => Sum.elim (fun _ => larger F H z o t) (fun _ => .blank F) e.2) e.1

variable {F}

/-- A true edge stays true when both its ends are moved. -/
@[efficient] def moveEnds (few : Fintype.card ι < ringChar F) (v v' : ι × Ω) (u u' : Ω ⊕ Unit) :
    literal F H (z v.1, v.2) (z v'.1, v'.2) ⋏ related F H z o t (u, v) ⋏ related F H z o t (u', v') ⊢
      averagedEdge F H z o t (u, u') :=
  match u, u' with
  | .inl _, .inl _ => derive edge & first & second => transitive ⟮transitive ⟮first, edge⟯, reverse ⟮second⟯⟯
  | .inl γ, .inr _ => derive edge & first & nonMember =>
    have member := forget (z o, γ) (z v'.1, v'.2) ⟮transitive ⟮first, edge⟯⟯
    clash few (fun i => inOrbit H z o F i) t v'.1 ⟮member, nonMember⟯
  | .inr _, .inl δ => derive edge & nonMember & second =>
    have member := forget (z o, δ) (z v.1, v.2) ⟮transitive ⟮second, reverse ⟮edge⟯⟯⟯
    clash few (fun i => inOrbit H z o F i) t v.1 ⟮member, nonMember⟯
  | .inr _, .inr _ => toBlank _

/-- A spoke is a true edge with one end moved, or else a loop with one end moved. We move its other end. -/
@[efficient] def moveSpoke (few : Fintype.card ι < ringChar F) (u u' : Ω ⊕ Unit) (v : ι × Ω) :
    (⋁ w : (ι × Ω) × Bool, literal F H (z w.1.1, w.1.2) (z v.1, v.2) ⋏ related F H z o t (u, cond w.2 w.1 v)) ⋏
      related F H z o t (u', v) ⊢ averagedEdge F H z o t (u, u') :=
  let edgeFrom (w : ι × Ω) := literal F H (z w.1, w.2) (z v.1, v.2)
  let orLoop (w : ι × Ω) : ∀ b, edgeFrom w ⊢ edgeFrom (cond b w v) :=
    Derivation.onBool (fun _ => edgeFrom w) (fun b => edgeFrom (cond b w v)) (.refl _)
      (trueLiteral _ H (z v.1, v.2) (z v.1, v.2) (MulAction.mem_orbit_self _))
  derive spoke & second => spoke.cases fun w => assume edge & first =>
    moveEnds H z o t few (cond w.2 w.1 v) v u u' ⟮orLoop w.1 w.2 ⟮edge⟯, first, second⟯

/-- The edges between a pair and the extra vertex. -/
@[efficient] def extraEdges (Ω : Type) [Fintype Ω] [Coded Ω] [DecidableEq Ω] : Finset ((Ω ⊕ Unit) × (Ω ⊕ Unit)) :=
  (univ.image fun γ => (.inl γ, .inr ())) ∪ univ.image fun γ => (.inr (), .inl γ)

/-- **Step (6).** Either the averaged chain avoids the extra vertex, or it joins a member to a non-member. -/
@[efficient] def dropExtraVertex (Ψ : Gate F Ω) :
    gate (chains (grounded Ψ)) (averagedEdge F H z o t) ⊢ noneFits H Ψ (z o) ⋎ larger F H z o t :=
  escape (Θ := larger F H z o t) _ _ (extraEdges Ω)
    (fun e => .ofEq (by rcases e with ⟨⟨_ | _, _ | _⟩, extra⟩ <;> first | rfl | simp [extraEdges] at extra)) ≫
  inOr (d' := .refl _) <|
    linear (τ := Ω × Ω) (B := fun e => literal F H (z o, e.1) (z o, e.2)) _ (chains Ψ) (fun e => (.inl e.1, .inl e.2))
      (fun e => e) (fun _ => 1) (fun _ => .ofEq rfl) fun s c h => shares_chains.2 fun t f shares => by
        obtain ⟨chain, zero⟩ := shares_without.1 h
        have leaving (γ) := zero (.inl γ, .inr ()) (by simp [extraEdges])
        have entering (γ) := zero (.inr (), .inl γ) (by simp [extraEdges])
        rw [sum_terms, ← shares_chains.1 chain t (Sum.elim f fun _ => 0) ⟨shares, shares_ofEquations.2 fun _ => rfl⟩]
        simp [Fintype.sum_prod_type, Fintype.sum_sum_type, leaving, entering]

/-- **Steps (5) to (7).** The average of the chain is a chain on the pairs with the mark `o`, unless the orbit is larger
than we thought. -/
@[efficient] def average (few : Fintype.card ι < ringChar F) (Ψ : Gate F Ω) (b : F) :
    (gate (chains (summing ι Ψ b)) fun e => literal F H (z e.1.1, e.1.2) (z e.2.1, e.2.2)) ⋏
      gate (averages (grounded Ψ) (summing ι Ψ b) fun _ => 1) (related F H z o t) ⊢
        noneFits H Ψ (z o) ⋎ larger F H z o t :=
  derive chain & matrix =>
    have spokes := toSpokes _ _ _ _ ⟮chain, matrix⟯
    have averaged : gate (chains (grounded Ψ)) (averagedEdge F H z o t) :=
      ofSpokes _ _ (moveSpoke H z o t few) ⟮spokes, matrix⟯
    dropExtraVertex H z o t Ψ ⟮averaged⟯

end

/-- **Step (4).** A symmetry that takes `a` to `b` gives a matrix that takes the functions of the one to those of the other. -/
@[efficient] def asMatrix (H : Masking G) (Ψ : Y → Gate F Ω) (covariant : IsCovariant G Ψ) (a b : Y) :
    literal F H a b ⊢ gate (averages (Ψ a) (Ψ b) fun _ => 1) fun p => literal F H (a, p.1) (b, p.2) :=
  addMark H a b (fun y (γ : Ω) => (y, γ)) (fun g γ => g • γ) (fun y => averages (Ψ a) (Ψ y) fun _ => 1) MulAction.injective
    (fun _ _ => rfl) (fun _ _ => rfl) ⟨1, by simp [shares_averages]⟩ fun g y s M => by
      simp only [shares_averages, covariant g]
      exact and_congr_right' (MulAction.surjective g).forall

/-- **Lemma 8.1, one averaging step.** -/
@[efficient] def averagingStep (H : Masking G) (Ψ : Y → Gate F Ω) (covariant : IsCovariant G Ψ) (y : Y) (mark : Y → ι → Y)
    (σ : G → ι → ι) (marking : IsMarking F y mark σ) (same : ∀ i, Ψ (mark y i) = Ψ y) (o : ι) :
    noneFits H (Ψ y) y ⊢ noneFits H (Ψ y) (mark y o) :=
  let own (Γ : Line F) : Γ ⊢ inOrbit H (mark y) o F o := trueLiteral Γ H _ _ (MulAction.mem_orbit_self _)
  excludedMiddle marking.few (fun i => inOrbit H (mark y) o F i) o (own _) fun t =>
    let L := related (Ω := Ω) F H (mark y) o t
    let columns (i : ι) : inOrbit H (mark y) o F i ⊢ gate (sortedMarks (Ψ y) {i} 1) L :=
      asMatrix H Ψ covariant _ _ ≫ .ofEq (by rw [same, same]; rfl) ≫ member (Ψ y) L i
    derive chain & decided =>
      -- Each mark is a member of the orbit or a supposed non-member. We relate the members to `o` and count them.
      have sorted := sortMarks (Ψ y) L o (own _ ≫ columns o)
        (fun i => conjunct _ i ≫ inOr (nonMember (Ψ y) L i fun _ => .ofEq rfl) (columns i)) ⟮decided⟯
      sorted.cases fun b matrix =>
        -- There are `b + 1` members, and we can divide by that number.
        have few : b + 1 < ringChar F := marking.few.trans_le' (b.2.trans_eq (card_erase_add_one (mem_univ o)))
        have nonzero : ((b + 1 : ℕ) : F) ≠ 0 := mt ringChar.dvd (Nat.not_dvd_of_pos_of_lt b.1.succ_pos few)
        have copied := markAnywhere H (Ψ y) y mark σ marking (b + 1 : ℕ) nonzero ⟮chain⟯
        average H (mark y) o t marking.few (Ψ y) (b + 1 : ℕ)
          ⟮copied, matrix.cast (by simp only [sortedMarks, insert_erase (mem_univ o), mem_univ, ite_true]; rfl)⟯

end AnyHardCode.LargeField
