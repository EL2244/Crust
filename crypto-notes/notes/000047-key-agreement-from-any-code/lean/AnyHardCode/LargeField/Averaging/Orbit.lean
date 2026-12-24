import AnyHardCode.LargeField.Averaging.Chains
import AnyHardCode.Tactic.Derive

/-! # Sorting the marks into members and non-members

Steps (3) and (4) of Lemma 8.1. A new mark `i` is a member if it is in the orbit of the mark `o`. A member comes with a
matrix that relates the pairs with the mark `i` to the pairs with the mark `o`. For a non-member, we relate the pairs to one
extra vertex, at which all functions vanish. We put these matrices side by side, and count the members as we go. -/

noncomputable section
namespace AnyHardCode.LargeField
open Complexity Finset Gate

variable {F : Type} [Field F] [Fintype F] [Coded F] {ι Ω : Type} [Fintype ι] [Coded ι] [DecidableEq ι] [Fintype Ω]
  [Coded Ω] [DecidableEq Ω]

/-- Two sharings of the secret on the same lines may be added. -/
@[efficient] def addSharings (Ξ Ξ' Θ : Gate F ι) (A : ι → Line F)
    (sum : ∀ s c c', Ξ.Shares s c → Ξ'.Shares s c' → Θ.Shares s fun i => c i + c' i) : gate Ξ A ⋏ gate Ξ' A ⊢ gate Θ A :=
  pairUp Ξ Ξ' A A ≫ linear (τ := ι ⊕ ι) (A := Sum.elim A A) (B := A) _ Θ (fun t => t)
    (fun t => Sum.elim (fun i => i) (fun i => i) t) (fun _ => 1) (fun t => .ofEq (by cases t <;> rfl)) fun s c h =>
      (sum s _ _ h.1 h.2).congr rfl fun i => by rw [Fintype.sum_sum_type]; simp

/-- The functions of `Ψ`, with the value 0 at an extra vertex. -/
@[efficient] def grounded (Ψ : Gate F Ω) : Gate F (Ω ⊕ Unit) :=
  Ψ.preimage (fun _ f γ => f (.inl γ)) (fun _ _ _ _ _ _ => rfl) ⊓
    ofEquations (fun _ f (u : Unit) => f (.inr u)) fun _ _ _ _ _ _ => rfl

/-- The families of functions whose sum is `b` times a function of `Ψ`. -/
@[efficient] def summing (ι : Type) [Fintype ι] [Coded ι] (Ψ : Gate F Ω) (b : F) : Gate F (ι × Ω) :=
  Ψ.pullback (fun t _ => b * t) (fun _ f γ => ∑ i, f (i, γ)) (fun _ _ _ _ _ _ => by ring) fun _ _ _ _ _ _ => by
    simp only [sum_add_distrib, ← mul_sum]

/-- The matrices for the marks in `S`, of which `b` are members. This is the paper's `D(S, b)`, refined. -/
@[efficient] def sortedMarks (Ψ : Gate F Ω) (S : Finset ι) (b : ℕ) : Gate F ((Ω ⊕ Unit) × ι × Ω) :=
  averages (grounded Ψ) (summing ι Ψ b) fun v => if v.1 ∈ S then 1 else 0

variable {Ψ : Gate F Ω}

omit [DecidableEq Ω] in
theorem shares_sortedMarks {S : Finset ι} {b : ℕ} {s : F} {M : (Ω ⊕ Unit) × ι × Ω → F} : (sortedMarks Ψ S b).Shares s M ↔
    (∀ t f, Ψ.Shares t f → Ψ.Shares (b * (s * t)) fun δ => ∑ i, ∑ γ, M (.inl γ, i, δ) * f γ) ∧
      ∀ i δ, ∑ γ, M (.inl γ, i, δ) + M (.inr (), i, δ) = if i ∈ S then s else 0 := by
  simp only [sortedMarks, shares_averages, grounded, summing, shares_inf, shares_preimage, shares_pullback,
    shares_ofEquations, Fintype.sum_sum_type]
  refine and_congr ⟨fun h t f shares => ?_, fun h t f shares => ?_⟩ (by simp)
  · simpa using h t (Sum.elim f fun _ => 0) ⟨shares, fun _ => rfl⟩
  · simpa [shares.2] using h t _ shares.1

variable (Ψ) (L : (Ω ⊕ Unit) × ι × Ω → Line F)

/-- The columns of a member. -/
@[efficient] def member (i : ι) :
    (gate (averages Ψ Ψ fun _ => 1) fun p => L (.inl p.1, i, p.2)) ⊢ gate (sortedMarks Ψ {i} 1) L :=
  linear (τ := Ω × Ω) (B := L) _ _ (fun p => p) (fun p => (.inl p.1, i, p.2)) (fun _ => 1) (fun _ => .refl _) fun s M h => by
    obtain ⟨maps, columns⟩ := shares_averages.1 h
    refine Shares.congr (s := s) (c := fun k => if i = k.2.1 then Sum.elim (fun γ => M (γ, k.2.2)) (fun _ => 0) k.1 else 0)
      (shares_sortedMarks.2 ⟨fun t f shares => (maps t f shares).congr (by simp) fun δ => ?_, fun j δ => ?_⟩) rfl ?_
    · rw [sum_comm]; simp
    · by_cases eq : i = j <;> simp [eq, eq_comm (a := j), columns]
    · rintro ⟨γ | _, j, δ⟩ <;> by_cases eq : i = j <;> simp [eq, Fintype.sum_prod_type_right, ite_and]

/-- The columns of a non-member. -/
@[efficient] def nonMember {N : Line F} (i : ι) (d : ∀ δ, N ⊢ L (.inr (), i, δ)) : N ⊢ gate (sortedMarks Ψ {i} 0) L :=
  each d ≫ linear (τ := Ω) (B := L) _ _ (fun δ => δ) (fun δ => (.inr (), i, δ)) (fun _ => 1) (fun _ => .refl _) fun s c h =>
    shares_sortedMarks.2 ⟨fun t f _ => by simpa using Ψ.shares_zero, fun j δ => by
      by_cases eq : i = j <;> simp [eq, eq_comm (a := j), shares_all.1 h]⟩

/-- Putting the columns of one more mark beside the others. -/
@[efficient] def beside {S S' : Finset ι} {i : ι} {b β b' : ℕ} (fresh : i ∉ S) (marks : S' = insert i S) (count : b' = b + β) :
    gate (sortedMarks Ψ S b) L ⋏ gate (sortedMarks Ψ {i} β) L ⊢ gate (sortedMarks Ψ S' b') L :=
  addSharings _ _ _ L fun s M M' h h' => by
    obtain ⟨maps, columns⟩ := shares_sortedMarks.1 h
    obtain ⟨maps', columns'⟩ := shares_sortedMarks.1 h'
    subst marks count
    refine shares_sortedMarks.2 ⟨fun t f shares => ((maps t f shares).add (maps' t f shares)).congr (by push_cast; ring)
      fun δ => by simp only [add_mul, sum_add_distrib], fun j δ => ?_⟩
    rw [sum_add_distrib, add_add_add_comm, columns, columns']
    by_cases eq : j = i <;> simp [eq, fresh]

/-- **All the marks, with the number of members.** That number is not 0, because `o` is a member. -/
@[efficient] def sortMarks {Γ : Line F} (o : ι) (own : Γ ⊢ gate (sortedMarks Ψ {o} 1) L)
    (decide : ∀ i, Γ ⊢ gate (sortedMarks Ψ {i} 0) L ⋎ gate (sortedMarks Ψ {i} 1) L) :
    Γ ⊢ ⋁ b : Fin (#(univ.erase o) + 1), gate (sortedMarks Ψ (insert o (univ.erase o)) (b + 1)) L :=
  let A (S : Finset ι) (b : Fin (#S + 1)) : Line F := gate (sortedMarks Ψ (insert o S) (b + 1)) L
  let next (S : Finset ι) (i : univ.erase o) (new : i.1 ∉ S) : Γ ⋏ (⋁ b, A S b) ⊢ Γ ⋏ ⋁ b, A (insert i.1 S) b :=
    have fresh : i.1 ∉ insert o S := by simp [new, ne_of_mem_erase i.2]
    have count : #(insert i.1 S) = #S + 1 := card_insert_of_notMem new
    derive premise & sorted => premise & sorted.cases fun b old => (decide i.1 ⟮premise⟯).elim
      (fun nonMember => .intro ⟨b, by omega⟩ (beside Ψ L fresh (insert_comm ..) rfl ⟮old, nonMember⟯))
      (fun member => .intro ⟨b + 1, by omega⟩ (beside Ψ L fresh (insert_comm ..) rfl ⟮old, member⟯))
  both (.refl Γ) (own ≫ disjunct (A ∅) ⟨0, Nat.succ_pos _⟩) ≫
    .induct (fun S => Γ ⋏ ⋁ b, A S b) (univ.erase o) next ≫ right

end AnyHardCode.LargeField
