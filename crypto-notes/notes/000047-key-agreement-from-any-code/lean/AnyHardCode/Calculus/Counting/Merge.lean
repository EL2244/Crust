import AnyHardCode.Calculus.Counting.Thresholds

/-! # The sizes of disjoint sets add

The rule `merge` multiplies two sharings as `Moments.Counts.mul` describes. The linear functions that occur as factors are
first added to each sharing, on true lines. -/

noncomputable section
namespace AnyHardCode
open Complexity Moments

namespace Holes
variable {F P : Type} [Field F] [Fintype F] [Coded F] [Fintype P] [Coded P] [DecidableEq P]

/-- The products in a merge. Two at each hole make its simple pole. The others go into the errors: the double pole at each
hole, and each old error times its partner in each moment. -/
abbrev Product (P : Type) (i j : ℕ) : Type := (P ⊕ P) ⊕ P ⊕ (Fin i ⊕ Fin j) × Fin (i + j)

/-- The first factor of each product. -/
@[efficient] def firstFactor {P : Type} [Coded P] {i j : ℕ} (t : Product P i j) : (P ⊕ Fin i) ⊕ P ⊕ Fin j × Fin (i + j) :=
  t.elim (Sum.elim (fun p => .inl (.inl p)) fun p => .inr (.inl p)) <| Sum.elim (fun p => .inl (.inl p)) fun x =>
    x.1.elim (fun a => .inl (.inr a)) fun b => .inr (.inr (b, x.2))

/-- The second factor of each product. -/
@[efficient] def secondFactor {P : Type} [Coded P] {i j : ℕ} (t : Product P i j) : (P ⊕ Fin j) ⊕ P ⊕ Fin i × Fin (i + j) :=
  t.elim (Sum.elim (fun p => .inr (.inl p)) fun p => .inl (.inl p)) <| Sum.elim (fun p => .inl (.inl p)) fun x =>
    x.1.elim (fun a => .inr (.inr (a, x.2))) fun b => .inl (.inr b)

/-- The shares that are added to a sharing `c` with the moments `M`: its regular part at each hole, and the partner of each
error of the other sharing in each moment. -/
@[efficient] def extraShares (H : Holes F P) {i j k : ℕ} (c : P ⊕ Fin i → H.E.K) (M : ℕ → H.E.K) (x : P ⊕ Fin j × Fin k) :
    H.E.K :=
  x.elim (fun p => regular H.label c p) fun x => partner M x.1.1 x.2.1

/-- The lines of a threshold formula, and true lines for the added shares. -/
abbrev factorLine {i : ℕ} {κ : Type} (Z : P → Line F) (Ψ : Line F) : (P ⊕ Fin i) ⊕ κ → Line F :=
  Sum.elim (Sum.elim Z fun _ => Ψ) fun _ => .blank F

/-- The lines on which the products are placed. -/
abbrev productLine {i j : ℕ} (Z : P → Line F) (Ψ : Line F) : Product P i j → Line F :=
  Sum.elim (fun t => Z (t.elim (fun p => p) fun p => p)) fun _ => Ψ

variable {Z Z' Z'' : P → Line F} {Ψ : Line F}

/-- The line of a product follows from those of its factors. Only a double pole needs both of them. -/
@[efficient] def placeProduct {i j : ℕ} (d : ∀ p, Z p ⊢ Z'' p) (d' : ∀ p, Z' p ⊢ Z'' p) (clash : ∀ p, Z p ⋏ Z' p ⊢ Ψ)
    (t : Product P i j) : factorLine Z Ψ (firstFactor t) ⋏ factorLine Z' Ψ (secondFactor t) ⊢ productLine Z'' Ψ t :=
  let factors (t : Product P i j) := factorLine Z Ψ (firstFactor t) ⋏ factorLine Z' Ψ (secondFactor t)
  let simplePole := Derivation.onSum (A := fun t => factors (.inl t)) (B := fun t => Z'' (t.elim (fun p => p) fun p => p))
    (fun p => left (B := .blank F) ≫ d p) fun p => right (A := .blank F) ≫ d' p
  let oldError (m : Fin (i + j)) := Derivation.onSum (A := fun a => factors (.inr (.inr (a, m)))) (B := fun _ => Ψ)
    (fun _ => left (A := Ψ) (B := .blank F)) fun _ => right (A := .blank F) (B := Ψ)
  let error := Derivation.onSum (A := fun t => factors (.inr t)) (B := fun _ => Ψ) clash fun x => oldError x.2 x.1
  Derivation.onSum (A := factors) (B := productLine Z'' Ψ) simplePole error t

/-- **Adding two thresholds.** If no hole can be counted twice, the counts add. -/
@[efficient] def merge (H : Holes F P) (i j : ℕ) (pos : 0 < i ∧ 0 < j) (d : ∀ p, Z p ⊢ Z'' p) (d' : ∀ p, Z' p ⊢ Z'' p)
    (clash : ∀ p, Z p ⋏ Z' p ⊢ Ψ) : H.atLeast i Z Ψ ⋏ H.atLeast j Z' Ψ ⊢ H.atLeast (i + j) Z'' Ψ :=
  inAnd
    (H.E.annotate (κ := P ⊕ Fin j × Fin (i + j)) (H.threshold i) (Sum.elim Z fun _ => Ψ)
      (fun c => H.extraShares c (moment H.label c)) (by
        rintro a _ c _ c' (p | x) <;> simp only [extraShares, Sum.elim_inl, Sum.elim_inr, regular_linear, moment_linear, partner]
        split_ifs <;> ring))
    (H.E.annotate (κ := P ⊕ Fin i × Fin (i + j)) (H.threshold j) (Sum.elim Z' fun _ => Ψ)
      (fun c => H.extraShares c (corrected H.label c)) (by
        rintro a _ c _ c' (p | x) <;>
          simp only [extraShares, Sum.elim_inl, Sum.elim_inr, regular_linear, corrected_linear, partner]
        split_ifs <;> ring)) ≫
  H.E.quadratic (σ := (P ⊕ P) ⊕ (P ⊕ Fin i ⊕ Fin j) × Fin (i + j)) _ _ (H.threshold (i + j))
    (factorLine Z Ψ) (factorLine Z' Ψ) (productLine Z'' Ψ) (Sum.elim Z'' fun _ => Ψ) firstFactor secondFactor
    (source := fun u => u.elim (fun t => .inl t) fun x => .inr (x.1.elim (fun p => .inl p) fun a => .inr (a, x.2)))
    (target := fun u => u.elim (fun t => .inl (t.elim (fun p => p) fun p => p)) fun x => .inr x.2)
    (coef := fun u => u.elim (fun _ => 1) fun x => x.1.elim (fun p => x.2.1 * H.label p ^ (x.2.1 - 1)) fun _ => 1)
    (placeProduct d d' clash) (fun u => .ofEq (by cases u <;> rfl))
    fun s c s' c' c'' h h' sums => by
      obtain ⟨h, extra⟩ := Extension.shares_extend.1 h
      obtain ⟨h', extra'⟩ := Extension.shares_extend.1 h'
      rw [shares_threshold, map_mul]
      refine Counts.mul (c := fun k => H.E.shares c (.inl k)) (c' := fun k => H.E.shares c' (.inl k)) H.injective
        (shares_threshold.1 h) (shares_threshold.1 h') pos.1 pos.2 (fun p => ?_) fun m => ?_ <;>
      simp [sums, Fintype.sum_sum_type, Fintype.sum_prod_type, firstFactor, secondFactor, extra, extra', extraShares]

variable {ι : Type} [Fintype ι] [Coded ι] [DecidableEq ι]

/-- **Adding many thresholds**, along a tree. To keep the size linear in their number, each member of a set `J` must imply one
line `summary J p`, which in turn clashes with every family outside `J`. -/
@[efficient] def mergeAll (H : Holes F P) (j depth : ℕ) (Z : ι → P → Line F) (Ψ : Line F) (summary : Finset ι → P → Line F)
    (pos : 0 < j) (nonempty : 0 < Fintype.card ι) (fits : Fintype.card ι ≤ 2 ^ depth)
    (summarize : ∀ (J : Finset ι) m, m ∈ J → ∀ p, Z m p ⊢ summary J p)
    (clash : ∀ (J : Finset ι) m, m ∉ J → ∀ p, summary J p ⋏ Z m p ⊢ Ψ) :
    (⋀ m, H.atLeast j (fun p => Z m p) Ψ) ⊢ H.atLeast (j * Fintype.card ι) (fun p => ⋁ m, Z m p) Ψ :=
  let T (J : Finset ι) := H.atLeast (j * J.card) (fun p => ⋁ m : J, Z m.1 p) Ψ
  let leaf (m : ι) : H.atLeast j (fun p => Z m p) Ψ ⊢ T {m} :=
    (H.inside j (fun p => disjunct (fun m' : ({m} : Finset ι) => Z m'.1 p) ⟨m, by simp⟩) (.refl Ψ)).cast rfl
      (congrArg (H.atLeast · _ Ψ) (mul_one j).symm)
  let enlarge (J J' : Finset ι) (subset : J ⊆ J') (p : P) : (⋁ m : J, Z m.1 p) ⊢ ⋁ m : J', Z m.1 p :=
    scatter (B := fun m : J' => Z m.1 p) (fun m : J => ⟨m.1, subset m.2⟩) fun m => .refl (Z m.1 p)
  let clashes (J J' : Finset ι) (apart : Disjoint J J') (p : P) : (⋁ m : J, Z m.1 p) ⋏ (⋁ m : J', Z m.1 p) ⊢ Ψ :=
    derive first & second =>
      have second : summary J' p := second.cases fun m line => summarize J' m.1 m.2 p ⟮line⟯
      first.cases fun m line => clash J' m.1 (Finset.disjoint_left.1 apart m.2) p ⟮second, line⟯
  let node (J J' : Finset ι) (apart : Apart J J') : T J ⋏ T J' ⊢ T (J ∪ J') :=
    (H.merge (j * J.card) (j * J'.card) ⟨Nat.mul_pos pos apart.2.1.card_pos, Nat.mul_pos pos apart.2.2.card_pos⟩
      (enlarge J (J ∪ J') Finset.subset_union_left) (enlarge J' (J ∪ J') Finset.subset_union_right)
      (clashes J J' apart.1)).cast rfl (by simp only [T, Finset.card_union_of_disjoint apart.1, mul_add])
  inGate _ leaf ≫ treeFold T depth nonempty fits (fun _ J J' => node J.1 J'.1) ≫
    H.inside (j * Fintype.card ι) (d' := .refl Ψ) fun p =>
      scatter (B := fun m => Z m p) (fun m : (Finset.univ : Finset ι) => m.1) fun m => .refl (Z m.1 p)

end Holes

end AnyHardCode
