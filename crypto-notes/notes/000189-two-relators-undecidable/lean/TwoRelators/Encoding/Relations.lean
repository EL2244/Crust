import TwoRelators.Encoding.Product

/-!
# Commutation relations that carry a word problem (Section 4.1)

A layer can only make a conjugate of some `Aᵢ` commute with a conjugate of some `Bⱼ`. Relations of this kind are enough to
make the relators of `Q'` central among the commutators `fᵢ = [Aᵢ, Bᵢ]`. A word that is trivial in `Q` is then central too,
which the test word `V_w` detects.

`Q` has `k` generators, so the paper's `d` is `k + 3`. The paper's `fᵢ` is `f (i - 1)` here.
-/

namespace TwoRelators

open Function Subgroup
open FreeGroup hiding map_mul map_inv map_one

variable {G H : Type} [Group G] [Group H] {k : ℕ} {R : List (Word k)} {w : Word k}

/-- Of `f₁, …, f_d`, all but the last two stand for the generators of `Q'`. -/
def generators (f : Fin (k + 3) → G) (i : Fin (k + 1)) : G := f i.castSucc.castSucc

/-- The test word `V_w = [[w, f_{d-1}], f_d]`. -/
def testWord (w : Word k) (f : Fin (k + 3) → G) : G :=
  comm (comm (evalWord (original (generators f)) w) (f (Fin.last (k + 1)).castSucc)) (f (Fin.last (k + 2)))

theorem generators_comp (φ : G →* H) (f : Fin (k + 3) → G) : generators (φ ∘ f) = φ ∘ generators f := rfl

theorem testWord_comp (φ : G →* H) (f : Fin (k + 3) → G) : testWord w (φ ∘ f) = φ (testWord w f) := by
  simp [testWord, generators_comp, map_evalWord, map_original]

/-- Values in `G` for the letters `A₀, …, A_d` and `B₀, …, B_d`. -/
@[ext] structure Letters (k : ℕ) (G : Type) where
  A : Fin (k + 4) → G
  B : Fin (k + 4) → G

namespace Letters

variable (x : Letters k G)

/-- The commutators `[A₁, B₁], …, [A_d, B_d]`. -/
def f (i : Fin (k + 3)) : G := comm (x.A i.succ) (x.B i.succ)

/-- The relations (4.1), followed by the relations (4.2). The entry `((i, g), (j, h))` stands for `[Aᵢ^g, Bⱼ^h] = 1`. -/
def relations (R : List (Word k)) : List ((Fin (k + 4) × G) × Fin (k + 4) × G) :=
  ((List.finRange (k + 3)).flatMap fun i => (List.finRange (k + 3)).flatMap fun j =>
    [1, x.B i.succ].flatMap fun y => [1, x.A j.succ].flatMap fun z => [x.A 0, x.B 0, x.B 0 * x.A 0].map fun g =>
      ((i.succ, y), (j.succ, z * g))) ++
  (1 :: productRelators R (generators x.f)).map fun r => ((0, 1), (0, r))

/-- The letters satisfy the relations (4.1) and (4.2). -/
def Satisfy (R : List (Word k)) : Prop := ∀ r ∈ x.relations R, Commute (x.A r.1.1 ^ᶜ r.1.2) (x.B r.2.1 ^ᶜ r.2.2)

theorem satisfy_iff : x.Satisfy R ↔
    (∀ i j : Fin (k + 3), ∀ y ∈ [1, x.B i.succ], ∀ z ∈ [1, x.A j.succ], ∀ g ∈ [x.A 0, x.B 0, x.B 0 * x.A 0],
      Commute (x.A i.succ ^ᶜ y) (x.B j.succ ^ᶜ z ^ᶜ g)) ∧
    ∀ r ∈ 1 :: productRelators R (generators x.f), Commute (x.A 0) (x.B 0 ^ᶜ r) := by
  simp only [Satisfy, relations, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map, conj_one,
    conj_conj, List.mem_finRange, forall_const]

/-! ## Homomorphisms -/

/-- The images of the letters. -/
@[simps] def map (φ : G →* H) : Letters k H := ⟨fun i => φ (x.A i), fun i => φ (x.B i)⟩

theorem map_f (φ : G →* H) : (x.map φ).f = φ ∘ x.f := funext fun i => by simp [f]

theorem map_relations (φ : G →* H) :
    (x.map φ).relations R = (x.relations R).map (Prod.map (Prod.map id φ) (Prod.map id φ)) := by
  rw [relations, map_f, generators_comp, productRelators_comp]
  simp [relations, List.map_flatMap]

theorem satisfy_map_iff (φ : G →* H) :
    (x.map φ).Satisfy R ↔ ∀ r ∈ x.relations R, φ (comm (x.A r.1.1 ^ᶜ r.1.2) (x.B r.2.1 ^ᶜ r.2.2)) = 1 := by
  simp only [Satisfy, map_relations, List.forall_mem_map, map_comm, comm_eq_one, map_conj]
  rfl

variable {x}

theorem Satisfy.map (h : x.Satisfy R) (φ : G →* H) : (x.map φ).Satisfy R :=
  (x.satisfy_map_iff φ).2 fun r hr => by rw [comm_eq_one.2 (h r hr), map_one]

/-! ## What the relations imply -/

/-- Each `fᵢ` is a quotient of two conjugates of `Aᵢ`, and also of two conjugates of `Bᵢ`. So by (4.1), the elements `A₀`,
`B₀` and `B₀ A₀` move `⟨f₁, …, f_d⟩` to copies that commute with it. -/
theorem Satisfy.commute_copy (h : x.Satisfy R) {g y : G} (hg : g ∈ [x.A 0, x.B 0, x.B 0 * x.A 0])
    (hy : y ∈ closure (.range x.f)) (i : Fin (k + 3)) : Commute (y ^ᶜ g) (x.f i) := by
  rw [← commute_conj g⁻¹, conj_conj_inv]
  refine commute_of_mem_closure ?_ hy
  rintro _ ⟨j, rfl⟩
  have half (z) (hz : z ∈ [1, x.A j.succ]) : Commute (x.f i) (x.B j.succ ^ᶜ z ^ᶜ g) :=
    have copies := (x.satisfy_iff.1 h).1 i j
    (conj_one (x.A i.succ) ▸ copies 1 (by simp) z hz g hg).inv_left.mul_left (copies _ (by simp) z hz g hg)
  rw [← commute_conj g, conj_inv_conj, f.eq_1 x j, comm_eq_conj_inv_mul, mul_conj, inv_conj]
  exact ((half _ (by simp)).inv_right.mul_right (by simpa using half 1 (by simp))).symm

/-- The `fᵢ`, as elements of the subgroup that they generate. -/
private def inside (x : Letters k G) (i : Fin (k + 3)) : closure (.range x.f) := ⟨x.f i, subset_closure ⟨i, rfl⟩⟩

/-- **Lemma 4.1.** The relators of `Q'` are central in `⟨f₁, …, f_d⟩`, since (4.2) writes each as a product of elements
of the three copies. -/
theorem Satisfy.relator_central (h : x.Satisfy R) {r : G} (hr : r ∈ productRelators R (generators x.f))
    (i : Fin (k + 3)) : Commute r (x.f i) := by
  have mem : r ∈ closure (.range x.f) := by
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 (productRelators_comp (Subgroup.subtype _) (generators x.inside) ▸ hr)
    exact r.2
  have relation := (x.satisfy_iff.1 h).2
  have fixed : ((r ^ᶜ x.B 0)⁻¹ * r) ^ᶜ x.A 0 = (r ^ᶜ x.B 0)⁻¹ * r := by
    rw [← comm_eq_conj_inv_mul, conj_eq_self]
    exact ((conj_one (x.B 0) ▸ relation 1 (by simp)).inv_right.mul_right (relation r (by simp [hr]))).symm
  have product : r = r ^ᶜ x.B 0 * ((r ^ᶜ (x.B 0 * x.A 0))⁻¹ * r ^ᶜ x.A 0) := by
    rw [← conj_conj, ← inv_conj, ← mul_conj, fixed, mul_inv_cancel_left]
  rw [product]
  exact (h.commute_copy (by simp) mem i).mul_left
    ((h.commute_copy (by simp) mem i).inv_left.mul_left (h.commute_copy (by simp) mem i))

/-- Every word that is trivial in `Q'` is central in `⟨f₁, …, f_d⟩`, because `Q'` maps to the quotient by the centre. -/
theorem Satisfy.central_of_trivial (h : x.Satisfy R) {y : FreeGroup (Fin (k + 1))}
    (hy : lift (productGenerators R) y = 1) (i : Fin (k + 3)) : Commute (lift (generators x.f) y) (x.f i) := by
  let π := QuotientGroup.mk' (center (closure (.range x.f)))
  obtain ⟨φ, hφ⟩ := exists_hom_of_productRelators (R := R) (f := π ∘ generators x.inside) <| by
    rw [productRelators_comp, List.forall_mem_map]
    refine fun r hr => (QuotientGroup.eq_one_iff r).2 (mem_center_iff.2 fun g => Subtype.ext ?_)
    have : r.val ∈ productRelators R (Subgroup.subtype _ ∘ generators x.inside) :=
      productRelators_comp (R := R) (Subgroup.subtype _) (generators x.inside) ▸ List.mem_map_of_mem hr
    exact commute_of_mem_closure (Set.forall_mem_range.2 fun j => (h.relator_central this j).symm) g.2
  have central : π (lift (generators x.inside) y) = 1 := by
    rw [← map_one φ, ← hy, map_lift, map_lift]
    exact congrArg (lift · y) hφ.symm
  have := (mem_center_iff_commute.1 ((QuotientGroup.eq_one_iff _).1 central) (x.inside i)).symm.map (Subgroup.subtype _)
  rwa [map_lift] at this

/-- **Lemma 4.1, second sentence.** If `w = 1` in `Q`, then `V_w = 1` wherever the relations hold. -/
theorem Satisfy.testWord_eq_one (h : x.Satisfy R) (hw : w ∈ Complexity.wordProblem R) : testWord w x.f = 1 := by
  have value {G : Type} [Group G] (f : Fin (k + 1) → G) : lift f (evalWord (original of) w) = evalWord (original f) w := by
    simp [map_evalWord, map_original, comp_def]
  have := h.central_of_trivial ((value _).trans (evalWord_original_eq_one.2 hw))
  rw [testWord, ← value, comm_eq_one.2 (this _), one_comm]

end Letters

end TwoRelators
