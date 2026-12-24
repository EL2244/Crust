import AnyHardCode.Exponential.Layouts.Good
import AnyHardCode.Exponential.Layouts.Independence
import AnyHardCode.Exponential.Layouts.Random

/-! # Labels that make a layout good

A domain is caught if the labels pick its chosen point, give that column a wanted tag, and make its other columns free.
Different domains are caught independently. -/

noncomputable section
namespace AnyHardCode.Layout
open Complexity Finset Real Labels Tag

variable {F : Type} [Field F] [Fintype F] {n y ℓ d S A B cap : ℕ} [Coded F] {x : Code F n} {γ : ℝ}
  (𝒟 : FalseSymmetry x ℓ d S γ)

/-- The labels `ω` catch the domain of `u`. -/
def Caught (wanted : Tag A B → Prop) (u : Point F n) : (Fin n → Label F A B) → Prop :=
  Pattern (·.2.HasKind 0) (fun l => l.1 = u.2 ∧ wanted l.2) u.1 (𝒟.domain u)

variable {𝒟} {wanted : Tag A B → Prop} {u : Point F n} {anchor : Fin 13 → Fin n} {ω : Fin n → Label F A B}

theorem Caught.suitable (h : Caught 𝒟 wanted u ω) (hu : u ∈ 𝒟.points) : (ofLabels y anchor ω).Suitable 𝒟 u.1 := by
  rw [Suitable, show (ofLabels y anchor ω).point u.1 = u from Prod.ext rfl h.1.1]
  exact ⟨hu, fun j hj ne => (mem_filter_univ _).2 (h.2 j hj ne)⟩

/-- A layout is good if each anchor and each cell has caught a domain, and its parts are small. The anchors get the kind 2,
which keeps them apart from the free columns and the cells. -/
theorem good_ofLabels (injective : Function.Injective anchor)
    (anchors : ∀ k, ∃ u ∈ 𝒟.points, u.1 = anchor k ∧ Caught 𝒟 (HasKind 2) u ω)
    (cells : ∀ j : Fin y, ∃ u ∈ 𝒟.points, Caught 𝒟 (InCell j) u ω) (card : ∀ j, #((ofLabels y anchor ω).cell j) ≤ cap)
    (room : 13 + y * cap + #(ofLabels y anchor ω).free + 3 * ℓ < d) (le : d ≤ n) :
    (ofLabels y anchor ω).Valid cap ∧ (ofLabels y anchor ω).Good 𝒟 := by
  have kind (k) : (ω (anchor k)).2.HasKind 2 := let ⟨_, _, eq, caught⟩ := anchors k; eq ▸ caught.1.2
  have small : #((ofLabels y anchor ω).named ∪ (ofLabels y anchor ω).free) + 3 * ℓ < d := by
    grw [card_union_le, named, card_union_le, card_image_le, card_biUnion_le_card_mul _ _ cap fun j _ => card j]
    simpa using room
  have rest : (ofLabels y anchor ω).rest.Nonempty := card_pos.1 (by rw [rest, card_compl, Fintype.card_fin]; omega)
  refine ⟨?_, fun k => ?_, fun j => ?_, small⟩
  · refine ⟨injective, ?_, ?_, ?_, ?_, card, rest⟩ <;> simp only [ofLabels, disjoint_left, mem_filter_univ] <;> grind
  · obtain ⟨u, hu, eq, caught⟩ := anchors k
    exact (congrArg (Suitable _ 𝒟) eq).mp (caught.suitable hu)
  · obtain ⟨u, hu, caught⟩ := cells j
    exact ⟨u.1, (mem_filter_univ _).2 caught.1.2, caught.suitable hu⟩

/-! ## Probabilities -/

variable [NeZero A] [NeZero B] (𝒟)

/-- A lower bound on the probability that one domain is caught. -/
def catchRate (F : Type) [Field F] (ℓ : ℕ) (wanted : Tag A B → Prop) : ℝ :=
  1 / Nat.card Fˣ * (unif (Tag A B)).pr wanted * (1 / A) ^ ℓ

theorem le_pr_caught (hu : u ∈ 𝒟.points) : catchRate F ℓ wanted ≤ (labels F n A B).pr (Caught 𝒟 wanted u) := by
  refine le_trans (le_of_eq ?_) (le_pr_pattern _ (𝒟.mem_domain u hu) (𝒟.small u hu).le)
  rw [pr_unif_and (· = u.2), ← Law.mass, mass_unif', pr_unif_snd (HasKind 0), pr_hasKind (NeZero.pos A), catchRate]

/-- It is very unlikely that no domain is caught. -/
theorem pr_none_caught : ((labels F n A B).pr fun ω => ∀ u ∈ 𝒟.points, ¬Caught 𝒟 wanted u ω) ≤
    exp (-(#𝒟.points * catchRate F ℓ wanted)) := by
  rw [pr_forall_of_disjoint _ (R := fun u ω => ¬Caught 𝒟 wanted u ω) (D := 𝒟.domain) 𝒟.disjoint
    fun u hu _ _ same => congrArg Not (dependsOn_pattern (𝒟.mem_domain u hu) same), ← mul_neg, exp_nat_mul, ← prod_const]
  gcongr with u hu
  grw [Law.pr_not, ← le_pr_caught 𝒟 hu, one_sub_le_exp_neg]

/-- With a noticeable probability, each anchor is the column of a domain that is caught. -/
theorem le_pr_anchors [NeZero n] {β : ℝ} (nonneg : 0 ≤ β) (le_one : β ≤ 1) (rate : β ≤ catchRate F ℓ wanted) :
    (#𝒟.points / n * β) ^ 13 ≤ ((unif (Fin 13 → Fin n)).prod (labels F n A B)).pr fun r =>
      ∀ k, ∃ u ∈ 𝒟.points, u.1 = r.1 k ∧ Caught 𝒟 wanted u r.2 := by
  classical
  have card : #(𝒟.points.image Prod.fst) = #𝒟.points := card_image_of_injOn fun u hu v hv eq => by_contra fun ne =>
    disjoint_left.1 (𝒟.disjoint u hu v hv ne) (𝒟.mem_domain u hu) (by rw [eq]; exact 𝒟.mem_domain v hv)
  have mean := (unif (Fin 13 → Fin n)).ex_ite (fun anchor => ∀ k, anchor k ∈ 𝒟.points.image Prod.fst) (β ^ 13) 0
  rw [pr_unif_forall (· ∈ 𝒟.points.image Prod.fst), pr_unif_mem, card, Fintype.card_fin, Fintype.card_fin, mul_zero, add_zero,
    ← mul_pow] at mean
  rw [← mean, Law.pr_prod]
  refine Law.ex_mono _ fun anchor => ?_
  split_ifs with h
  · choose u hu using fun k => mem_image.1 (h k)
    have sub : univ.image u ⊆ 𝒟.points := image_subset_iff.2 fun k _ => (hu k).1
    calc β ^ 13 ≤ ∏ _v ∈ univ.image u, β := by
          rw [prod_const]
          exact pow_le_pow_of_le_one nonneg le_one (card_image_le.trans (by simp))
      _ ≤ _ := prod_le_prod₀ (fun _ _ => nonneg) fun v hv => rate.trans (le_pr_caught 𝒟 (sub hv))
      _ = _ := (pr_forall_of_disjoint _ (R := Caught 𝒟 wanted) (D := 𝒟.domain) (.subset 𝒟.disjoint sub)
          fun v hv => dependsOn_pattern (𝒟.mem_domain v (sub hv))).symm
      _ ≤ _ := Law.pr_mono _ fun ω all k => ⟨u k, (hu k).1, (hu k).2, all _ (mem_image_of_mem u (mem_univ k))⟩
  · positivity

end AnyHardCode.Layout
