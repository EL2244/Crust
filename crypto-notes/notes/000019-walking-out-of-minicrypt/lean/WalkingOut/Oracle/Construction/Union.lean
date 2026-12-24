import WalkingOut.Oracle.Forest.Heights

/-!
# The union of several forests

A protocol can ask about the forests of many lengths. We treat these as one forest. Paths never leave a member of the
union, so heights are as before, and the union is sparse if the members that are still random are.
-/

noncomputable section
namespace WalkingOut.Oracle.Forest
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The disjoint union of finitely many forests with clocks up to `T`. Only those with the property `random` remain
unfixed. -/
@[reducible] def sigma (W : I → Forest) (random : I → Prop) (T : ℕ) (clocks : ∀ i, (W i).T ≤ T) : Forest where
  Cell := Σ i, (W i).Cell
  Label := Σ i, (W i).Label
  Value c := (W c.1).Value c.2
  parent c := ⟨c.1, (W c.1).parent c.2⟩
  childOf c v := ⟨c.1, (W c.1).childOf c.2 v⟩
  Correct c := (W c.1).Correct c.2
  drop c := (W c.1).drop c.2
  root h := (W h.1).root h.2
  clock h := (W h.1).clock h.2
  Unfixed h := random h.1 ∧ (W h.1).Unfixed h.2
  T := T
  clock_le h := ((W h.1).clock_le h.2).trans (clocks _)
  clock_childOf c := (W c.1).clock_childOf c.2
  not_root_childOf c := (W c.1).not_root_childOf c.2
  unfixed_childOf c v := and_congr_right' ((W c.1).unfixed_childOf c.2 v)
  pr_correct_le c := (W c.1).pr_correct_le c.2

variable {W : I → Forest} {random : I → Prop} {T : ℕ} {clocks : ∀ i, (W i).T ≤ T} {x : (sigma W random T clocks).Config}

/-- The configuration of one member. -/
def component (x : (sigma W random T clocks).Config) (i : I) : (W i).Config := fun j => x (⟨i, j.1⟩, j.2)

/-- The labels of `S` that lie in one member. -/
def labelsIn (S : Finset (Σ i, (W i).Label)) (i : I) : Finset (W i).Label := {h | ⟨i, h⟩ ∈ S}

theorem card_labelsIn_le (S : Finset (Σ i, (W i).Label)) (i : I) : #(labelsIn S i) ≤ #S :=
  card_le_card_of_injOn (⟨i, ·⟩) (fun _ => by simp [labelsIn]) fun _ _ _ _ => by simp

theorem Reach.component {S : Finset (Σ i, (W i).Label)} {h : (sigma W random T clocks).Label}
    (path : Reach (W := sigma W random T clocks) S x h) : Reach (labelsIn S h.1) (component x h.1) h.2 := by
  induction path with
  | root root => exact .root root
  | base mem => exact .base ((mem_filter_univ _).2 mem)
  | @step c _ ih => exact Reach.step (c := c.2) ih

theorem heightLe_component {h : (sigma W random T clocks).Label} {t : ℕ} :
    HeightLe x h t ↔ HeightLe (component x h.1) h.2 t := by
  constructor <;> intro path
  · induction path with
    | base root low => exact .base root low
    | @step c _ _ _ correct ih => exact HeightVia.step (c := c.2) trivial ih correct
  · obtain ⟨i, h⟩ := h
    dsimp only at path
    induction path with
    | base root low => exact HeightVia.base (W := sigma W random T clocks) root low
    | @step c _ _ _ correct ih => exact HeightVia.step (W := sigma W random T clocks) (c := ⟨i, c⟩) trivial ih correct

/-- A query to one member is a query to the union. -/
theorem byQueries_component {i : I} {θ : ℕ} {q : (W i).Query} (low : CutOff θ q) :
    ByQueries answer (CutOff θ) 1 fun x : (sigma W random T clocks).Config => answer (component x i) q := by
  have ask {q : (sigma W random T clocks).Query} (low : CutOff θ q) := ByQueries.query (O := answer) low
  obtain c | ⟨h, t⟩ := q
  · have : Nonempty (W i).Label := ⟨(W i).parent c⟩
    obtain ⟨inside, inverse⟩ := (sigma_mk_injective (β := fun i => (W i).Label) (i := i)).hasLeftInverse
    exact ((ask (q := .inl ⟨i, c⟩) low).map (Prod.map inside id)).congr fun x => Prod.ext (inverse _).symm rfl
  · refine ((ask (q := .inr (⟨i, h⟩, t)) low).map fun a => (h, a.2)).congr fun x => ?_
    simp only [answer, answerWith, heightLe_component]

open scoped Classical in
/-- The total weights of the random members add up. -/
protected def Sparse.sigma {B : ℕ} {δ : I → ℝ} {σ σ' : ℝ} (sparse : ∀ i, (W i).Sparse B (δ i))
    (small : ∀ i, random i → δ i ≤ σ) (nonneg : 0 ≤ σ) (together : Fintype.card I * σ ≤ σ') :
    (sigma W random T clocks).Sparse B σ' where
  weight c := (sparse c.1).weight c.2
  weight_nonneg c := (sparse c.1).weight_nonneg c.2
  pr_hit := by
    rintro ⟨i, c⟩ ⟨j, h⟩
    obtain rfl | ne := eq_or_ne i j
    · simpa using (sparse i).pr_hit c h
    · simpa [ne] using (sparse i).weight_nonneg c
  pr_collide := by
    rintro ⟨i, c⟩ ⟨j, c'⟩ v
    obtain rfl | ne := eq_or_ne i j
    · simpa using (sparse i).pr_collide c c' v
    · simpa [ne] using mul_nonneg ((sparse i).weight_nonneg c) ((sparse j).weight_nonneg c')
  total x S short :=
    let nodes (i : I) : Finset (W i).Cell :=
      {c | (W i).Unfixed ((W i).parent c) ∧ Reach (labelsIn S i) (component x i) ((W i).parent c)}
    calc _ ≤ ∑ c ∈ (univ.filter random).sigma nodes, (sparse c.1).weight c.2 := by
          refine sum_le_sum_of_subset_of_nonneg (fun c => ?_) fun c _ _ => (sparse c.1).weight_nonneg c.2
          simp only [nodes, mem_filter_univ, mem_sigma]
          exact fun ⟨⟨isRandom, unfixed⟩, path⟩ => ⟨isRandom, unfixed, path.component⟩
      _ ≤ #(univ.filter random) • σ := (sum_sigma ..).trans_le <| sum_le_card_nsmul _ _ _ fun i mem =>
          ((sparse i).total _ _ ((card_labelsIn_le S i).trans short)).trans (small i ((mem_filter_univ i).1 mem))
      _ ≤ σ' := by grw [nsmul_eq_mul, card_le_univ, together]

end WalkingOut.Oracle.Forest
