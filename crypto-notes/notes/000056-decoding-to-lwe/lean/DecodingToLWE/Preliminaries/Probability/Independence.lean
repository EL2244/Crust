import DecodingToLWE.Preliminaries.Probability.Experiments

/-! # Independent samples

`pi μ` draws one sample from each `μ i`, and `iid μ ι` is the case of equal laws. The samples may be drawn in any order,
regrouped, or added up. -/

noncomputable section
namespace DecodingToLWE
open Classical
open Fintype (card)
variable {α β ι κ : Type} [Fintype ι] [Fintype κ]

/-! ## Families of samples -/

@[simp] theorem pi_mass (μ : ι → Law α) (v : ι → α) : (pi μ).mass v = ∏ i, (μ i).mass (v i) := Law.mass_pi μ v

theorem ex_pi_eval (μ : ι → Law α) (j : ι) (f : α → ℝ) : ((pi μ).ex fun v => f (v j)) = (μ j).ex f :=
  Law.ex_pi_apply μ j f

theorem pi_pure (v : ι → α) : pi (fun i => (pure (v i) : Law α)) = pure v := Law.pi_pure v

theorem pi_bind (μ : ι → Law α) (g : ι → α → Law β) : pi (fun i => μ i >>= g i) = pi μ >>= fun v => pi fun i => g i (v i) :=
  Law.pi_bind μ g

theorem pi_map (μ : ι → Law α) (g : ι → α → β) : pi (fun i => g i <$> μ i) = (fun v i => g i (v i)) <$> pi μ :=
  Law.pi_map μ g

@[simp] theorem pi_unif [Finite α] [Nonempty α] : pi (fun _ : ι => unif α) = unif (ι → α) := (unif_fun ι α).symm

/-! ## Drawing one sample first -/

theorem pi_update (μ : ι → Law α) (j : ι) (ν : Law α) :
    pi (Function.update μ j ν) = ν >>= fun x => pi (Function.update μ j (pure x)) := by
  simp only [Law.pi_update]
  exact Law.bind_comm (pi μ) ν fun v x => .pure (Function.update v j x)

/-- The same, written with `if`. A hybrid argument plants its challenge at the position `j`. -/
theorem pi_plant [DecidableEq ι] (μ : ι → Law α) (j : ι) (ν : Law α) :
    pi (fun i => if i = j then ν else μ i) = ν >>= fun x => pi fun i => if i = j then pure x else μ i := by
  have update (ρ) : (fun i => if i = j then ρ else μ i) = @Function.update _ _ (fun _ _ => propDecidable _) μ j ρ :=
    funext fun i => by by_cases h : i = j <;> simp [h]
  simp only [update]
  exact pi_update μ j ν

/-- One of the samples may be drawn again. -/
theorem ex_pi_again (μ : ι → Law α) (j : ι) (F : (ι → α) → ℝ) :
    (pi μ).ex F = (μ j).ex fun x => (pi μ).ex fun v => F fun i => if i = j then x else v i := by
  rw [Law.ex_pi_update μ j F, ex_comm]
  exact ex_congr fun x => ex_congr fun v => congrArg F (funext fun i => Function.update_apply v j x i)

/-! ## Selecting and regrouping -/

/-- A subfamily of independent samples is independent. -/
theorem ex_pi_comp {f : κ → ι} (hf : Function.Injective f) (μ : ι → Law α) (F : (κ → α) → ℝ) :
    ((pi μ).ex fun v => F fun k => v (f k)) = (pi fun k => μ (f k)).ex F :=
  congrArg (Law.ex · F) (Law.pi_map_comp μ hf)

theorem pi_sum (μ : ι ⊕ κ → Law α) :
    pi μ = pi (fun i => μ (.inl i)) >>= fun u => pi (fun k => μ (.inr k)) >>= fun v => pure (Sum.elim u v) :=
  Law.pi_sumElim μ

/-- A uniform vector may be drawn in two parts. -/
theorem ex_unif_elim [Finite α] [Nonempty α] (F : (ι ⊕ κ → α) → ℝ) :
    (unif (ι ⊕ κ → α)).ex F = (unif (ι → α)).ex fun x => (unif (κ → α)).ex fun y => F (Sum.elim x y) := by
  rw [← pi_unif, pi_sum]; simp only [ex_bind, ex_pure, pi_unif]

/-- A family is independent if its members come from distinct places in two independent families. -/
theorem ex_merge {P : κ → Prop} {r : κ → ι} (hr : ∀ a b, P a → P b → r a = r b → a = b) (μ : ι → Law α) (ν : κ → Law α)
    (F : (κ → α) → ℝ) :
    ((pi μ).ex fun x => (pi ν).ex fun y => F fun k => if P k then x (r k) else y k)
      = (pi fun k => if P k then μ (r k) else ν k).ex F := by
  have distinct : Function.Injective fun k => if P k then (Sum.inl (r k) : ι ⊕ κ) else .inr k := fun a b h => by
    by_cases p : P a <;> by_cases q : P b <;> simp [p, q] at h
    exacts [hr a b p q h, h]
  have := ex_pi_comp distinct (Sum.elim μ ν) F
  rw [pi_sum] at this
  simp only [ex_bind, ex_pure, apply_ite (Sum.elim _ _), Sum.elim_inl, Sum.elim_inr] at this
  exact this

/-- So some members of a family may be replaced by distinct fresh samples of the same law. -/
theorem ex_merge_same {P : κ → Prop} {r : κ → ι} (hr : ∀ a b, P a → P b → r a = r b → a = b) {ψ : Law α} {ν : κ → Law α}
    (h : ∀ k, P k → ν k = ψ) (F : (κ → α) → ℝ) :
    ((iid ψ ι).ex fun x => (pi ν).ex fun y => F fun k => if P k then x (r k) else y k) = (pi ν).ex F := by
  rw [ex_merge hr]
  congr 2; funext k; split
  exacts [(h k ‹_›).symm, rfl]

/-- A table of samples may be drawn by rows or by columns. -/
theorem ex_pi_swap (μ : ι → κ → Law α) (F : (ι → κ → α) → ℝ) :
    (pi fun i => pi (μ i)).ex F = (pi fun k => pi (μ · k)).ex fun v => F fun i k => v k i := by
  let transpose : (κ → ι → α) ≃ (ι → κ → α) := Equiv.piComm _
  have same : (pi fun i => pi (μ i)) = (pi fun k => pi (μ · k)).map transpose :=
    Law.eq_map_of_mass_equiv transpose fun v => by simp only [pi_mass]; exact Finset.prod_comm
  rw [same]; rfl

/-- Or it may be drawn all at once. -/
theorem ex_pi_curry (μ : ι → κ → Law α) (F : (ι → κ → α) → ℝ) :
    (pi fun i => pi (μ i)).ex F = (pi fun p : ι × κ => μ p.1 p.2).ex fun v => F fun i k => v (i, k) := by
  rw [Law.pi_uncurry fun p : ι × κ => μ p.1 p.2, Law.ex_map]

/-! ## A sample that depends on another -/

/-- A sample `a` together with a sample of `κ a`. -/
def joint {A Y : Type} (𝒜 : Law A) (κ : A → Law Y) : Law (A × Y) := do
  let a ← 𝒜
  let y ← κ a
  pure (a, y)

theorem joint_unif {A Y : Type} [Finite A] [Nonempty A] [Finite Y] [Nonempty Y] :
    joint (unif A) (fun _ => unif Y) = unif (A × Y) :=
  ext_ex fun f => by simp only [joint, ex_bind, ex_pure, ex_unif_pair]

/-! ## Sums -/

/-- The sum of independent samples, one from each `D i`. -/
def total {I V : Type} [Fintype I] [AddCommMonoid V] (D : I → Law V) : Law V := (∑ i, · i) <$> pi D

/-- A sum of vectors with independent entries has independent entries. -/
theorem total_iid (I m : Type) [Fintype I] [Fintype m] [AddCommMonoid α] (χ : Law α) :
    (total fun _ : I => iid χ m) = iid (total fun _ : I => χ) m := ext_ex fun F => by
  unfold total
  rw [iid, iid, pi_map (fun _ : m => pi fun _ : I => χ) fun _ v => ∑ i, v i, ex_map, ex_map, ex_pi_swap]
  exact ex_congr fun v => congrArg F (funext fun k => Finset.sum_apply _ _ _)

/-- If each sample is rarely non-zero, then so is the family. -/
theorem pr_pi_ne [Zero α] {μ : ι → Law α} {δ : ℝ} (h : ∀ i, (μ i).pr (· ≠ 0) ≤ δ) : (pi μ).pr (· ≠ 0) ≤ card ι * δ :=
  (pr_mono fun _ ne => Function.ne_iff.1 ne).trans <|
    (pi μ).pr_exists_le_card_mul_const fun i => (Law.pr_pi_apply μ i (· ≠ 0)).trans_le (h i)

/-- And so is the sum. -/
theorem pr_total_ne [AddCommMonoid α] {μ : ι → Law α} {δ : ℝ} (h : ∀ i, (μ i).pr (· ≠ 0) ≤ δ) :
    (total μ).pr (· ≠ 0) ≤ card ι * δ := by
  rw [total, pr_map]
  exact (pr_mono fun v ne zero => ne (by simp [zero])).trans (pr_pi_ne h)

end DecodingToLWE
