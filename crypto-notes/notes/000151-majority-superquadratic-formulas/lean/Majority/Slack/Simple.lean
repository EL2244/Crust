import Majority.Slack.Forms

/-!
# The class 𝒦 of simple functions

Definition 10.7 and Lemma 10.8. We allow a block to be empty. That brings in the constants and nothing else, as
`Simple.exists_nonempty_blocks` shows.
-/

namespace Majority
open Complexity Finset Slack

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {f : BoolFn ι}

/-- **Definition 10.7.** The class 𝒦: one of the eight forms, applied to parities of disjoint blocks of variables. -/
def Simple (f : BoolFn ι) : Prop :=
  ∃ k, ∃ φ ∈ forms k, ∃ π : (ι → Bool) → Fin k → Bool, IsBlockMap π ∧ f = fun x => φ.eval (π x)

theorem Simple.const (b : Bool) : Simple (fun _ => b : BoolFn ι) :=
  ⟨1, _, List.mem_cons_self, fun _ _ => b, fun _ => .inl fun _ => rfl, by cases b <;> rfl⟩

theorem Simple.comp {φ : BoolFn κ} {π : (ι → Bool) → κ → Bool} (h : Simple φ) (hπ : IsBlockMap π) :
    Simple fun x => φ (π x) := by
  obtain ⟨k, φ, hφ, σ, hσ, rfl⟩ := h
  exact ⟨k, φ, hφ, _, hσ.comp hπ, rfl⟩

/-- **Lemma 10.8.** -/
theorem Simple.not (h : Simple f) : Simple fun x => !f x := by
  obtain ⟨k, φ, hφ, π, hπ, rfl⟩ := h
  obtain ⟨ψ, hψ, dual⟩ := form_dual hφ
  have negate : IsBlockMap fun (v : Fin k → Bool) j => !v j :=
    fun i => .inr ⟨i, fun v => funext fun j => by by_cases h : j = i <;> simp [h]⟩
  exact ⟨k, ψ, hψ, _, negate.comp hπ, funext fun x => dual _⟩

/-- A simple function is a constant or a parity, or it is a form of nonempty blocks. -/
theorem Simple.exists_nonempty_blocks [Fintype ι] (h : Simple f) : ∃ k, ∃ φ ∈ forms k, ∃ π : (ι → Bool) → Fin k → Bool,
    IsBlockMap π ∧ (k = 1 ∨ ∀ j, ∃ i, InBlock π i j) ∧ f = fun x => φ.eval (π x) := by
  obtain ⟨k, h⟩ := h
  induction k using Nat.strongRecOn with | _ k ih =>
  obtain ⟨φ, hφ, π, hπ, rfl⟩ := h
  by_cases full : k = 1 ∨ ∀ j, ∃ i, InBlock π i j
  · exact ⟨k, φ, hφ, π, hπ, full, rfl⟩
  obtain ⟨j, empty⟩ := not_forall.1 fun h => full (.inr h)
  have constant : IsConstant fun x => π x j := by_contra fun h => empty (hπ.exists_inBlock h)
  obtain ⟨m, smaller, ψ, hψ, e, agree, he⟩ := (form_fix hφ j (π (fun _ => false) j)).resolve_left fun h => full (.inl h)
  exact ih m smaller ⟨ψ, hψ, _, he.comp hπ, funext fun x => agree _ (constant _ _)⟩

/-! ## Functions of two variables -/

/-- A function of a few variables is simple because it is the form number `n` of the parities `π`. -/
theorem Slack.simple_by_form {k m : ℕ} {f : BoolFn (Fin k)} (n : ℕ) (π : (Fin k → Bool) → Fin m → Bool)
    (h : IsBlockMap π ∧ ∃ φ ∈ (forms m)[n]?, ∀ v, f v = φ.eval (π v) := by decide +kernel) : Simple f :=
  let ⟨φ, hφ, e⟩ := h.2
  ⟨m, φ, List.mem_of_getElem? hφ, π, h.1, funext e⟩

/-- A function of two bits is affine, or it is an AND or an OR of two literals. -/
theorem Slack.simple_two_bits (f : BoolFn (Fin 2)) : Simple f := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, f = fun v => bif v 0 then (bif v 1 then a else b) else bif v 1 then c else d := by
    refine ⟨f ![true, true], f ![true, false], f ![false, true], f ![false, false], funext fun v => ?_⟩
    conv_lhs => rw [(by decide +kernel : ∀ v : Fin 2 → Bool, v = ![v 0, v 1]) v]
    cases v 0 <;> cases v 1 <;> rfl
  by_cases one : [a, b, c, d].count true = 1
  · exact simple_by_form 1 (fun v => ![v 0 == (a || b), v 1 == (a || c)]) (by revert a b c d; decide +kernel)
  by_cases three : [a, b, c, d].count true = 3
  · exact simple_by_form 0 (fun v => ![v 0 == (a && b), v 1 == (a && c)]) (by revert a b c d; decide +kernel)
  · exact simple_by_form 0 (fun v => ![bif v 0 then (bif v 1 then a else b) else bif v 1 then c else d])
      (by revert a b c d; decide +kernel)

theorem Slack.simple_two_blocks {π : (ι → Bool) → Fin 2 → Bool} (hπ : IsBlockMap π) (h : Function.FactorsThrough f π) :
    Simple f := by
  obtain ⟨φ, rfl⟩ := (Function.factorsThrough_iff f).1 h
  exact (simple_two_bits φ).comp hπ

variable [Fintype ι]

/-- **Lemma 10.8.** -/
theorem simple_of_card_relevant_le (h : #(relevant f) ≤ 2) : Simple f := by
  by_cases constant : IsConstant f
  · obtain ⟨b, rfl⟩ := constant.exists_eq
    exact .const b
  obtain ⟨i, hi⟩ := relevant_nonempty constant
  obtain ⟨S, hS⟩ : ∃ S, S = (relevant f).erase i := ⟨_, rfl⟩
  refine simple_two_blocks (π := fun x => ![x i, parity S x]) (fun l => ?_) fun x y e => dependsOn_relevant f fun l hl => ?_
  · by_cases first : i = l
    · exact .inr ⟨0, fun x => funext fun j => by fin_cases j <;> simp [first, parity_flipAt, hS]⟩
    by_cases second : l ∈ S
    · exact .inr ⟨1, fun x => funext fun j => by fin_cases j <;> simp [first, parity_flipAt, second]⟩
    · exact .inl fun x => by simp [first, parity_flipAt, second]
  · by_cases first : l = i
    · exact first ▸ congrFun e 0
    have single : {l} = S := eq_of_subset_of_card_le (by simp [hS, first, mem_coe.1 hl]) (by simp [hS, hi]; omega)
    simpa [← single] using congrFun e 1

/-! ## What simple functions have in common -/

/-- **Lemma 10.8(a).** -/
theorem Simple.Lxor_le (h : Simple f) : (Lxor f : ℝ) ≤ 5 := by
  obtain ⟨k, φ, hφ, π, hπ, rfl⟩ := h
  refine (isMeasure_Lxor.eval_le φ (g := fun j x => π x j) (k := 1) fun j => ?_).trans ?_
  · obtain ⟨S, b, e⟩ := hπ.exists_parity j
    simp only [e]
    exact (isMeasure_Lxor.beq _ b).trans_le (by exact_mod_cast Lxor_parity S)
  · rw [one_mul]; exact_mod_cast form_size hφ

/-- **Lemma 10.8(a).** Every relevant variable adds at least 1/4 to the total influence. -/
theorem Simple.card_relevant_le (h : Simple f) : (#(relevant f) : ℝ) ≤ 4 * totalInfluence f := by
  have quarter (i) (hi : i ∈ relevant f) : 1 ≤ 4 * (unif (ι → Bool)).pr fun x => f (flipAt i x) ≠ f x := by
    obtain ⟨k, φ, hφ, π, hπ, rfl⟩ := h
    obtain ⟨z, hz⟩ := mem_relevant.1 hi
    obtain ⟨j, block, pivotal⟩ := hπ.exists_pivotal φ.eval hz
    obtain ⟨l, l', ensure⟩ := form_pivotal hφ j _ pivotal
    refine (fibre_is_dense (fun x b => π x (cond b l l')) (fun x y z => by simp only [hπ.map_add_add]; rfl) z
      fun x e => ?_).trans_eq (congrArg (· * _) (by norm_num))
    exact (congrArg φ.eval (block x)).trans_ne (ensure _ (congrFun e true) (congrFun e false))
  calc (#(relevant f) : ℝ) = ∑ _ ∈ relevant f, 1 := by simp
    _ ≤ ∑ i ∈ relevant f, 4 * (unif (ι → Bool)).pr fun x => f (flipAt i x) ≠ f x := sum_le_sum quarter
    _ ≤ ∑ i, 4 * (unif (ι → Bool)).pr fun x => f (flipAt i x) ≠ f x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_nonneg (by norm_num) (Law.pr_nonneg _ _)
    _ = 4 * totalInfluence f := by simp only [totalInfluence, sensitivity_eq_sum, Law.ex_sum, mul_sum, Law.pr_eq]

/-- Among any three variables that are sensitive at one point, two always have the same effect. -/
def Slack.TwoPivotal (f : BoolFn ι) : Prop :=
  let same i j := ∀ y, f (flipAt i y) = f (flipAt j y)
  ∀ x i, f (flipAt i x) ≠ f x → ∀ j, f (flipAt j x) ≠ f x → ∀ l, f (flipAt l x) ≠ f x → same i j ∨ same i l ∨ same j l

omit [Fintype ι] in
/-- **Lemma 10.8(b).** At most two blocks are pivotal at any point. -/
theorem Simple.twoPivotal (h : Simple f) : TwoPivotal f := by
  obtain ⟨k, φ, hφ, π, hπ, rfl⟩ := h
  intro x i hi j hj l hl
  obtain ⟨a, ha, pa⟩ := hπ.exists_pivotal φ.eval hi
  obtain ⟨b, hb, pb⟩ := hπ.exists_pivotal φ.eval hj
  obtain ⟨c, hc, pc⟩ := hπ.exists_pivotal φ.eval hl
  have few : #{a, b, c} ≤ 2 := (card_le_card (by simp [insert_subset_iff, pa, pb, pc])).trans (form_sensitivity hφ (π x))
  have : a = b ∨ a = c ∨ b = c := by_contra fun h => by simp_all [card_insert_of_notMem]
  rcases this with rfl | rfl | rfl <;> simp [ha _, hb _, hc _]

/-- **Lemma 10.8(c).** Every zero lies in a subspace of zeros of codimension at most 2. So a space of dimension 3
through the zero contains another. -/
theorem Simple.exists_other_zero (h : Simple f) {z : ι → Bool} (hz : f z = false) (u v w : ι → Bool) :
    ∃ y ∈ [u, v, z + u + v, z + u + w, z + v + w, u + v + w, w], f y = false := by
  obtain ⟨k, φ, hφ, π, hπ, rfl⟩ := h
  obtain ⟨j, l, ensure⟩ := form_zero hφ _ hz
  suffices h : ∃ y ∈ [u, v, z + u + v, z + u + w, z + v + w, u + v + w, w], π y j = π z j ∧ π y l = π z l from
    h.imp fun y hy => ⟨hy.1, ensure _ hy.2.1 hy.2.2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, hπ.map_add_add]
  simp only [Pi.add_apply]
  generalize π z j = z₁, π u j = u₁, π v j = v₁, π w j = w₁, π z l = z₂, π u l = u₂, π v l = v₂, π w l = w₂
  decide +kernel +revert

end Majority
