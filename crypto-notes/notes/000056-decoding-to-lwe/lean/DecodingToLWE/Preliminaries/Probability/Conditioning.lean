import DecodingToLWE.Preliminaries.Probability.Experiments

/-! # Laws that are uniform on a set

The uniform law on a set `E` is written `(unif α).cond E`. Vectors of a given weight and regular vectors are defined in this way.
Here are the ways in which the proof recognizes such a law. -/

noncomputable section
namespace DecodingToLWE
open Classical
variable {α β C : Type} {μ : Law α} {E : α → Prop}

theorem of_mass_cond (h : 0 < μ.pr E) {x : α} (hx : (μ.cond E).mass x ≠ 0) : E x :=
  ((Law.mem_support_cond h).1 (Law.mem_support.2 hx)).2

theorem pr_mul_ex_cond_le (μ : Law α) (E : α → Prop) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : μ.pr E * (μ.cond E).ex f ≤ μ.ex f :=
  (μ.pr_mul_ex_cond E f).trans_le (ex_mono fun x => by split; exacts [le_rfl, hf x])

variable [Finite α] [Nonempty α]

/-- A law is uniform on `E` if it lives on `E` and all outcomes there are equally likely. -/
theorem eq_unif_cond (inside : Always μ E) (equal : ∀ x y, E x → E y → μ.mass x = μ.mass y) : μ = (unif α).cond E := by
  have := Fintype.ofFinite α
  obtain ⟨x, possible, -⟩ := exists_of_pr_ne (μ := μ) (E := fun _ => True) (by simp)
  have pos : 0 < (unif α).pr E := pr_unif_pos ⟨x, inside x possible⟩
  have size : (Nat.card α : ℝ) ≠ 0 := (Nat.cast_pos.2 Nat.card_pos).ne'
  have proportional (y) : μ.mass y = μ.mass x * Nat.card α * (unif α).pr E * ((unif α).cond E).mass y := by
    rw [Law.mass_cond pos, unif_mass]
    split_ifs with e
    · rw [equal y x e (inside x possible)]; field_simp
    · rw [mul_zero]; exact not_not.1 (mt (inside y) e)
  have one := sum_mass μ
  rw [Finset.sum_congr rfl fun y _ => proportional y, ← Finset.mul_sum, sum_mass, mul_one] at one
  exact ext_mass fun y => by rw [proportional y, one, one_mul]

/-- That is so if symmetries of the experiment carry any outcome in `E` to any other. -/
theorem map_eq_unif_cond {κ : Law C} {f : C → α} (inside : ∀ c, κ.mass c ≠ 0 → E (f c))
    (symmetric : ∀ x y, E x → E y → ∃ φ : C → C, φ <$> κ = κ ∧ ∀ c, f c = x → f (φ c) = y) :
    f <$> κ = (unif α).cond E := by
  have le (x y) (hx : E x) (hy : E y) : (f <$> κ).mass x ≤ (f <$> κ).mass y := by
    obtain ⟨φ, preserves, moves⟩ := symmetric x y hx hy
    rw [mass_map, mass_map]
    conv_rhs => rw [← preserves, pr_map]
    exact pr_mono moves
  exact eq_unif_cond (Always.map inside) fun x y hx hy => le_antisymm (le x y hx hy) (le y x hy hx)

/-- A bijection carries the uniform law on a non-empty set to the uniform law on its image. -/
theorem map_unif_cond [Finite β] [Nonempty β] {G : β → Prop} {φ : α → β} (hφ : Function.Bijective φ) (h : ∀ x, G (φ x) ↔ E x)
    (x : α) (hx : E x) : φ <$> (unif α).cond E = (unif β).cond G := ext_ex fun f => by
  rw [ex_map, Law.ex_cond (pr_unif_pos ⟨x, hx⟩), Law.ex_cond (pr_unif_pos ⟨φ x, (h x).2 hx⟩), Law.pr, Law.pr,
    ← ex_unif_bijective hφ, ← ex_unif_bijective hφ]
  simp only [h]

end DecodingToLWE
