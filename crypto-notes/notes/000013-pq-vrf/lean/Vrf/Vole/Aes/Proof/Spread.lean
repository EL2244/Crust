import Vrf.Vole.Aes.Proof.Model
import Vrf.Vole.Aes.Statement.Bounds
/-! # Random functions whose values are spread

A few prescribed values, collisions, Fact 1, and the count of further arguments. -/
noncomputable section
namespace Vrf.Vole.Aes
open Classical Finset Function
open scoped BigOperators
variable {Ω A B : Type} [Fintype Ω] {g : Ω → A → B} {p : ℝ} {k : ℕ}

theorem Spread.one (h : Spread g p k) (hk : 1 ≤ k) (a : A) (y : B) : pr (fun ω => g ω a = y) ≤ p := by
  simpa using h {a} (fun _ => y) (by simpa)
theorem Spread.two (h : Spread g p k) (hk : 2 ≤ k) {a b : A} (y y' : B) (n : a ≠ b) :
    pr (fun ω => g ω a = y ∧ g ω b = y') ≤ p ^ 2 := by
  have c : #({a, b} : Finset A) = 2 := card_pair n
  simpa [c, n, n.symm] using h {a, b} (fun x => if x = a then y else y') (by omega)
theorem Spread.three (h : Spread g p k) (hk : 3 ≤ k) {a b c : A} (y y' y'' : B) (n : a ≠ b) (n' : a ≠ c) (n'' : b ≠ c) :
    pr (fun ω => g ω a = y ∧ g ω b = y' ∧ g ω c = y'') ≤ p ^ 3 := by
  have e : #({a, b, c} : Finset A) = 3 := by rw [card_insert_of_notMem (by simp [*]), card_pair n'']
  simpa [e, n, n.symm, n'.symm, n''.symm] using
    h {a, b, c} (fun x => if x = a then y else if x = b then y' else y'') (by omega)
theorem Spread.four (h : Spread g p k) (hk : 4 ≤ k) {a b c d : A} (y₁ y₂ y₃ y₄ : B) (n₁ : a ≠ b) (n₂ : a ≠ c) (n₃ : a ≠ d)
    (n₄ : b ≠ c) (n₅ : b ≠ d) (n₆ : c ≠ d) : pr (fun ω => g ω a = y₁ ∧ g ω b = y₂ ∧ g ω c = y₃ ∧ g ω d = y₄) ≤ p ^ 4 := by
  have e : #({a, b, c, d} : Finset A) = 4 := by
    rw [card_insert_of_notMem (by simp [*]), card_insert_of_notMem (by simp [*]), card_pair n₆]
  simpa [e, n₁.symm, n₂.symm, n₃.symm, n₄.symm, n₅.symm, n₆.symm] using
    h {a, b, c, d} (fun x => if x = a then y₁ else if x = b then y₂ else if x = c then y₃ else y₄) (by omega)
theorem pr_le_one [Nonempty Ω] {E : Ω → Prop} : pr E ≤ 1 := by
  exact (pr_le_expect (f := fun _ => 1) (fun _ => zero_le_one) fun _ _ => le_rfl).trans (by simp)
theorem pr_true [Nonempty Ω] {E : Ω → Prop} (h : ∀ ω, E ω) : pr E = 1 := by simp [pr, h]

variable [Fintype B]
theorem Spread.one_le [Nonempty Ω] (h : Spread g p k) (hk : 1 ≤ k) (a : A) : 1 ≤ Fintype.card B * p := by
  rw [← pr_true (E := fun _ : Ω => True) fun _ => trivial]
  exact pr_union_le univ (fun y ω => g ω a = y) (fun ω _ => ⟨_, mem_univ _, rfl⟩) fun y _ => h.one hk a y
/-- Two values that one unknown fixes. -/
theorem Spread.tied_two (h : Spread g p k) (hk : 2 ≤ k) {a b : A} (f : B → B) (n : a ≠ b) :
    pr (fun ω => g ω b = f (g ω a)) ≤ Fintype.card B * p ^ 2 :=
  pr_union_le univ (fun y ω => g ω a = y ∧ g ω b = f y) (fun _ e => ⟨_, mem_univ _, rfl, e⟩) fun _ _ => h.two hk _ _ n
theorem Spread.tied_three (h : Spread g p k) (hk : 3 ≤ k) {a b c : A} (f f' : B → B) (n : a ≠ b) (n' : a ≠ c) (n'' : b ≠ c) :
    pr (fun ω => g ω b = f (g ω a) ∧ g ω c = f' (g ω a)) ≤ Fintype.card B * p ^ 3 :=
  pr_union_le univ (fun y ω => g ω a = y ∧ g ω b = f y ∧ g ω c = f' y) (fun _ e => ⟨_, mem_univ _, rfl, e⟩)
    fun _ _ => h.three hk _ _ _ n n' n''
/-- Each argument of Y collides with a partner outside Y. -/
theorem Spread.collide [Nonempty Ω] (h : Spread g p k) (hp : 0 ≤ p) (Y : Finset A) (par : A → A) (out : ∀ y ∈ Y, par y ∉ Y)
    (hk : 2 * #Y ≤ k) : pr (fun ω => ∀ y ∈ Y, g ω y = g ω (par y)) ≤ (Fintype.card B * p ^ 2) ^ #Y := by
  rcases Y.eq_empty_or_nonempty with rfl | ⟨a₀, h₀⟩
  · simpa using pr_le_one
  have c₀ := card_pos.2 ⟨a₀, h₀⟩
  have one := h.one_le (by omega) a₀
  set R := Y.image par
  have cR : #R ≤ #Y := card_image_le
  have dis : Disjoint Y R := by
    simp only [R, disjoint_right, mem_image]; rintro _ ⟨y, hy, rfl⟩; exact out y hy
  let val (v : R → B) (a : A) : B := if ha : a ∈ R then v ⟨a, ha⟩ else
    if hb : par a ∈ R then v ⟨par a, hb⟩ else g (Classical.arbitrary Ω) a
  refine (pr_union_le (r := p ^ (#Y + #R)) univ (fun (v : R → B) ω => ∀ a ∈ Y ∪ R, g ω a = val v a) (fun ω e => ?_) fun v _ => ?_).trans ?_
  · refine ⟨fun a => g ω a, mem_univ _, fun a ha => ?_⟩
    by_cases r : a ∈ R
    · simp [val, r]
    · have y := (mem_union.1 ha).resolve_right r
      have y' : par a ∈ R := mem_image_of_mem par y
      simp [val, r, y', e a y]
  · rw [← card_union_of_disjoint dis]; exact h _ _ (by rw [card_union_of_disjoint dis]; omega)
  · simp only [card_univ, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow]
    calc _ = (Fintype.card B * p) ^ #R * p ^ #Y := by ring
      _ ≤ (Fintype.card B * p) ^ #Y * p ^ #Y := by gcongr
      _ = _ := by ring

variable [Fintype A]
theorem card_powersetCard_le {α : Type} (s : Finset α) (n : ℕ) : (#(s.powersetCard n) : ℝ) ≤ #s ^ n / n.factorial := by
  rw [card_powersetCard]; exact_mod_cast Nat.choose_le_pow_div n #s
/-- Fact 1. -/
theorem Spread.crowd (h : Spread g p k) (hp : 0 ≤ p) {M : ℕ} (hk : M + 1 ≤ k) :
    pr (fun ω => ∃ u, M < #{v | g ω v = g ω u}) ≤ Fintype.card B * (Fintype.card A * p) ^ (M + 1) / (M + 1).factorial := by
  refine (pr_union_le (r := p ^ (M + 1)) ((univ : Finset B) ×ˢ (univ : Finset A).powersetCard (M + 1))
    (fun z ω => ∀ a ∈ z.2, g ω a = z.1) (fun ω e => ?_) fun z hz => ?_).trans ?_
  · obtain ⟨u, e⟩ := e
    obtain ⟨s, hs, c⟩ := exists_subset_card_eq (n := M + 1) e
    exact ⟨(g ω u, s), by simp [c], fun a ha => by simpa using hs ha⟩
  · have c : #z.2 = M + 1 := by simpa using hz
    rw [← c]; exact h _ _ (by omega)
  · rw [card_product, Nat.cast_mul, card_univ, mul_pow, mul_div_assoc, mul_assoc, mul_div_right_comm]
    gcongr; simpa using card_powersetCard_le (univ : Finset A) (M + 1)
/-- Beyond one for each commitment, x further arguments collide with the arguments in T. -/
theorem Spread.more [Nonempty Ω] (h : Spread g p k) (hp : 0 ≤ p) (T : Finset A) {x : ℕ} (hk : 2 * x ≤ k) :
    pr (fun ω => #(T.image (g ω)) + x ≤ #{v | ∃ a ∈ T, g ω v = g ω a}) ≤
      (Fintype.card A * #T * (Fintype.card B * p ^ 2)) ^ x / x.factorial := by
  refine (pr_union_le (r := (Fintype.card B * p ^ 2) ^ x) (((univ : Finset A) ×ˢ T).powersetCard x)
    (fun Z ω => (∃ (Y : Finset A) (par : A → A), Z = Y.image (fun y => (y, par y)) ∧ ∀ y ∈ Y, par y ∉ Y) ∧
      ∀ z ∈ Z, g ω z.1 = g ω z.2) (fun ω e => ?_) fun Z hZ => ?_).trans ?_
  · let rep (b : B) (a : A) : A := if hb : ∃ a ∈ T, g ω a = b then hb.choose else a
    have hr : ∀ v, (∃ a ∈ T, g ω v = g ω a) → ∀ a, rep (g ω v) a ∈ T ∧ g ω (rep (g ω v) a) = g ω v ∧ rep (g ω v) a = rep (g ω v) v := by
      rintro v ⟨a, ha, e⟩ a'
      have hb : ∃ a ∈ T, g ω a = g ω v := ⟨a, ha, e.symm⟩
      simpa [rep, dif_pos hb] using hb.choose_spec
    set P : Finset A := {v | ∃ a ∈ T, g ω v = g ω a}
    have c : #{v ∈ P | rep (g ω v) v = v} ≤ #(T.image (g ω)) := by
      refine card_le_card_of_injOn (g ω) (fun v hv => ?_) fun v hv v' hv' e => ?_
      · obtain ⟨⟨a, ha, e⟩, -⟩ : (∃ a ∈ T, g ω v = g ω a) ∧ _ := by simpa [P] using hv
        simpa using ⟨a, ha, e.symm⟩
      · obtain ⟨h1, h2⟩ : (∃ a ∈ T, g ω v = g ω a) ∧ rep (g ω v) v = v := by simpa [P] using hv
        obtain ⟨-, h4⟩ : (∃ a ∈ T, g ω v' = g ω a) ∧ rep (g ω v') v' = v' := by simpa [P] using hv'
        rw [← h2, ← h4, ← e, (hr v h1 v').2.2]
    have c' := card_filter_add_card_filter_not (s := P) fun v => rep (g ω v) v = v
    obtain ⟨Y, hY, cY⟩ := exists_subset_card_eq (n := x) (s := {v ∈ P | ¬ rep (g ω v) v = v}) (by omega)
    have hy : ∀ y ∈ Y, (∃ a ∈ T, g ω y = g ω a) ∧ ¬ rep (g ω y) y = y := fun y hy => by simpa [P] using hY hy
    refine ⟨Y.image fun y => (y, rep (g ω y) y), ?_, ⟨Y, _, rfl, fun y h1 h2 => (hy _ h2).2 ?_⟩, ?_⟩
    · rw [mem_powersetCard, card_image_of_injective _ fun a b e => (Prod.ext_iff.1 e).1]
      exact ⟨fun z hz => by obtain ⟨y, h1, rfl⟩ := mem_image.1 hz; simpa using (hr y (hy y h1).1 y).1, cY⟩
    · rw [(hr y (hy y h1).1 y).2.1, (hr y (hy y h1).1 _).2.2]
    · intro z hz; obtain ⟨y, h1, rfl⟩ := mem_image.1 hz; exact (hr y (hy y h1).1 y).2.1.symm
  · by_cases e : ∃ (Y : Finset A) (par : A → A), Z = Y.image (fun y => (y, par y)) ∧ ∀ y ∈ Y, par y ∉ Y
    · obtain ⟨Y, par, rfl, out⟩ := e
      have c : #Y = x := by
        rw [← (mem_powersetCard.1 hZ).2, card_image_of_injective _ fun a b e => (Prod.ext_iff.1 e).1]
      rw [← c]
      exact le_trans (pr_mono fun ω e y hy => e.2 (y, par y) (mem_image_of_mem _ hy)) (h.collide hp Y par out (by omega))
    · rw [pr_false fun ω h => e h.1]; positivity
  · rw [mul_pow (_ * _ : ℝ), mul_div_right_comm]
    gcongr; simpa using card_powersetCard_le ((univ : Finset A) ×ˢ T) x
end Vrf.Vole.Aes
