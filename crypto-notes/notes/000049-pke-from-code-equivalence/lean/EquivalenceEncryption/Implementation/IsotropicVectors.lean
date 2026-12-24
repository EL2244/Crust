import EquivalenceEncryption.Implementation.SquareRoots

/-! # Drawing an isotropic vector

A self-orthogonal code `H` that is not yet self-dual can be enlarged by any isotropic vector of `H^⊥` outside `H`. To draw a uniform
such vector, fix a direction `w ∈ H^⊥` that is not isotropic, draw the component `x` orthogonal to `w`, and solve a quadratic
equation for the component along `w`. Each root is chosen with probability one half. -/

noncomputable section
namespace EquivalenceEncryption.CodeSampler
open Matrix Complexity Cryptography LinearCode

section Geometry
variable {p : OddPrime} {n : ℕ} {H P : Code p n} {u v w x y : Fin n → 𝔽 p} {s t : 𝔽 p}

/-- The code is self-orthogonal, but not self-dual. -/
def Incomplete (H : Code p n) : Prop := H ≤ dual H ∧ ¬dual H ≤ H

/-- Adding `v` to the self-orthogonal code `H` gives a larger self-orthogonal code. -/
def Extends (H : Code p n) (v : Fin n → 𝔽 p) : Prop := v ∈ dual H ∧ v ⬝ᵥ v = 0 ∧ v ∉ H

/-- The span of `H` and `v`. -/
def adjoin (H : Code p n) (v : Fin n → 𝔽 p) : Code p n := H ⊔ .span (𝔽 p) {v}

theorem mem_dual_adjoin : x ∈ dual (adjoin H w) ↔ x ∈ dual H ∧ w ⬝ᵥ x = 0 := by
  simp only [adjoin, dual_sup, Submodule.mem_inf, mem_dual_span, Set.mem_singleton_iff, forall_eq]

theorem adjoin_eq_ofGenerator (H : Code p n) (v : Fin n → 𝔽 p) :
    adjoin H v = ofGenerator (of (Sum.elim (fun i => basis H i) fun _ : Unit => v)) := by
  change _ = Submodule.span _ (Set.range (Sum.elim _ _))
  rw [Set.Sum.elim_range, Submodule.span_union, Set.range_const]
  exact congrArg (· ⊔ _) (ofGenerator_basis H).symm

/-- Any self-dual code has a word that extends `H`. -/
theorem Incomplete.exists_extends (h : Incomplete H) (four : 4 ∣ n) : ∃ u, Extends H u := by
  obtain ⟨C, selfDual⟩ := exists_selfDual p four
  by_contra none
  have inside : C ⊓ dual H ≤ H := fun u hu =>
    by_contra fun outside => none ⟨u, hu.2, selfDual.dotProduct_eq_zero hu.1 hu.1, outside⟩
  have spans := dual_le_dual inside
  rw [dual_inf, dual_dual, show dual C = C from selfDual] at spans
  refine h.2 fun x hx => ?_
  obtain ⟨c, hc, y, hy, rfl⟩ := Submodule.mem_sup.1 (spans hx)
  exact add_mem (inside ⟨hc, ((dual H).add_mem_iff_left (h.1 hy)).1 hx⟩) hy

/-! ## A direction that is not isotropic -/

/-- The first sum of two basis vectors that is not isotropic. -/
def direction (P : Code p n) : Fin n → 𝔽 p :=
  (((allOf (Fin n × Fin n)).map fun z => basis P z.1 + basis P z.2).find? fun w => w ⬝ᵥ w ≠ 0).getD 0

theorem direction_spec (h : ¬P ≤ dual P) : direction P ∈ P ∧ direction P ⬝ᵥ direction P ≠ 0 := by
  unfold direction
  cases found : ((allOf (Fin n × Fin n)).map fun z => basis P z.1 + basis P z.2).find? fun w => w ⬝ᵥ w ≠ 0 with
  | some w =>
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
    exact ⟨add_mem (basis_mem ..) (basis_mem ..), of_decide_eq_true (List.find?_some found :)⟩
  | none =>
    have sums (i j : Fin n) : (basis P i + basis P j) ⬝ᵥ (basis P i + basis P j) = 0 := by_contra fun ne =>
      List.find?_eq_none.1 found _ (List.mem_map.2 ⟨(i, j), mem_allOf _, rfl⟩) (decide_eq_true ne)
    refine absurd (le_iff_basis.2 fun j => mem_dual_iff_basis.2 (funext fun i => ?_)) h
    simp only [add_dotProduct, dotProduct_add] at sums
    refine mul_left_cancel₀ (pow_ne_zero 3 (two_ne_zero (α := 𝔽 p))) (?_ : _ * (basis P i ⬝ᵥ basis P j) = _ * 0)
    linear_combination 4 * sums i j - sums i i - sums j j + 4 * dotProduct_comm (basis P i) (basis P j)

/-- The components along `w` and orthogonal to it are unique. -/
theorem add_smul_eq_iff (hw : w ⬝ᵥ w ≠ 0) (hx : w ⬝ᵥ x = 0) (hy : w ⬝ᵥ y = 0) : x + s • w = y + t • w ↔ x = y ∧ s = t := by
  refine ⟨fun eq => ?_, fun ⟨a, b⟩ => by rw [a, b]⟩
  obtain rfl : s = t := by simpa [hx, hy, hw] using congrArg (w ⬝ᵥ ·) eq
  exact ⟨add_right_cancel eq, rfl⟩

/-! ## One attempt -/

/-- The vector `x ± s w`. A double root must not count twice, so in that case the minus sign gives the useless vector 0. -/
def slide (w x : Fin n → 𝔽 p) (s : 𝔽 p) (plus : Bool) : Fin n → 𝔽 p :=
  if plus then x + s • w else if s = 0 then 0 else x + (-s) • w

/-- Draws `x` orthogonal to `H` and `w`, and slides it along `w` to one of the isotropic vectors on that line, if there are any. -/
def attempt (H : Code p n) (w : Fin n → 𝔽 p) : Law (Fin n → 𝔽 p) :=
  law fun z : dual (adjoin H w) × Bool => slide w z.1 (squareRoot (-(z.1.val ⬝ᵥ z.1.val) / w ⬝ᵥ w)) z.2

/-- Each vector that extends `H` comes from exactly one choice of `x` and the sign. -/
theorem mass_attempt (mem : w ∈ dual H) (hw : w ⬝ᵥ w ≠ 0) (hv : Extends H v) :
    (attempt H w).mass v = 1 / Nat.card (dual (adjoin H w) × Bool) := by
  obtain ⟨y, hy, t, rfl⟩ : ∃ y ∈ dual (adjoin H w), ∃ t : 𝔽 p, v = y + t • w :=
    ⟨v - (w ⬝ᵥ v / w ⬝ᵥ w) • w, mem_dual_adjoin.2 ⟨sub_mem hv.1 ((dual H).smul_mem _ mem), by simp [hw]⟩, _,
      (sub_add_cancel ..).symm⟩
  have orthogonal := (mem_dual_adjoin.1 hy).2
  have square : -(y ⬝ᵥ y) / w ⬝ᵥ w = t * t := by
    have isotropic := hv.2.1
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_comm y w, orthogonal,
      smul_eq_mul] at isotropic
    rw [div_eq_iff hw]
    linear_combination -isotropic
  have nonzero : 0 ≠ y + t • w := fun zero => hv.2.2 (zero ▸ H.zero_mem)
  rw [← mass_unif' ((⟨y, hy⟩, decide (squareRoot (t * t) = t)) : dual (adjoin H w) × Bool), attempt, Law.mass_def, pr_law]
  refine Law.pr_congr _ fun ⟨⟨x, hx⟩, plus⟩ => ?_
  simp only [slide, apply_ite (· = y + t • w), add_smul_eq_iff hw (mem_dual_adjoin.1 hx).2 orthogonal, nonzero, Prod.mk.injEq,
    Subtype.mk.injEq]
  obtain rfl | ne := eq_or_ne x y
  · have double : -t = t ↔ t = 0 := by rw [neg_eq_iff_add_eq_zero, ← two_mul, mul_eq_zero, or_iff_right two_ne_zero]
    rcases squareRoot_eq_or t with root | root <;> cases plus <;> simp [square, root, double]
  · simp [ne]

/-- **Many vectors extend `H`.** Take one such vector `u`. At least half of `H^⊥` is not orthogonal to `u`, and there every line
in the direction `u` has an isotropic point. -/
theorem card_dual_le (hu : Extends H u) : Nat.card (dual H) ≤ Nat.card {v // Extends H v} * (p.val * 2) := by
  obtain ⟨y, hy, ne⟩ : ∃ y ∈ dual H, y ⬝ᵥ u ≠ 0 := by
    by_contra! orthogonal
    exact hu.2.2 (mem_iff_forall_dual.2 orthogonal)
  refine (Nat.card_le_card_of_surjective (fun z : {v // Extends H v} × 𝔽 p × Bool =>
    (⟨z.1 + z.2.1 • u - if z.2.2 then y else 0, sub_mem (add_mem z.1.2.1 ((dual H).smul_mem _ hu.1))
      (by split_ifs; exacts [hy, zero_mem _])⟩ : dual H)) fun ⟨x, hx⟩ => ?_).trans_eq (by simp [Nat.card_prod])
  obtain ⟨shift, x', eq, mem, crosses⟩ : ∃ (shift : Bool) (x' : Fin n → 𝔽 p),
      (x' - if shift then y else 0) = x ∧ x' ∈ dual H ∧ x' ⬝ᵥ u ≠ 0 := by
    by_cases zero : x ⬝ᵥ u = 0
    · exact ⟨true, x + y, by simp, add_mem hx hy, by rwa [add_dotProduct, zero, zero_add]⟩
    · exact ⟨false, x, by simp, hx, zero⟩
  obtain ⟨a, ha⟩ : ∃ a : 𝔽 p, a * (2 * x' ⬝ᵥ u) = x' ⬝ᵥ x' := ⟨_, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero crosses)⟩
  refine ⟨(⟨x' - a • u, sub_mem mem ((dual H).smul_mem _ hu.1), ?_, fun inside => crosses ?_⟩, a, shift), by simpa using eq⟩
  · simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_comm u x', hu.2.1, smul_eq_mul]
    linear_combination -ha
  · simpa [hu.2.1] using hu.1 _ inside

/-- An attempt succeeds with probability at least a quarter. -/
theorem pr_attempt (mem : w ∈ dual H) (hw : w ⬝ᵥ w ≠ 0) (hu : Extends H u) : 1 ≤ 4 * (attempt H w).pr (Extends H) := by
  classical
  have lines : Nat.card (dual (adjoin H w) × 𝔽 p) ≤ Nat.card (dual H) :=
    Nat.card_le_card_of_injective (fun z => ⟨z.1 + z.2 • w, add_mem (mem_dual_adjoin.1 z.1.2).1 ((dual H).smul_mem _ mem)⟩)
      fun a b eq =>
        have same := (add_smul_eq_iff hw (mem_dual_adjoin.1 a.1.2).2 (mem_dual_adjoin.1 b.1.2).2).1 (Subtype.mk.inj eq)
        Prod.ext (Subtype.ext same.1) same.2
  have many : Nat.card (dual (adjoin H w) × Bool) ≤ 4 * Nat.card {v // Extends H v} := by
    rw [Nat.card_prod, Nat.card_zmod] at lines
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    exact Nat.le_of_mul_le_mul_right (by linarith [card_dual_le hu]) p.prime.pos
  rw [Law.pr_eq_sum, Finset.sum_congr rfl fun v hv => mass_attempt mem hw (Finset.mem_filter.1 hv).2, Finset.sum_const,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, nsmul_eq_mul, ← mul_assoc, mul_one_div,
    one_le_div (Nat.cast_pos.2 Nat.card_pos)]
  exact_mod_cast many

/-- The attempt as a machine carries it out: a uniform codeword is a uniform combination of the basis. -/
theorem attempt_eq (H : Code p n) (w : Fin n → 𝔽 p) : attempt H w =
    (law fun c => c ᵥ* basis (dual (adjoin H w))).bind fun x =>
      (Law.pure (squareRoot (-(x ⬝ᵥ x) / w ⬝ᵥ w))).bind fun s => law (slide w x s) := by
  have word (Q : Code p n) : (law fun c => c ᵥ* basis Q) = law (Subtype.val : Q → _) :=
    law_eq_of_range_eq (basis Q).vecMulLinear.toAddMonoidHom Q.subtype.toAddMonoidHom <| AddSubgroup.ext fun v =>
      mem_iff_basis.symm.trans ⟨fun h => ⟨⟨v, h⟩, rfl⟩, fun ⟨x, eq⟩ => eq ▸ x.2⟩
  rw [word, attempt, law_prod]
  rfl

end Geometry

universe u
variable {α : Type u} {e : α → Tree} {p : α → OddPrime} {n : α → ℕ} {H : ∀ a, Code (p a) (n a)}

@[ptime] theorem ptime_adjoin {v : ∀ a, Fin (n a) → 𝔽 (p a)} (hp : PTime e p) (hn : PTime e n) (hH : PTime e H)
    (hv : PTime e v) : PTime e fun a => adjoin (H a) (v a) :=
  (ptime_ofGenerator hp hn (by polytime)).congr fun _ => adjoin_eq_ofGenerator ..

theorem papprox_attempt {w : ∀ a, Fin (n a) → 𝔽 (p a)} (hp : PTime e p) (hn : PTime e n) (hH : PTime e H) (hw : PTime e w) :
    PApprox e fun a => attempt (H a) (w a) := by
  simp only [attempt_eq]
  polytime [papprox_squareRoot]

/-- **A uniform vector that extends `H` can be drawn in polynomial time.** -/
theorem exists_papprox_extends (hp : PTime e p) (hn : PTime e n) (hH : PTime e H) (four : ∀ a, 4 ∣ n a) :
    ∃ μ : ∀ a, Law (Fin (n a) → 𝔽 (p a)), PApprox e μ ∧ ∀ a, Incomplete (H a) → μ a = (unif _).cond (Extends (H a)) := by
  have spec {a : α} (h : Incomplete (H a)) := direction_spec (P := dual (H a)) (by rw [dual_dual]; exact h.2)
  have likely {a : α} (h : Incomplete (H a)) := pr_attempt (spec h).1 (spec h).2 (h.exists_extends (four a)).choose_spec
  refine ⟨fun a => (attempt (H a) (direction (dual (H a)))).cond fun v => Incomplete (H a) → Extends (H a) v,
    papprox_cond (papprox_attempt hp hn hH (by polytime)) (by polytime) (.const 4) fun a => ?_, fun a h => ?_⟩
  · by_cases h : Incomplete (H a)
    · simpa [h] using likely h
    · simp [h]
  · simp only [h, true_imp_iff]
    refine cond_eq_unif_cond (by linarith [likely h]) fun v v' hv hv' => ?_
    rw [mass_attempt (spec h).1 (spec h).2 hv, mass_attempt (spec h).1 (spec h).2 hv']

end EquivalenceEncryption.CodeSampler
