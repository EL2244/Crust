import SubgroupMembership.Background.Lengths
import SubgroupMembership.Definitions

/-!
# Nielsen's method, for pairs

Shorten a pair of elements of a free group as far as exchanging, inverting, multiplying and conjugating allow. Then one
member is trivial or the pair is reduced. It follows that `Aut(F₂)` is finitely generated, so that it has a
membership problem.
-/

namespace SubgroupMembership.Nielsen

open FreeGroup

variable {α : Type} [DecidableEq α] {P : FreeGroup α → FreeGroup α → Prop} {u v : FreeGroup α}

/-- A property of pairs that is kept by Nielsen's three moves. -/
structure Invariant (P : FreeGroup α → FreeGroup α → Prop) : Prop where
  swap : ∀ {u v}, P u v → P v u
  inv : ∀ {u v}, P u v → P u v⁻¹
  mul : ∀ {u v}, P u v → P u (u * v)

/-- A shortest pair with a property that is kept by these moves and by conjugation. -/
structure Shortest (P : FreeGroup α → FreeGroup α → Prop) (u v : FreeGroup α) : Prop where
  invariant : Invariant P
  conj : ∀ c {u v}, P u v → P (c * u * c⁻¹) (c * v * c⁻¹)
  holds : P u v
  le : ∀ {u' v'}, P u' v' → norm u + norm v ≤ norm u' + norm v'

namespace Shortest

theorem swap (h : Shortest P u v) : Shortest P v u :=
  ⟨h.invariant, h.conj, h.invariant.swap h.holds, fun h' => Nat.add_comm .. ▸ h.le h'⟩

theorem inv (h : Shortest P u v) : Shortest P u v⁻¹ :=
  ⟨h.invariant, h.conj, h.invariant.inv h.holds, fun h' => by simpa using h.le h'⟩

theorem le_mul_left (h : Shortest P u v) : norm v ≤ norm (u * v) := by
  simpa using h.le (h.invariant.mul h.holds)

theorem le_mul_right (h : Shortest P u v) : norm v ≤ norm (v * u) := by
  simpa only [← mul_inv_rev, norm_inv_eq] using h.inv.swap.inv.swap.le_mul_left

/-- If `u` cancelled away in `v u v⁻¹`, then half of it would cancel in `u²`. -/
theorem survives_conjugation (h : Shortest P u v) (hu : u ≠ 1) :
    norm v + norm v⁻¹ < norm (v * u) + norm (u * v⁻¹) := by
  have tree := four_point u v⁻¹ u
  have right := h.inv.le_mul_left
  have := h.le_mul_right
  have := norm_lt_norm_mul_self hu
  simp only [inv_inv, norm_inv_eq] at tree right ⊢
  omega

/-- If `u` cancelled away in `v u v`, then conjugating `(u, u v)` by the first letter of `u` would give a shorter pair. -/
theorem survives_repetition (h : Shortest P u v) (hu : u ≠ 1) : norm v + norm v < norm (v * u) + norm (u * v) := by
  obtain ⟨x, r, hx, hr, rfl⟩ : ∃ x r : FreeGroup α, norm x = 1 ∧ norm r < norm u ∧ x * r = u := by
    obtain ⟨a, w, eq⟩ := List.exists_cons_of_ne_nil (mt toWord_eq_nil_iff.1 hu)
    exact ⟨FreeGroup.mk [a], FreeGroup.mk w, rfl, norm_mk_le.trans_lt (by simp [FreeGroup.norm, eq]),
      (congrArg FreeGroup.mk eq).symm.trans mk_toWord⟩
  have shortest := h.le (h.conj x⁻¹ (h.invariant.mul h.holds))
  have vx := four_point v (x * r) x
  have rv := four_point r (x * r)⁻¹ v
  have rvx := four_point r v (v * x)
  have left := h.le_mul_left
  have right := h.le_mul_right
  have long := h.swap.le_mul_left
  have even := norm_mul_mod_two v (x * r)
  have rx := FreeGroup.norm_mul_le r x
  rw [norm_inv_eq, inv_inv] at rv
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, inv_mul_cancel, mul_one, inv_inv,
    norm_inv_eq] at shortest vx rv rvx left ⊢
  omega

/-- The middle factor `u` survives in every product of three. -/
theorem survives (h : Shortest P u v) (hu : u ≠ 1) {a c : FreeGroup α} (ha : a = u ∨ a = v ∨ a = v⁻¹)
    (hc : c = u ∨ c = v ∨ c = v⁻¹) : norm a + norm c < norm (a * u) + norm (u * c) := by
  have square := norm_lt_norm_mul_self hu
  rcases ha with ha | ha | ha <;> rcases hc with hc | hc | hc <;> rw [ha, hc]
  · exact Nat.add_lt_add square square
  · exact Nat.add_lt_add_of_lt_of_le square h.le_mul_left
  · exact Nat.add_lt_add_of_lt_of_le square h.inv.le_mul_left
  · exact Nat.add_lt_add_of_le_of_lt h.le_mul_right square
  · exact h.survives_repetition hu
  · exact h.survives_conjugation hu
  · exact Nat.add_lt_add_of_le_of_lt h.inv.le_mul_right square
  · simpa only [inv_inv] using h.inv.survives_conjugation hu
  · exact h.inv.survives_repetition hu

theorem isReducedFamily (h : Shortest P u v) (hu : u ≠ 1) (hv : v ≠ 1) : IsReducedFamily ![u, v] := by
  -- the four letters play the same role
  have symmetry (b : Fin 2 × Bool) : letter ![u, v] b ≠ 1 ∧ ∃ z, Shortest P (letter ![u, v] b) z ∧ ∀ a : Fin 2 × Bool,
      (a.1 = b.1 → a.2 = b.2) → letter ![u, v] a = letter ![u, v] b ∨ letter ![u, v] a = z ∨ letter ![u, v] a = z⁻¹ :=
    match b with
    | (0, true) => ⟨hu, v, h, by simp [letter, Fin.forall_fin_two]⟩
    | (0, false) => ⟨inv_ne_one.2 hu, v, h.swap.inv.swap, by simp [letter, Fin.forall_fin_two]⟩
    | (1, true) => ⟨hv, u, h.swap, by simp [letter, Fin.forall_fin_two]⟩
    | (1, false) => ⟨inv_ne_one.2 hv, u, h.inv.swap, by simp [letter, Fin.forall_fin_two]⟩
  refine ⟨fun {a b} ab => ?_, fun {a b c} abc => ?_⟩ <;> obtain ⟨ne, z, short, others⟩ := symmetry b
  · have : norm (letter ![u, v] a) ≤ norm (letter ![u, v] a * letter ![u, v] b) := by
      rcases others a (isReduced_cons_cons.1 ab).1 with eq | eq | eq <;> rw [eq]
      exacts [(norm_lt_norm_mul_self ne).le, short.le_mul_right, short.inv.le_mul_right]
    have := mt FreeGroup.norm_eq_zero.1 ne
    omega
  · exact short.survives ne (others a (isReduced_cons_cons.1 abc).1)
      (others c fun eq => ((isReduced_cons_cons.1 abc.tail).1 eq.symm).symm)

end Shortest

/-- **Nielsen reduction.** If a property of pairs is kept by the moves and by conjugation, and rules out a trivial
member, then it holds for a pair whose substitution into words makes none of them shorter. -/
theorem Invariant.exists_reduced (invariant : Invariant P) (conj : ∀ c {u v}, P u v → P (c * u * c⁻¹) (c * v * c⁻¹))
    (ne_one : ∀ {u v}, P u v → u ≠ 1) (h : P u v) : ∃ u v, P u v ∧ ∀ w : F 2, norm w ≤ norm (lift ![u, v] w) := by
  obtain ⟨⟨u, v⟩, holds, least⟩ := (measure fun p : FreeGroup α × FreeGroup α => norm p.1 + norm p.2).wf.has_min
    {p | P p.1 p.2} ⟨(u, v), h⟩
  have short : Shortest P u v := ⟨invariant, conj, holds, fun {u' v'} h' => Nat.le_of_not_lt (least (u', v') h')⟩
  exact ⟨u, v, holds, (short.isReducedFamily (ne_one holds) (ne_one short.swap.holds)).norm_le⟩

/-! ## The automorphisms of `F₂` -/

/-- The automorphism of a free group that is given by the images of the generators, and by those under its inverse. -/
def substitution {r : ℕ} (f g : Fin r → F r) (inverse : ∀ i, lift g (f i) = of i ∧ lift f (g i) = of i := by decide) :
    MulAut (F r) :=
  (lift f).toMulEquiv (lift g) (ext_hom _ _ fun i => by simp [inverse]) (ext_hom _ _ fun i => by simp [inverse])

@[simp] theorem substitution_of {r : ℕ} (f g : Fin r → F r) (h) (i : Fin r) : substitution f g h (of i) = f i :=
  lift_apply_of

theorem aut_ext {φ ψ : MulAut (F 2)} (h₀ : φ (of 0) = ψ (of 0)) (h₁ : φ (of 1) = ψ (of 1)) : φ = ψ :=
  MulEquiv.toMonoidHom_injective (ext_hom _ _ (Fin.forall_fin_two.2 ⟨h₀, h₁⟩))

/-- The three moves, as automorphisms. -/
def move : Fin 3 → MulAut (F 2)
  | 0 => substitution ![of 1, of 0] ![of 1, of 0]
  | 1 => substitution ![of 0, (of 1)⁻¹] ![of 0, (of 1)⁻¹]
  | 2 => substitution ![of 0, of 0 * of 1] ![of 0, (of 0)⁻¹ * of 1]

/-- The group that they generate. -/
def moves : Subgroup (MulAut (F 2)) := .closure (Set.range move)

/-- The bases to which the automorphisms in `A` take the standard one. -/
def Bases (A : Set (MulAut (F 2))) (u v : F 2) : Prop := ∃ φ ∈ A, φ (of 0) = u ∧ φ (of 1) = v

theorem invariant_bases {A : Set (MulAut (F 2))} (h : ∀ φ ∈ A, ∀ ψ ∈ moves, φ * ψ ∈ A) : Invariant (Bases A) := by
  have step {φ} (hφ : φ ∈ A) (i) : Bases A (φ (move i (of 0))) (φ (move i (of 1))) :=
    ⟨_, h φ hφ _ (Subgroup.subset_closure ⟨i, rfl⟩), rfl, rfl⟩
  constructor <;> rintro _ _ ⟨φ, hφ, rfl, rfl⟩
  · simpa [move] using step hφ 0
  · simpa [move] using step hφ 1
  · simpa [move] using step hφ 2

theorem conj_mem_moves (c : F 2) : MulAut.conj c ∈ moves := by
  have I : Invariant (Bases moves) := invariant_bases fun _ hφ _ hψ => moves.mul_mem hφ hψ
  have conj {u v} (h : Bases moves u v) : Bases moves (u * u * u⁻¹) (u * v * u⁻¹) := by
    simpa [mul_assoc] using I.mul (I.inv (I.mul (I.inv h)))
  have standard : Bases moves (of 0) (of 1) := ⟨1, moves.one_mem, rfl, rfl⟩
  have generators : ∀ i, Bases moves (MulAut.conj (of i) (of 0)) (MulAut.conj (of i) (of 1)) :=
    Fin.forall_fin_two.2 ⟨conj standard, I.swap (conj (I.swap standard))⟩
  refine (Subgroup.closure_le (moves.comap MulAut.conj)).2 ?_ (show c ∈ Subgroup.closure (Set.range of) by simp)
  rintro _ ⟨i, rfl⟩
  obtain ⟨φ, hφ, h₀, h₁⟩ := generators i
  exact show MulAut.conj (of i) ∈ moves from aut_ext h₀ h₁ ▸ hφ

/-- **Nielsen's theorem.** The three moves generate `Aut(F₂)`. -/
theorem mem_moves (φ : MulAut (F 2)) : φ ∈ moves := by
  by_contra bad
  let Bad := Bases {ψ | ψ ∉ moves}
  have I : Invariant Bad := invariant_bases fun _ hφ _ hψ => mt (moves.mul_mem_cancel_right hψ).1 hφ
  have conj (c) {u v} : Bad u v → Bad (c * u * c⁻¹) (c * v * c⁻¹) := by
    rintro ⟨ψ, hψ, rfl, rfl⟩
    exact ⟨MulAut.conj c * ψ, mt (moves.mul_mem_cancel_left (conj_mem_moves c)).1 hψ, rfl, rfl⟩
  have ne_one {u v} : Bad u v → u ≠ 1 := by rintro ⟨ψ, -, rfl, -⟩; simp
  -- some bad automorphism shortens no word, so its inverse takes the generators to letters
  obtain ⟨_, _, ⟨ψ, hψ, rfl, rfl⟩, long⟩ := I.exists_reduced conj ne_one ⟨φ, bad, rfl, rfl⟩
  have short (i) : norm (ψ⁻¹ (of i)) ≤ 1 := by
    have := long (ψ⁻¹ (of i))
    rw [← lift_unique ψ.toMonoidHom (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)] at this
    simpa using this
  -- and from there the moves lead to the identity
  have positive {u v} (h : Bad u v) (short : norm v ≤ 1) : ∃ j, Bad (of j) u := by
    obtain ⟨w, length, rfl⟩ : ∃ w : Word 2, w.length ≤ 1 ∧ mk w = v := ⟨_, short, mk_toWord⟩
    match w, length with
    | [], _ => exact (ne_one (I.swap h) rfl).elim
    | [(j, true)], _ => exact ⟨j, I.swap h⟩
    | [(j, false)], _ => exact ⟨j, I.swap (I.inv h)⟩
  obtain ⟨j, h⟩ := positive ⟨ψ⁻¹, mt moves.inv_mem_iff.1 hψ, rfl, rfl⟩ (short 1)
  obtain ⟨i, h⟩ := positive h (short 0)
  have standard : ¬Bad (of 0) (of 1) := fun ⟨χ, hχ, h₀, h₁⟩ => hχ (aut_ext (ψ := 1) h₀ h₁ ▸ moves.one_mem)
  obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = j ∨ i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  · obtain ⟨χ, -, h₀, h₁⟩ := h
    exact absurd (of_injective (χ.injective (h₀.trans h₁.symm))) (by decide)
  · exact standard h
  · exact standard (I.swap h)

instance : Group.FG (MulAut (F 2)) :=
  ⟨(Set.finite_range move).toFinset, by rw [Set.Finite.coe_toFinset]; exact (Subgroup.eq_top_iff' _).2 mem_moves⟩

end SubgroupMembership.Nielsen
