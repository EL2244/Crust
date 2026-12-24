import ShiftConjugacy.Arithmetic.Lifts
import ShiftConjugacy.Arithmetic.Semisimple
/-!
# Small isomorphisms modulo the radical

The quotient of Λ by its radical is a lattice. As operators take multiplication on the left, and multiplication by the
idempotent e on the right. Once `a` is inverted, the endomorphisms are the elements that commute with e, acting on the
right. So the theorem of `Semisimple` applies.
-/
namespace ShiftConjugacy.Arithmetic
open Matrix Finset
open scoped Nat
variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {O : Order V}
  {e e' u v : O.ring} {g : Matrix ι ι ℚ} {n c l : ℕ} {H : Submonoid O.ring}

/-- Bounds the entries of the operators, when `c` bounds the basis. -/
def operatorBound (c : ℕ) : ℕ := c * (1 + c) + inverseBound c + c

def quotientBound (c : ℕ) : ℕ := semisimpleBound (c * operatorBound c * c + 2 * c)

namespace Order.Basis
variable (b : O.Basis ι)

/-- The quotient of Λ by its radical, with the standard norm on its coordinates. -/
def lattice : NormedLattice ι := { (standard : NormedLattice ι) with points := b.coord.range }

/-- The two parts of `X` that `e` cuts out. -/
def part (e : O.ring) (X : Matrix ι ι ℚ) (side : Bool) : Matrix ι ι ℚ := X * cond side (b.right e) (1 - b.right e)

/-- The operators: `a`, its inverse, and the two parts of each matrix in the basis and in the dual basis. -/
noncomputable def action (idempotent : IsIdempotentElem e) : Action ι (Bool × ι) where
  operators := {b.a.val, b.a⁻¹.val} ∪ {x | ∃ i X side, (X = b.left (b.vector i) ∨ X = b.dual i) ∧ x = b.part e X side}
  α p := b.part e (b.left (b.vector p.2)) p.1
  β p := b.part e (b.dual p.2) p.1
  a := b.a
  α_mem _ := .inr ⟨_, _, _, .inl rfl, rfl⟩
  β_mem _ := .inr ⟨_, _, _, .inr rfl, rfl⟩
  a_mem := .inl (.inl rfl)
  inv_mem := .inl (.inr rfl)
  casimir := b.isCasimir.adjoin (idempotent.map _) (fun _ => b.commute ..) (b.commute_dual e)
  central := by
    rintro _ ((rfl | rfl) | ⟨i, X, side, hX, rfl⟩)
    · exact .refl _
    · exact (Commute.refl _).units_inv_right
    · refine .mul_right (by rcases hX with rfl | rfl; exacts [b.commute O.a _, b.commute_dual O.a i]) ?_
      cases side; exacts [(Commute.one_right _).sub_right (b.central e), b.central e]
  generated g h := by
    have : b.a.val = b.left O.a := b.ext_coord fun x => by rw [← right_a, coord_right, coord_left, O.central x]
    rw [this, ← sum_left]
    exact .sum_left _ _ _ fun i _ =>
      .smul_left (by simpa [part, ← mul_add] using (h (true, i)).add_left (h (false, i))) _

/-- An endomorphism is multiplication on the right by its value at 1, which commutes with `e`. -/
theorem exists_lift {idempotent : IsIdempotentElem e} (h : (b.action idempotent).IsEndo (b.lattice.localize b.a) g) :
    ∃ x, Commute e x ∧ b.Lifts x g := by
  have commute (y side) : Commute (b.part e (b.left y) side) g := by
    rw [← sum_left, part, Finset.sum_mul]
    exact .sum_left _ _ _ fun i _ => by rw [Matrix.smul_mul]; exact (h.1 (side, i)).smul_left _
  have left (y) : Commute (b.left y) g := by simpa [part, ← mul_add] using (commute y true).add_left (commute y false)
  have right : Commute (b.right e) g := by simpa [part, left_one] using commute 1 true
  obtain ⟨k, x, hx⟩ := Filter.Eventually.exists <| h.2 (b.coord 1) <| Filter.Eventually.of_forall fun k =>
    ⟨1 * O.a ^ k, by rw [← coord_right, map_pow, right_a]⟩
  rw [vecMul_vecMul] at hx
  replace hx := b.right_eq (fun y => (left y).symm.mul_left ((b.commute O.a y).pow_left k)) hx
  refine ⟨project e e x, project_intertwines idempotent idempotent x, k, ?_⟩
  rw [map_project, hx]
  exact project_eq (idempotent.map _) (right.mul_right ((b.central e).symm.pow_right k))

/-- So the image of a subgroup of finite index is large among the automorphisms. -/
theorem isLarge (idempotent : IsIdempotentElem e) (index : IndexLE O.a e H n) :
    (b.action idempotent).IsLarge (b.lattice.localize b.a) (b.image index) n where
  pigeonhole g h := by
    choose x commute lifts using fun i => b.exists_lift (h i).1
    choose _ _ lifts' using fun i => b.exists_lift (h i).2
    choose y l pair lifts' using fun i => (lifts i).exists_pair (lifts' i) (commute i)
    obtain ⟨i, j, ne, mem⟩ := index.pigeonhole x y fun i => ⟨_, pair i⟩
    exact ⟨i, j, ne, _, mem, (lifts i).mul (lifts' j)⟩
  unipotent y h := by
    rintro ⟨t, nilpotent⟩
    obtain ⟨z, commute, lifts⟩ := b.exists_lift h
    obtain ⟨k, hz⟩ := id lifts
    have radical : O.Radical (z ^ t) := b.right_eq_zero.1 <| by
      rw [map_pow, hz, (lifts.central.pow_left k).symm.mul_pow, nilpotent, zero_mul]
    obtain ⟨f, hf⟩ := (IsNilpotent.smul ⟨t, nilpotent⟩ (n ! * n ! : ℚ)).isUnit_one_add
    refine ⟨f, ⟨_, index.unipotent_mem commute radical.nilpotent_of_pow k, k, ?_⟩, hf⟩
    simp only [hf, map_add, map_pow, map_nsmul, right_a, hz, add_mul, one_mul, Matrix.smul_mul, ← Nat.cast_mul,
      Nat.cast_smul_eq_nsmul]

/-- A pair acts on the quotient by an invertible matrix, which is integral both ways up to a power of `a`. -/
theorem exists_frame_of_pair (pair : IsPair O.a e e' u v l) : ∃ U : Frame ι, U.val = b.right u ∧
    ∀ᶠ k in Filter.atTop, ∀ w ∈ b.lattice.points,
      w ᵥ* U.val ᵥ* b.a.val ^ k ∈ b.lattice.points ∧ w ᵥ* U⁻¹.val ᵥ* b.a.val ^ k ∈ b.lattice.points := by
  obtain ⟨U, hU⟩ : IsUnit (b.right u) := isUnit_iff_det_ne_zero.2 <| left_ne_zero_of_mul (b := (b.right v).det) <| by
    rw [← det_mul, ← map_mul, pair.mul, map_pow]; exact isUnit_iff_det_ne_zero.1 (b.a.isUnit.pow l)
  have inverse : b.right v = U⁻¹.val * b.a.val ^ l := by
    rw [Units.eq_inv_mul_iff_mul_eq, hU, ← map_mul, pair.mul, map_pow, right_a]
  refine ⟨U, hU, (Filter.eventually_ge_atTop l).mono fun k le => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨x * u * O.a ^ (l + j), ?_⟩, x * v * O.a ^ j, ?_⟩
  · simp only [← coord_right, map_pow, hU]; rfl
  · simp only [← coord_right, map_pow, inverse, pow_add, ← vecMul_vecMul]; rfl

variable {b}

theorem SizeLE.near_lattice (size : b.SizeLE n c) : Near c standard b.lattice 1 := by
  refine ⟨.mono ⟨one_pos, Bounded.one (G := standard).norm_le, fun v hv => ?_⟩ size.gram.pos, size.gram.pos,
    ((Bounded.one (G := standard)).mono size.gram.pos).norm_le, ?_⟩
  · simpa [lattice] using b.exists_coord hv
  · rintro _ ⟨x, rfl⟩ i; simpa using size.denominators x i

/-- The operators are small, and so are their conjugates by `u`, however large `u` is. Conjugation only changes `e` to
`e'`. -/
theorem SizeLE.small_operators (size : b.SizeLE n c) (idempotent : IsIdempotentElem e) (he : EntriesLE n e.val)
    (he' : EntriesLE n e'.val) (forth : e * u = u * e') : ∀ x ∈ (b.action idempotent).operators,
    ∃ x', x * b.right u = b.right u * x' ∧ Small (operatorBound c) x ∧ Small (operatorBound c) x' := by
  unfold operatorBound
  have a : Small c b.a.val := size.right _ size.order.a_le
  have part {e X} (he : EntriesLE n e.val) (hX : Small c X) (side) : Small (c * (1 + c)) (b.part e X side) :=
    hX.mul (by cases side; exacts [Bounded.one.sub (size.right e he), (size.right e he).mono (by omega)])
  rintro _ ((rfl | rfl) | ⟨i, X, side, hX, rfl⟩)
  · exact ⟨_, b.central u, and_self_iff.2 (a.mono (by omega))⟩
  · exact ⟨_, (b.central u).units_inv_left, and_self_iff.2 ((a.inv size.card_le).mono (by omega))⟩
  · obtain ⟨hX, commute⟩ : Small c X ∧ Commute (b.right u) X := by
      rcases hX with rfl | rfl; exacts [⟨size.left i, b.commute ..⟩, ⟨size.dual i, b.commute_dual ..⟩]
    refine ⟨b.part e' X side, ?_, (part he hX side).mono (by omega), (part he' hX side).mono (by omega)⟩
    rw [Basis.part, Basis.part, mul_assoc, commute.left_comm]
    cases side <;> simp only [cond, sub_mul, mul_sub (b.right u), one_mul, mul_one, ← map_mul, forth]

/-- **Modulo the radical and modulo H, an isomorphism from `e` to `e'` is small.** -/
theorem SizeLE.exists_small_image (size : b.SizeLE n c) (index : IndexLE O.a e H n) (idempotent : IsIdempotentElem e)
    (he : EntriesLE n e.val) (he' : EntriesLE n e'.val) (pair : IsPair O.a e e' u v l) :
    ∃ h ∈ H, ∃ f : Frame ι, b.Lifts (h * u) f.val ∧ Small (quotientBound c) f.val := by
  obtain ⟨U, hU, integral⟩ := b.exists_frame_of_pair pair
  have on_lattice {x} (h : Small (operatorBound c) x) :
      Bounded (c * operatorBound c * c + 2 * c) b.lattice b.lattice x :=
    .mono (by simpa using size.near_lattice.symm.conj h) (Nat.le_add_right ..)
  have := size.le
  have := size.card_le
  have large := b.isLarge idempotent (index.mono (n' := c * operatorBound c * c + 2 * c) (by omega))
  obtain ⟨γ, ⟨h, mem, lifts⟩, small⟩ := Action.IsLarge.exists_small (G := b.lattice) large
    (by omega) (by rw [Fintype.card_prod, Fintype.card_bool]; omega) (size.near_lattice.mono (by omega))
    U (hU ▸ b.central u) (integral := integral) fun x hx => by
      obtain ⟨x', conj, h, h'⟩ := size.small_operators idempotent he he' pair.forth x hx
      rw [← hU] at conj
      rw [mul_assoc _ x, conj, Units.inv_mul_cancel_left]
      exact ⟨on_lattice h, on_lattice h'⟩
  exact ⟨h, mem, γ * U, lifts.mul ⟨0, by rw [hU, pow_zero, mul_one]⟩, small⟩

end Order.Basis
end ShiftConjugacy.Arithmetic
