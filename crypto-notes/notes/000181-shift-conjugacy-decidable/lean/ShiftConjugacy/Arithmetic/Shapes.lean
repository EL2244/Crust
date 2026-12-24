import ShiftConjugacy.Arithmetic.Reduced
/-!
# Shapes

Seen from a reduced frame, a lattice with its operators has one of a bounded number of shapes. Two frames of the same
shape differ by an isomorphism of modules.
-/
namespace ShiftConjugacy.Arithmetic
open Matrix Finset
open scoped Nat
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {α : I → Matrix ι ι ℚ} {G G' : NormedLattice ι}
  {f f' : Frame ι}

/-- The finitely many values of `shape`. -/
abbrev Shape (ι I : Type) (n : ℕ) := (I → ι → ι → ZMod (2 * (n ! * n) + 1)) × ((ι → Fin (n ! * n !)) → Bool)

open Classical in
/-- The numerators of the entries of the operators, and the points of the lattice in a box. -/
noncomputable def shape (n : ℕ) (α : I → Matrix ι ι ℚ) (G : NormedLattice ι) (f : Frame ι) : Shape ι I n :=
  (fun i j k => (⌊n ! * (f.val * α i * f⁻¹.val) j k⌋ : ℤ),
    fun w => (fun j => (w j : ℕ) / (n ! : ℚ)) ᵥ* f.val ∈ G.points)

/-- A small matrix is determined by the residues of its numerators. -/
theorem Small.eq_of_numerators {X Y : Matrix ι ι ℚ} (hX : Small n X) (hY : Small n Y)
    (same : ∀ j k, ((⌊n ! * X j k⌋ : ℤ) : ZMod (2 * (n ! * n) + 1)) = (⌊n ! * Y j k⌋ : ℤ)) : X = Y := by
  ext j k
  obtain ⟨Z, le, e⟩ := hX.exists_int
  obtain ⟨Z', le', e'⟩ := hY.exists_int
  replace e : Z j k = n ! * X j k := congrFun₂ e j k
  replace e' : Z' j k = n ! * Y j k := congrFun₂ e' j k
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (same j k)
  rw [← e, ← e', Int.floor_intCast, Int.floor_intCast] at dvd
  have zero := Int.eq_zero_of_abs_lt_dvd dvd ((abs_sub _ _).trans_lt (by have := le j k; have := le' j k; omega))
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero) (by rw [← e, ← e', sub_eq_zero.1 zero])

/-- A fraction with the denominator N is a multiple of N plus one of N² remainders. -/
theorem exists_remainder {N : ℕ} {x : ℚ} (hN : 0 < N) (h : N * x ∈ ints) :
    ∃ (q : ℤ) (w : Fin (N * N)), x = N * q + (w : ℕ) / (N : ℚ) := by
  obtain ⟨z, hz⟩ := mem_ints.1 h
  have pos : (0 : ℤ) < (N * N : ℕ) := Nat.cast_pos.2 (Nat.mul_pos hN hN)
  obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z pos.ne')
  obtain ⟨q, e⟩ : ∃ q, (N * N : ℕ) * q + w = z := ⟨_, hw ▸ Int.mul_ediv_add_emod z _⟩
  refine ⟨q, ⟨w, Nat.cast_lt.1 (hw ▸ Int.emod_lt_of_pos z pos)⟩, ?_⟩
  have ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [← e] at hz; push_cast at hz
  exact mul_left_cancel₀ ne (by rw [← hz]; field_simp)

/-- If the shapes agree, the change of frame respects the operators. -/
theorem commute_of_shape_eq (h : Reduced n α G f) (h' : Reduced n α G' f') (same : shape n α G f = shape n α G' f')
    (i : I) : Commute (α i) (f⁻¹ * f').val := by
  have e := (h.small i).eq_of_numerators (h'.small i) (congrFun₂ (congrFun (Prod.mk.inj same).1 i))
  simpa only [Commute, SemiconjBy, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using
    congrArg (f⁻¹.val * · * f'.val) e

/-- It also takes points to points. In either frame the multiples of n! are points, and every point is such a multiple
plus a point in the box. -/
theorem mem_of_shape_eq (h : Reduced n α G f) (h' : Reduced n α G' f') (same : shape n α G f = shape n α G' f')
    (v : ι → ℚ) (hv : v ∈ G.points) : v ᵥ* (f⁻¹ * f').val ∈ G'.points := by
  obtain ⟨s, near⟩ := h.near
  obtain ⟨s', near'⟩ := h'.near
  choose q w e using fun j => exists_remainder (x := (v ᵥ* f⁻¹.val) j) n.factorial_pos (near.back.mem v hv j)
  have split (g : Matrix ι ι ℚ) :
      v ᵥ* (f⁻¹.val * g) = (n ! : ℚ) • ((fun j => (q j : ℚ)) ᵥ* g) + (fun j => (w j : ℕ) / (n ! : ℚ)) ᵥ* g := by
    rw [← smul_vecMul, ← add_vecMul, ← vecMul_vecMul]; exact congrArg (· ᵥ* g) (funext e)
  rw [← vecMul_one v, ← f.inv_mul, split,
    G.points.add_mem_cancel_left (near.forth.mem _ fun _ => intCast_mem _ _)] at hv
  rw [Units.val_mul, split]
  exact add_mem (near'.forth.mem _ fun _ => intCast_mem _ _)
    ((decide_eq_decide.1 (congrFun (Prod.mk.inj same).2 w)).1 hv)

def shapeBound (n : ℕ) : ℕ := (((2 * (n ! * n) + 1) ^ n) ^ n) ^ n * 2 ^ (n ! * n !) ^ n

/-- Among enough shapes, `t + 1` are equal. -/
theorem exists_equal_shapes [Fintype I] (hι : Fintype.card ι ≤ n) (hI : Fintype.card I ≤ n) {t : ℕ}
    (x : Fin (shapeBound n * t + 1) → Shape ι I n) : ∃ e : Fin (t + 1) ↪ _, ∀ i j, x (e i) = x (e j) := by
  classical
  have count : Fintype.card (Shape ι I n) ≤ shapeBound n := by
    have := Nat.mul_pos n.factorial_pos n.factorial_pos
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_bool, shapeBound,
      ← pow_mul]
    gcongr <;> omega
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card x (n := t) (by grw [count]; simp)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (t + 1)) (β := {i // x i = y})
    (by rwa [Fintype.card_fin, Fintype.card_subtype])
  exact ⟨e.trans (.subtype _), fun i j => (e i).2.trans (e j).2.symm⟩

end ShiftConjugacy.Arithmetic
