import Mathlib

/-!
# A three-dimensional pair of pants

We triangulate a 3-sphere with three holes, so that each hole is bounded by a hollow tetrahedron, its *cuff*, and the
cuffs are far apart. Start with the five tetrahedra that bound a 4-simplex, keep two, and pull each of the other three
out into a leg. A leg is a sequence of twelve points, along which a hollow tetrahedron moves one vertex at a time.

Two facts are needed. With suitable signs, the tetrahedra add up to a chain whose boundary is the alternating sum of the
cuffs. And up to a scalar, no other chain has its boundary on the cuffs.
-/

namespace Lueck

variable {k U : Type} [Field k]

/-- The alternating sum of a function on triangles over the faces of a tetrahedron. -/
def flux (c : (Fin 3 → U) → k) (σ : Fin 4 → U) : k := ∑ i : Fin 4, (-1) ^ i.val * c (σ ∘ i.succAbove)

theorem flux_eq (c : (Fin 3 → U) → k) (σ : Fin 4 → U) :
    flux c σ = c ![σ 1, σ 2, σ 3] - c ![σ 0, σ 2, σ 3] + c ![σ 0, σ 1, σ 3] - c ![σ 0, σ 1, σ 2] := by
  have four (a : Fin 4 → k) : ∑ i, (-1) ^ i.val * a i = a 0 - a 1 + a 2 - a 3 := by simp [Fin.sum_univ_four]; ring
  exact .trans (by simp only [flux, FinVec.etaExpand_eq]) (four fun i => c (FinVec.etaExpand (σ ∘ i.succAbove)))

namespace Pants

/-- The points that lie on no cuff. -/
inductive Inner
  | hub (j : Fin 5)
  | leg (i : Fin 3) (j : Fin 4)
  deriving DecidableEq, Fintype

/-- The point `inr (i, j)` is vertex `j` of cuff `i`. -/
abbrev Point : Type := Inner ⊕ Fin 3 × Fin 4

/-- The points along leg `i`: four of the hub, four of its own, and the four of its cuff. -/
def along (i : Fin 3) (n : ℕ) : Point :=
  if n < 4 then .inl (.hub ((i.castAdd 2).succAbove (.ofNat 4 n)))
  else if n < 8 then .inl (.leg i (.ofNat 4 n)) else .inr (i, .ofNat 4 n)

/-- There are two tetrahedra in the hub, and three in each of the eight stages of each leg. -/
abbrev Cell : Type := Fin 2 ⊕ Fin 3 × Fin 8 × Fin 3

/-- A tetrahedron of stage `t` takes the points `t, …, t + 4` of its leg and leaves out one of the middle three. -/
def vertices : Cell → Fin 4 → Point
  | .inl j, l => .inl (.hub ((j.natAdd 3).succAbove l))
  | .inr (i, t, j), l => along i (t + j.succ.castSucc.succAbove l)

/-- A cuff touches only its own leg. -/
theorem eq_of_touches_cuff : ∀ σ l i j, vertices σ l = .inr (i, j) →
    ∀ l', ∃ j', vertices σ l' = .inr (i, j') ∨ vertices σ l' = .inl (.leg i j') := by decide +kernel

/-- The points rise along each leg, with a gap before the cuff. -/
@[simp] def height : Point → ℕ
  | .inl (.hub j) => j + 2
  | .inl (.leg _ j) => j + 7
  | .inr (_, j) => j + 12

theorem strictMono_height : ∀ σ, StrictMono (height ∘ vertices σ) := by
  simp only [Fin.strictMono_iff_lt_succ]
  decide +kernel

/-- The orientations of the tetrahedra. -/
def sign : Cell → k
  | .inl j => (-1) ^ j.val
  | .inr (i, t, j) => -(-1) ^ i.val * ((-1) ^ t.val * (-1) ^ j.val)

/-- The fluxes along a leg telescope. -/
theorem sum_flux_leg (c : (Fin 3 → U) → k) (x : ℕ → U) (n : ℕ) :
    ∑ t : Fin n, ∑ j : Fin 3, (-1) ^ t.val * (-1) ^ j.val * flux c (fun l => x (t + j.succ.castSucc.succAbove l)) =
      flux c (fun l => x l) - (-1) ^ n * flux c fun l => x (n + l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, ih]
    simp [Fin.sum_univ_three, flux_eq, Fin.succAbove, add_assoc]
    ring

/-- **The boundary of the pants** is the alternating sum of the cuffs. -/
theorem sum_flux (c : (Fin 3 → Point) → k) :
    ∑ σ, sign σ * flux c (vertices σ) = ∑ i : Fin 3, (-1) ^ i.val * flux c fun j => .inr (i, j) := by
  have leg (i : Fin 3) : ∑ t, ∑ j, sign (.inr (i, t, j)) * flux c (vertices (.inr (i, t, j))) =
      -(-1) ^ i.val * (flux c (fun l => along i l) - (-1) ^ 8 * flux c fun l => along i (8 + l)) := by
    rw [← sum_flux_leg c (along i) 8]
    simp only [Finset.mul_sum, sign, mul_assoc]
    rfl
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, leg]
  simp [Fin.sum_univ_three, flux_eq, along, vertices, sign, Fin.succAbove]
  ring

/-- Forgets which cuff a point lies on, since two cuffs may be sewn to the same place. -/
def shadow : Point → Inner ⊕ Fin 4 := Sum.map id Prod.snd

theorem isLeft_vertices : ∀ σ, (vertices σ 0).isLeft := by decide +kernel

theorem eq_of_shadow_eq : ∀ σ σ', (∀ l, shadow (vertices σ l) = shadow (vertices σ' l)) → σ = σ' := by decide +kernel

/-- An order in which the tetrahedra can be taken away. -/
def depth : Cell → ℕ
  | .inl j => j
  | .inr (_, t, j) => 2 * t + if j = 1 then 2 else 3

/-- The face by which a tetrahedron is entered. -/
def entrance : Cell → Fin 4
  | .inr (_, _, 0) => 1
  | .inr (_, _, 2) => 2
  | _ => 3

/-- Every tetrahedron but the first has an inner face that it shares only with earlier ones. -/
theorem eq_of_entrance_eq : ∀ σ ≠ .inl 0, ∀ σ', depth σ ≤ depth σ' → ∀ i : Fin 4,
    (∀ l, shadow (vertices σ' (i.succAbove l)) = shadow (vertices σ ((entrance σ).succAbove l))) →
    σ' = σ ∧ i = entrance σ := by
  decide +kernel

theorem isLeft_entrance : ∀ σ, (shadow (vertices σ ((entrance σ).succAbove 0))).isLeft := by decide +kernel

/-- The boundary of the chain `f` lies on the cuffs. -/
def IsRelativeCycle (f : Cell → k) : Prop :=
  ∀ c : (Fin 3 → Inner ⊕ Fin 4) → k, (∀ τ, (τ 0).isRight → c τ = 0) → ∑ σ, f σ * flux c (shadow ∘ vertices σ) = 0

theorem IsRelativeCycle.eq_zero {f : Cell → k} (h : IsRelativeCycle f) (first : f (.inl 0) = 0) (σ : Cell) :
    f σ = 0 := by
  induction σ using (measure depth).wf.induction with | _ σ earlier
  obtain rfl | later := eq_or_ne σ (.inl 0)
  · exact first
  have zero := h (Pi.single ((shadow ∘ vertices σ) ∘ (entrance σ).succAbove) 1) fun τ right =>
    Pi.single_eq_of_ne (by rintro rfl; exact Sum.not_isRight.2 (isLeft_entrance σ) right) _
  simp only [flux, Finset.mul_sum] at zero
  rw [← Fintype.sum_prod_type', Fintype.sum_eq_single (σ, entrance σ)] at zero
  · simpa using zero
  rintro ⟨σ', i⟩ ne
  obtain lt | le := lt_or_ge (depth σ') (depth σ)
  · exact mul_eq_zero_of_left (earlier σ' lt) _
  · refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Pi.single_eq_of_ne (fun e => ne ?_) _))
    exact Prod.ext_iff.2 (eq_of_entrance_eq σ later σ' le i (congrFun e))

/-- **The pants are in one piece:** a chain with its boundary on the cuffs is a multiple of the whole. -/
theorem IsRelativeCycle.eq_mul_sign {f : Cell → k} (h : IsRelativeCycle f) (σ : Cell) : f σ = f (.inl 0) * sign σ := by
  refine sub_eq_zero.1 (eq_zero (f := fun σ => f σ - f (.inl 0) * sign σ) (fun c hc => ?_) (by simp [sign]) σ)
  have whole : ∑ σ, sign σ * flux c (shadow ∘ vertices σ) = 0 :=
    (sum_flux fun τ => c (shadow ∘ τ)).trans <| Finset.sum_eq_zero fun _ _ =>
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (hc _ rfl))
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, h c hc, whole, mul_zero, sub_zero]

end Pants

end Lueck
