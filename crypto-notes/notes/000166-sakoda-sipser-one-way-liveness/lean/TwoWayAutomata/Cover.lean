import TwoWayAutomata.Elementary
import TwoWayAutomata.LinearRelation

/-!
# Linear covers (Sections 3.4, 4.2 and 5.1)

The two ways of moving an edge without increasing its loss: permuting the lanes (Lemma 4.3), and ignoring some of them
(Lemma 5.2).
-/

namespace TwoWayAutomata

open BoolMatrix LinearRelation

/-- **Definition 3.4.** We give the homomorphism `φ : S → B_H` by its graph: `Lifts x A` says that `x ∈ S` and
`φ x = A`. By the last condition, `x` determines `A`. -/
structure LinearCover (F V H : Type) [Field F] [AddCommGroup V] [Module F V] where
  Lifts : LinearRelation F V → BoolMatrix H → Prop
  lifts_mul {x y A B} : Lifts x A → Lifts y B → Lifts (x * y) (A * B)
  exists_lift {A} : A ∈ elementary H → ∃ x, Lifts x A
  reverses {x y A B} : Lifts x A → Lifts y B → x ≤ y → B ⊆ A

namespace LinearCover

variable {F V H : Type} [Field F] [AddCommGroup V] [Module F V] {C : LinearCover F V H}
  {a e q q' x y : LinearRelation F V} {A B Q Q' : BoolMatrix H}

theorem Lifts.unique (hA : C.Lifts x A) (hB : C.Lifts x B) : A = B :=
  (C.reverses hB hA le_rfl).antisymm (C.reverses hA hB le_rfl)

theorem Lifts.mul (hx : C.Lifts x A) (hy : C.Lifts y B) : C.Lifts (x * y) (A * B) := C.lifts_mul hx hy

theorem Lifts.pow_mul (hx : C.Lifts x A) (hy : C.Lifts y B) : ∀ m : ℕ, C.Lifts (x ^ m * y) (A ^ m * B)
  | 0 => by simpa using hy
  | m + 1 => by simpa only [pow_succ', mul_assoc] using hx.mul (hx.pow_mul hy m)

variable (C) in
/-- `e` is an idempotent lift of `A`. -/
structure IdempotentLift (e : LinearRelation F V) (A : BoolMatrix H) : Prop where
  idempotent : IsIdempotentElem e
  lifts : C.Lifts e A

theorem IdempotentLift.sandwich (hq : C.IdempotentLift q Q) (hx : C.Lifts x A) : C.Lifts (q * x * q) (Q * A * Q) :=
  (hq.lifts.mul hx).mul hq.lifts

variable [Finite V]

/-- If `x` is a lift of an idempotent matrix, then so is `x^ω`. -/
theorem Lifts.omega (hx : C.Lifts x A) (hA : IsIdempotentElem A) : C.IdempotentLift x^ω A :=
  have pow (m : ℕ) : C.Lifts (x ^ (m + 1)) A := by simpa only [← pow_succ, hA.pow_succ_eq] using hx.pow_mul hx m
  ⟨idempotent_omega x, pow _⟩

/-! ## Permuting the lanes -/

variable (C) in
/-- `e` is an idempotent lift of `I` with minimal fixed space. -/
structure MinimalLift (e : LinearRelation F V) : Prop extends C.IdempotentLift e 1 where
  minimal : ∀ e', C.IdempotentLift e' 1 → fix e' ≤ fix e → fix e' = fix e

theorem IdempotentLift.exists_minimal (he : C.IdempotentLift e 1) : ∃ e', C.MinimalLift e' ∧ fix e' ≤ fix e := by
  obtain ⟨e', ⟨he', le⟩, least⟩ :=
    exists_minimalFor_of_wellFoundedLT (fun x => C.IdempotentLift x 1 ∧ fix x ≤ fix e) fix ⟨e, he, le_rfl⟩
  exact ⟨e', ⟨he', fun x hx h => h.antisymm (least ⟨hx, h.trans le⟩ h)⟩, le⟩

/-- **Lemma 4.3.** At a lift of `I` with minimal fixed space, permuting the lanes does not increase the loss. -/
theorem MinimalLift.exists_conj (he : C.MinimalLift e) (ha : C.Lifts a A) (G : Equiv.Perm H) :
    ∃ b, C.Lifts b (perm G⁻¹ * A * perm G) ∧ loss e b ≤ loss e a := by
  obtain ⟨g₀, hg₀⟩ := C.exists_lift (perm_mem G)
  obtain ⟨y₀, hy₀⟩ := C.exists_lift (perm_mem G⁻¹)
  have inverse : perm G⁻¹ * perm G = 1 := by rw [← perm_mul, mul_inv_cancel, perm_one]
  let g := e * g₀ * e
  let y := e * y₀ * e
  have hg : C.Lifts g (perm G) := by simpa using he.sandwich hg₀
  have hy : C.Lifts y (perm G⁻¹) := by simpa using he.sandwich hy₀
  -- A lift `g'` of the inverse, such that `g' g` is idempotent.
  obtain ⟨m, hm⟩ := exists_idempotent_pow (y * g)
  let g' := (y * g) ^ m * y
  have hg' : C.Lifts g' (perm G⁻¹) := by simpa [inverse] using (hy.mul hg).pow_mul hy m
  have g'g : g' * g = (y * g) ^ (m + 1) := (mul_assoc _ y g).trans (pow_succ _ m).symm
  -- By minimality, permuting and undoing loses nothing.
  have same : fix (g' * g) = fix e := by
    refine he.minimal _ ⟨g'g ▸ hm, inverse ▸ hg'.mul hg⟩ ?_
    rw [g'g]
    simpa only [g, y, mul_assoc] using fix_sandwich_pow_le he.idempotent (y₀ * e * e * g₀) m
  have below : fix (g * g') ≤ fix e := by
    simpa only [g', g, y, mul_assoc] using fix_sandwich_le he.idempotent (g₀ * e * (y * g) ^ m * e * y₀)
  refine ⟨g' * a * g, (hg'.mul ha).mul hg, ?_⟩
  calc loss e (g' * a * g) ≤ loss (g' * g) (g' * a * g) := codim_mono_left same.ge
    _ ≤ loss (g * g') a := loss_conj_le g' a g
    _ ≤ loss e a := codim_mono_left below

/-- If one edge has loss `c`, then at a suitable lift of `I` every edge can be made with loss at most `c`. -/
theorem IdempotentLift.exists_all_edges {u₀ v₀ : H} (he : C.IdempotentLift e 1) (h₀ : u₀ ≠ v₀)
    (ha : C.Lifts a (addEdge u₀ v₀)) :
    ∃ e', C.IdempotentLift e' 1 ∧ ∀ u v, u ≠ v → ∃ b, C.Lifts b (addEdge u v) ∧ loss e' b ≤ loss e a := by
  obtain ⟨e', he', le⟩ := he.exists_minimal
  refine ⟨e', he'.toIdempotentLift, fun u v huv => ?_⟩
  obtain ⟨G, hG⟩ := exists_conj_addEdge h₀ huv
  obtain ⟨b, hb, hloss⟩ := he'.exists_conj ha G
  exact ⟨b, hG ▸ hb, hloss.trans (codim_mono_left le)⟩

/-! ## Passing to fewer lanes

Here `Q` is an idempotent matrix that is the identity on a set `S` of lanes. A matrix `A` on those lanes is represented
by `Q A Q`. -/

variable [Finite H] {S : Set H}

variable (C) in
/-- The cover for the lanes in `S`, in which the lifts of `A` are the lifts of `Q A Q`. -/
def restrict (hmem : Q ∈ elementary H) (hQ : IsIdempotentElem Q) (hS : Q.restrict S = 1) : LinearCover F V S where
  Lifts x A := C.Lifts x (Q * A.extend * Q)
  lifts_mul hx hy := sandwich_mul_sandwich hQ hS _ _ ▸ hx.mul hy
  exists_lift hA := C.exists_lift (mul_mem (mul_mem hmem (extend_mem hA)) hmem)
  reverses {x y A B} hx hy hxy := by
    have : (Q * B.extend * Q).restrict S ⊆ (Q * A.extend * Q).restrict S := fun _ h => C.reverses hx hy hxy h
    simpa only [restrict_mul_extend_mul, hS, one_mul, mul_one] using this

/-- **Lemma 5.2.** In a step from `Q` to `Q'`, where `Q` is the identity on `S`, the other lanes may be ignored with no
increase in the loss. -/
theorem IdempotentLift.exists_restriction (hq : C.IdempotentLift q Q) (hq' : C.Lifts q' Q') (hmem : Q ∈ elementary H)
    (hS : Q.restrict S = 1) (hQ' : Q * Q' * Q = Q') :
    ∃ (C' : LinearCover F V S) (f b : LinearRelation F V),
      C'.IdempotentLift f 1 ∧ C'.Lifts b (Q'.restrict S) ∧ loss f b ≤ loss q q' := by
  have square : C.Lifts q (Q * Q) := hq.idempotent.eq ▸ hq.lifts.mul hq.lifts
  have hQ : IsIdempotentElem Q := square.unique hq.lifts
  let C' := C.restrict hmem hQ hS
  obtain ⟨x, hx⟩ := C.exists_lift (extend_mem (one_mem (elementary S)))
  let f := (q * x * q)^ω
  have hf : C'.IdempotentLift f 1 := Lifts.omega (C := C') (hq.sandwich hx) .one
  refine ⟨C', f, f * q' * f, hf, ?_, ?_⟩
  · have := C.lifts_mul (C.lifts_mul hf.lifts hq') hf.lifts
    rwa [sandwich_mul_mul_sandwich, hQ', one_mul, mul_one] at this
  · calc loss f (f * q' * f) ≤ loss f q' := codim_anti_right fun _ ⟨hf, hq'⟩ => mem_fix_mul (mem_fix_mul hf hq') hf
      _ ≤ loss q q' := codim_mono_left (fix_sandwich_omega_le hq.idempotent x)

end TwoWayAutomata.LinearCover
