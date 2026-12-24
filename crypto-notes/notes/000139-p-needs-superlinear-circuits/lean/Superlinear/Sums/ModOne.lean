import Superlinear.Indicator

/-! # Splitting a function into pieces, approximately and modulo 1 (Section 7.1 and Definition 10.6)

The pieces of a halved sum add up to the original only modulo 1 and with a small error. This is enough for the
diagonalization, which produces a difference of 1/2, and it allows halving to drop terms that are huge integers. -/

noncomputable section
namespace Superlinear
open Finset

/-- Modulo 1, that is, on the circle ℝ / ℤ, the numbers `u` and `v` are within `ε` of each other. -/
def NearModOne (ε u v : ℝ) : Prop := dist (u : UnitAddCircle) (v : UnitAddCircle) ≤ ε

namespace NearModOne
variable {ε ε' u v w u' v' : ℝ}

theorem of_abs (h : |u - v| ≤ ε) : NearModOne ε u v := by
  rw [NearModOne, dist_eq_norm, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm.trans h

theorem of_eq (h : u = v) : NearModOne 0 u v := of_abs (by simp [h])

theorem intCast (y z : ℤ) : NearModOne 0 y z := by
  have zero (n : ℤ) : ((n : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨n, by simp⟩
  rw [NearModOne, zero, zero, dist_self]

theorem mono (h : NearModOne ε u v) (le : ε ≤ ε') : NearModOne ε' u v := le_trans h le

theorem add (h : NearModOne ε u v) (h' : NearModOne ε' u' v') : NearModOne (ε + ε') (u + u') (v + v') := by
  rw [NearModOne, AddCircle.coe_add, AddCircle.coe_add]
  exact (dist_add_add_le (u : UnitAddCircle) u' v v').trans (add_le_add h h')

theorem trans (h : NearModOne ε u v) (h' : NearModOne ε' v w) : NearModOne (ε + ε') u w :=
  (dist_triangle _ _ _).trans (add_le_add h h')

/-- Both sides may be multiplied by an integer, which magnifies the error. -/
theorem mul {n : ℕ} {c : ℝ} (h : NearModOne ε u v) (hc : HasHeight n c) :
    NearModOne (2 ^ n * ε) (c * u) (c * v) := by
  obtain ⟨⟨c, rfl⟩, bound⟩ := hc
  rw [NearModOne, dist_eq_norm] at h ⊢
  simp only [← zsmul_eq_mul, AddCircle.coe_zsmul, ← smul_sub]
  exact (norm_zsmul_le _ _).trans (mul_le_mul bound h (norm_nonneg _) (by positivity))

theorem sum {ι : Type} [Fintype ι] {u v : ι → ℝ} (h : ∀ i, NearModOne ε (u i) (v i)) :
    NearModOne (Fintype.card ι * ε) (∑ i, u i) (∑ i, v i) := by
  simpa [NearModOne] using dist_sum_sum_le_of_le univ fun i _ => h i

end NearModOne

/-- 1/2 is not within 1/4 of an integer. -/
theorem not_nearModOne_half_add (u : ℝ) : ¬NearModOne (1 / 4) (1 / 2 + u) u := by
  rw [NearModOne, AddCircle.coe_add, dist_add_self_left, AddCircle.norm_half_period_eq]
  norm_num

/-- On the inputs with the property `P`, the function `F` is a sum of at most `m` functions of the kind `Piece`,
modulo 1 and up to an error of `ε`. -/
def Splits {X : Type} (Piece : (X → ℝ) → Prop) (m : ℕ) (ε : ℝ) (P : X → Prop) (F : X → ℝ) : Prop :=
  ∃ pieces : List (X → ℝ), pieces.length ≤ m ∧ (∀ S ∈ pieces, Piece S) ∧
    ∀ x, P x → NearModOne ε (F x) (pieces.sum x)

namespace Splits
variable {X X' : Type} {Piece : (X → ℝ) → Prop} {m m' : ℕ} {ε ε' : ℝ} {P : X → Prop} {F : X → ℝ}

theorem single {S : X → ℝ} (piece : Piece S) (near : ∀ x, P x → NearModOne ε (F x) (S x)) : Splits Piece 1 ε P F :=
  ⟨[S], le_rfl, by simpa using piece, by simpa using near⟩

/-- An additive operation `T` is applied to every piece. It has to turn pieces into pieces, and anything that is near
`F` into something that is near `F'`. -/
theorem map {Piece' : (X' → ℝ) → Prop} {P' : X' → Prop} {F' : X' → ℝ} (h : Splits Piece m ε P F)
    (T : (X → ℝ) → X' → ℝ) (additive : ∀ S S' x, T (S + S') x = T S x + T S' x) (le : m ≤ m')
    (closed : ∀ S, Piece S → Piece' (T S))
    (near : ∀ S : X → ℝ, (∀ x, P x → NearModOne ε (F x) (S x)) → ∀ x, P' x → NearModOne ε' (F' x) (T S x)) :
    Splits Piece' m' ε' P' F' := by
  obtain ⟨pieces, few, kind, value⟩ := h
  have total : T pieces.sum = (pieces.map T).sum :=
    map_list_sum (AddMonoidHom.mk' T fun S S' => funext (additive S S')) pieces
  exact ⟨pieces.map T, by simpa using few.trans le, List.forall_mem_map.2 fun S hS => closed S (kind S hS),
    total ▸ near _ value⟩

/-- A sum has the pieces of both terms. -/
theorem add {F' : X → ℝ} (h : Splits Piece m ε P F) (h' : Splits Piece m' ε' P F') :
    Splits Piece (m + m') (ε + ε') P fun x => F x + F' x := by
  obtain ⟨l, few, kind, value⟩ := h
  obtain ⟨l', few', kind', value'⟩ := h'
  refine ⟨l ++ l', by simp; omega, fun S hS => (List.mem_append.1 hS).elim (kind S) (kind' S), fun x hx => ?_⟩
  rw [List.sum_append]
  exact (value x hx).add (value' x hx)

theorem mono {Piece' : (X → ℝ) → Prop} (h : Splits Piece m ε P F) (kind : ∀ S, Piece S → Piece' S) (hm : m ≤ m')
    (hε : ε ≤ ε') : Splits Piece' m' ε' P F :=
  h.map id (fun _ _ _ => rfl) hm kind fun _ near x hx => (near x hx).mono hε

/-- Every piece is split again. -/
theorem bind {Piece' : (X → ℝ) → Prop} (h : Splits Piece m ε P F) (ε0 : 0 ≤ ε')
    (again : ∀ S, Piece S → Splits Piece' m' ε' P S) : Splits Piece' (m * m') (ε + m * ε') P F := by
  obtain ⟨pieces, few, kind, value⟩ := h
  have total : Splits Piece' (pieces.length * m') (pieces.length * ε') P pieces.sum := by
    clear few value
    induction pieces with
    | nil => exact ⟨[], by simp, by simp, fun _ _ => .of_abs (by simp)⟩
    | cons S l ih =>
      exact ((again S (kind S (by simp))).add (ih fun S hS => kind S (by simp [hS]))).mono (fun _ h => h)
        (le_of_eq (by rw [List.length_cons]; ring)) (le_of_eq (by rw [List.length_cons]; push_cast; ring))
  exact total.map id (fun _ _ _ => rfl) (by gcongr) (fun _ h => h) fun S near x hx =>
    ((value x hx).trans (near x hx)).mono (by gcongr)

end Splits
end Superlinear
