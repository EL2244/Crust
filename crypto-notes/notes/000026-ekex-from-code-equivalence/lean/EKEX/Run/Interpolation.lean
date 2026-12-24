import EKEX.Definitions.HalfBatch
import EKEX.Run.Uniform

/-! # Alice's polynomials

A polynomial of degree below `D` takes any values at `D` points. So, as long as fewer than `D` runs prescribe a body, the
body of one more run is uniform, and that run might as well have prescribed it. -/

noncomputable section
namespace EKEX.Run
open Finset Polynomial
variable {p : ℕ} [Modulus p] {V L D : ℕ}

/-- Since 2 is not a square, `Quadratic p` is a field. -/
instance : Fact (∀ r : ZMod p, r ^ 2 ≠ 2 + 0 * r) := ⟨fun r h => Modulus.two_not_square ⟨r, by linear_combination -h⟩⟩

omit [Modulus p] in
theorem evaluationPoint_injective (hV : V ≤ p * p) : Function.Injective fun i : Fin V => evaluationPoint p i := by
  intro i j h
  have small (i : Fin V) : i / p % p = i / p := Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (i.2.trans_le hV))
  simp only [evaluationPoint, QuadraticAlgebra.mk.injEq, ZMod.natCast_eq_natCast_iff', Nat.mod_mod, small] at h
  exact Fin.ext (Nat.ext_div_mod h.2 h.1)

theorem onPolynomial_linear {f g : Fin V → ZMod p × ZMod p} (a : ZMod p) (hf : OnPolynomial D f) (hg : OnPolynomial D g) :
    OnPolynomial D fun i => a • f i + g i := by
  obtain ⟨P, lowP, hP⟩ := hf
  obtain ⟨Q, lowQ, hQ⟩ := hg
  exact ⟨a • P + Q, (degree_add_le ..).trans_lt (max_lt ((degree_smul_le ..).trans_lt lowP) lowQ), fun i => by ext <;> simp [hP, hQ]⟩

theorem exists_onPolynomial (hV : V ≤ p * p) {s : Finset (Fin V)} (hs : #s ≤ D) (y : Fin V → ZMod p × ZMod p) :
    ∃ f, OnPolynomial D f ∧ ∀ i ∈ s, f i = y i := by
  have distinct := (evaluationPoint_injective hV).injOn (s := s)
  let P := Lagrange.interpolate s (fun i => evaluationPoint p i) fun i => ⟨(y i).1, (y i).2⟩
  refine ⟨fun i => QuadraticAlgebra.equivProd 2 0 (P.eval (evaluationPoint p i)), ⟨P, ?_, fun _ => rfl⟩, fun i hi => ?_⟩
  · exact (Lagrange.degree_interpolate_lt _ distinct).trans_le (mod_cast hs)
  · exact congrArg (QuadraticAlgebra.equivProd 2 0) (Lagrange.eval_interpolate_at_node _ distinct hi)

/-- The condition on the bodies in `interpolate`. -/
def Fits (D : ℕ) (prescribed : Fin V → Option (Fin L → ZMod p × ZMod p)) (body : Fin V → Fin L → ZMod p × ZMod p) : Prop :=
  (∀ k, OnPolynomial D fun i => body i k) ∧ ∀ i β, prescribed i = some β → body i = β

theorem interpolate_eq (prescribed : Fin V → Option (Fin L → ZMod p × ZMod p)) :
    interpolate D prescribed = uniformOn (Fits D prescribed) := rfl

/-- The body of a run on its own: the one that it prescribes, or else a uniform one. -/
def ownBody : Option (Fin L → ZMod p × ZMod p) → Law (Fin L → ZMod p × ZMod p)
  | none => unif _
  | some β => .pure β

/-- If the other runs leave room, run `i` may draw its body first and then prescribe it. -/
theorem ex_interpolate (hV : V ≤ p * p) (prescribed : Fin V → Option (Fin L → ZMod p × ZMod p)) (i : Fin V)
    (room : #{j | j ≠ i ∧ (prescribed j).isSome} < D) (φ : (Fin L → ZMod p × ZMod p) → (Fin V → Fin L → ZMod p × ZMod p) → ℝ) :
    ((interpolate D prescribed).ex fun body => φ (body i) body) =
      (ownBody (prescribed i)).ex fun β => (interpolate D (Function.update prescribed i (some β))).ex (φ β) := by
  have any (y : Fin V → Fin L → ZMod p × ZMod p) : ∃ body : Fin V → Fin L → ZMod p × ZMod p,
      (∀ k, OnPolynomial D fun j => body j k) ∧ ∀ j, j = i ∨ (prescribed j).isSome → body j = y j := by
    choose f on agree using fun k => exists_onPolynomial hV ((card_insert_le i _).trans room) fun j => y j k
    exact ⟨fun j k => f k j, on, fun j hj => funext fun k => agree k j (by simp; tauto)⟩
  have fits (β) : ∃ body, Fits D (Function.update prescribed i (some β)) body := by
    obtain ⟨body, on, agree⟩ := any fun j => (Function.update prescribed i (some β) j).getD 0
    refine ⟨body, on, fun j γ h => ?_⟩
    rw [agree j (or_iff_not_imp_left.2 fun ne => by rw [Function.update_of_ne ne] at h; simp [h]), h]; rfl
  have drawn (β) : ((interpolate D (Function.update prescribed i (some β))).ex fun body => φ (body i) body) =
      (interpolate D (Function.update prescribed i (some β))).ex (φ β) :=
    Law.ex_congr_support _ fun body h => by rw [((mem_support_uniformOn (fits β)).1 h).2 i β (by simp)]
  cases own : prescribed i with
  | some β => rw [ownBody, Law.ex_pure, ← drawn, ← own, Function.update_eq_self]
  | none =>
    have fiber (β body) : Fits D prescribed body ∧ body i = β ↔ Fits D (Function.update prescribed i (some β)) body := by
      simp only [Fits, and_assoc, Function.forall_update_iff prescribed fun j o => ∀ γ, o = some γ → body j = γ]
      refine and_congr_right' ⟨fun h => ⟨fun _ e => h.2.trans (Option.some.inj e), fun j _ => h.1 j⟩,
        fun h => ⟨fun j γ e => h.2 j (by rintro rfl; simp [own] at e) γ e, h.1 _ rfl⟩⟩
    have some : ∃ body, Fits D prescribed body := (fits 0).imp fun _ h => ((fiber _ _).2 h).1
    have marginal : ((uniformOn (Fits D prescribed)).map fun body => body i) = unif _ := by
      refine Law.eq_unif_of_mass_eq fun β γ => ?_
      obtain ⟨δ, on, agree⟩ := any (Pi.single i (β - γ))
      have shift (a : ZMod p) (body) (h : Fits D prescribed body) : Fits D prescribed (a • δ + body) :=
        ⟨fun k => onPolynomial_linear a (on k) (h.1 k), fun j γ e => by
          have ne : j ≠ i := by rintro rfl; simp [own] at e
          simp [agree j (.inr (by simp [e])), ne, h.2 j γ e]⟩
      have invariant : ((uniformOn (Fits D prescribed)).map fun body => δ + body) = uniformOn (Fits D prescribed) :=
        uniformOn_map some (fun body => ⟨fun h => ⟨_, shift (-1) _ h, by simp⟩, by
          rintro ⟨b, h, rfl⟩; simpa using shift 1 _ h⟩) fun _ _ _ _ => add_left_cancel
      conv_lhs => rw [← invariant]
      rw [Law.map_map, Law.mass_map, Law.mass_map]
      refine Law.pr_congr _ fun body => ?_
      rw [Pi.add_apply, agree i (.inl rfl), Pi.single_eq_same, sub_add, sub_eq_self, sub_eq_zero, eq_comm]
    rw [interpolate_eq, uniformOn_fibers some fun body => body i, marginal]
    rw [Law.ex_bind, ownBody]
    exact Law.ex_congr _ fun β => by rw [← drawn, interpolate_eq, ← uniformOn_congr (fiber β)]

end EKEX.Run
