import PlantedClique.TensorPca.OneRun.Sizes
import PlantedClique.TensorPca.Turns
import PlantedClique.Gaussians.SignOfCoordinate

/-!
# One node of a null run

In a null run, Alice sends pure noise in place of her first message `Y`. Bob reads only the vector `ξ = Y ψ`, which is
then standard Gaussian whatever his tensor `ψ` is. So `ξ`, the two directions and all later messages have a law that
depends on neither signal. We call them the core of the node.
-/

noncomputable section

namespace PlantedClique.Pca

open Finset Matrix MeasureTheory

variable {Ω C : Type} [MeasurableSpace Ω] [Fintype C] {k n t : ℕ} {s : ℝ}

/-- A matrix of the shape of Bob's reply. -/
abbrev Wide (n t : ℕ) : Type := Matrix (Fin (n ^ t)) (Fin (n ^ (t + 1))) ℝ

/-- The directions and the messages at a node, without the part of Alice's first message that Bob does not read. -/
structure Core (n t : ℕ) where
  /-- The part `Y ψ` that he does read. -/
  ξ : Vec n (t + 1)
  /-- Bob's direction. -/
  d : Vec n t
  /-- His reply. Its polar factor is the paper's `F`. -/
  X : Wide n t
  /-- Alice's direction. -/
  c : Vec n (t + 1)
  /-- The messages of the turns. -/
  bases : Bases n t

namespace Core

instance : MeasurableSpace (Core n t) := .comap (fun ω => (ω.ξ, ω.d, ω.X, ω.c, ω.bases)) inferInstance

private theorem fields : Measurable fun ω : Core n t => (ω.ξ, ω.d, ω.X, ω.c, ω.bases) := comap_measurable _

@[fun_prop] theorem measurable_ξ : Measurable fun ω : Core n t => ω.ξ := fields.fst
@[fun_prop] theorem measurable_d : Measurable fun ω : Core n t => ω.d := fields.snd.fst
@[fun_prop] theorem measurable_X : Measurable fun ω : Core n t => ω.X := fields.snd.snd.fst
@[fun_prop] theorem measurable_c : Measurable fun ω : Core n t => ω.c := fields.snd.snd.snd.fst
@[fun_prop] theorem measurable_bases : Measurable fun ω : Core n t => ω.bases := fields.snd.snd.snd.snd

@[fun_prop] theorem measurable_mk {ξ c : Ω → Vec n (t + 1)} {d : Ω → Vec n t} {X : Ω → Wide n t} {Us : Ω → Bases n t}
    (hξ : Measurable ξ) (hd : Measurable d) (hX : Measurable X) (hc : Measurable c) (hU : Measurable Us) :
    Measurable fun ω => mk (ξ ω) (d ω) (X ω) (c ω) (Us ω) :=
  measurable_comap_iff.2 (hξ.prodMk (hd.prodMk (hX.prodMk (hc.prodMk hU))))

variable (ω : Core n t)

/-- All announced subspaces, beginning with the row space of Bob's reply. Their last line is the paper's `e`. -/
def subspaces : Bases n (t + 1) := .cons (polar ω.X)ᵀ ω.bases

/-- Alice's last number. -/
def α : ℝ := (polar ω.X *ᵥ ω.c) ⬝ᵥ ω.bases.line

/-- Bob's last number. -/
def β : ℝ := ω.d ⬝ᵥ ω.bases.line

/-- The outcome in which Alice's first message is `ξ` along `ψ`, and is `Z` in all other directions. -/
def outcome (ψ : C → ℝ) (Z : Matrix (Fin (n ^ (t + 1))) C ℝ) : Outcome n t C :=
  ⟨Z + vecMulVec (ω.ξ - Z *ᵥ ψ) ψ, ω.X, ω.bases, ω.α, ω.β⟩

/-- The directions are unit vectors and the bases are orthonormal, as they are with probability 1. -/
@[mk_iff] structure Regular : Prop where
  alice : l2Norm ω.c = 1
  bob : l2Norm ω.d = 1
  orthonormal : ω.subspaces.Orthonormal

@[fun_prop] theorem measurable_subspaces : Measurable (subspaces : Core n t → _) := by unfold subspaces; fun_prop
@[fun_prop] theorem measurable_α : Measurable (α : Core n t → _) := by unfold α; fun_prop
@[fun_prop] theorem measurable_β : Measurable (β : Core n t → _) := by unfold β; fun_prop

@[fun_prop] theorem measurable_regular : Measurable fun ω : Core n t => ω.Regular := by
  simp only [regular_iff]; fun_prop

@[fun_prop] theorem measurable_outcome {ω : Ω → Core n t} {ψ : Ω → C → ℝ} {Z : Ω → Matrix (Fin (n ^ (t + 1))) C ℝ}
    (hω : Measurable ω) (hψ : Measurable ψ) (hZ : Measurable Z) : Measurable fun a => (ω a).outcome (ψ a) (Z a) := by
  unfold outcome; fun_prop

/-- Alice's last number is `⟨c, e⟩`. -/
theorem α_eq : ω.α = ω.c ⬝ᵥ ω.subspaces.line := adjoint_dotProduct (polar ω.X)ᵀ _ _

variable {ω}

theorem Regular.abs_α_le (h : ω.Regular) : |ω.α| ≤ 1 := by
  simpa only [α_eq, h.alice, h.orthonormal.l2Norm_line, mul_one] using abs_dotProduct_le ω.c ω.subspaces.line

theorem Regular.abs_β_le (h : ω.Regular) : |ω.β| ≤ 1 := by
  simpa only [β, h.bob, Bases.Orthonormal.l2Norm_line (Us := ω.bases) h.orthonormal.2, mul_one] using
    abs_dotProduct_le ω.d ω.bases.line

end Core

/-! ## The law of the core -/

/-- Bob reads noise `ξ`, draws his direction `d`, and replies with `X` at the strength `s`. -/
def reply (n t : ℕ) (s : ℝ) : Random (Vec n (t + 1) × Vec n t × Wide n t) :=
  (gaussian _).bind fun ξ => (sphere _).bind fun d => (withNoise (s • vecMulVec d ξ)).map fun X => (ξ, d, X)

/-- Alice draws her direction `c` and shortens it by `F`, and the parties take their turns. -/
def talk (F : Wide n t) (d : Vec n t) : Random (Bases n t × Vec n (t + 1)) :=
  (sphere _).bind fun c => (turns (F *ᵥ c) d).map fun Us => (Us, c)

@[fun_prop] theorem measurable_talk {F : Ω → Wide n t} {d : Ω → Vec n t} (hF : Measurable F) (hd : Measurable d) :
    Measurable fun ω => talk (F ω) (d ω) := by
  unfold talk; fun_prop

theorem talk_map_direction (F : Wide n t) (d : Vec n t) : (talk F d).map Prod.snd = sphere _ := by
  rw [talk]
  flatten
  simp

/-- The core of a node in a null run. Alice has not yet used her direction when Bob replies, so she may draw it then. -/
def core (n t : ℕ) (s : ℝ) : Random (Core n t) :=
  (reply n t s).bind fun (ξ, d, X) => (talk (polar X) d).map fun (Us, c) => ⟨ξ, d, X, c, Us⟩

/-- The squared length of `ξ` is `M` on average. -/
theorem reply_length : (reply n t s).MeanLE (fun (ξ, _) => l2Norm ξ ^ 2) ((n : ℝ) ^ (t + 1)) :=
  ((gaussian_length _).mono (by simp)).bind <| ae_of_all _ fun ξ => .bind_const <| ae_of_all _ fun _ =>
    .map (.const (sq_nonneg (l2Norm ξ)))

/-- A function of `ξ`, `d` and `X` can be averaged before the turns. -/
theorem meanLE_core {f : Vec n (t + 1) × Vec n t × Wide n t → ℝ} {B : ℝ} (h : (reply n t s).MeanLE f B) :
    (core n t s).MeanLE (fun ω => f (ω.ξ, ω.d, ω.X)) B :=
  have := h.measurable
  h.abs.bind (ae_of_all _ fun _ => .map (.of_bounded (ae_of_all _ fun _ => le_rfl)))

/-! ## What holds with probability 1 -/

variable [NeZero n] {F : Wide n t} {d : Vec n t}

/-- A noisy matrix has full rank, so its polar factor has orthonormal rows. -/
theorem ae_withNoise (A : Wide n t) : ∀ᵐ X ∂(withNoise A).toMeasure, polar X * (polar X)ᵀ = 1 :=
  Random.ae_map_of (ae_polar_add_orthonormal_rows (card_le_card_succ n t) A)

/-- Bob's direction is a unit vector, and `F` has orthonormal rows. -/
theorem ae_reply : ∀ᵐ p ∂(reply n t s).toMeasure, l2Norm p.2.1 = 1 ∧ polar p.2.2 * (polar p.2.2)ᵀ = 1 :=
  Random.ae_bind <| ae_of_all _ fun _ => Random.ae_bind <| ae_sphere.mono fun _ hd =>
    Random.ae_map_of ((ae_withNoise _).mono fun _ hF => ⟨hd, hF⟩)

/-- Alice's direction `c` is a unit vector, and the bases are orthonormal. The inner product of `Fᵀ d` with `c` is not
zero, and it is the product of the two last numbers. -/
theorem ae_talk (hF : F * Fᵀ = 1) (hd : l2Norm d = 1) :
    ∀ᵐ q ∂(talk F d).toMeasure, l2Norm q.2 = 1 ∧ q.1.Orthonormal ∧ (Fᵀ *ᵥ d) ⬝ᵥ q.2 ≠ 0 ∧
      ((F *ᵥ q.2) ⬝ᵥ q.1.line) * (d ⬝ᵥ q.1.line) = (Fᵀ *ᵥ d) ⬝ᵥ q.2 := by
  have unit : l2Norm (Fᵀ *ᵥ d) = 1 := (l2Norm_isometry_mulVec (V := Fᵀ) hF d).trans hd
  refine Random.ae_bind ?_
  filter_upwards [ae_sphere, ae_sphere_dotProduct_ne_zero (ne_zero_of_unit unit)] with c hc nonzero
  have same : (F *ᵥ c) ⬝ᵥ d = (Fᵀ *ᵥ d) ⬝ᵥ c := by rw [adjoint_dotProduct, dotProduct_comm]
  exact Random.ae_map_of <| (ae_turns (same ▸ nonzero)).mono fun _ ⟨orthonormal, product⟩ =>
    ⟨hc, orthonormal, nonzero, product.trans same⟩

theorem ae_regular : ∀ᵐ ω ∂(core n t s).toMeasure, ω.Regular :=
  Random.ae_bind <| ae_reply.mono fun _ ⟨hd, hF⟩ =>
    Random.ae_map_of ((ae_talk hF hd).mono fun _ ⟨hc, orthonormal, _⟩ => ⟨hc, hd, hF, orthonormal⟩)

/-! ## The product of the last numbers -/

/-- On average, a coordinate of a uniform unit vector is at most one over the root of the dimension. -/
theorem sphere_coordinate_le [Nonempty C] {v : C → ℝ} (unit : l2Norm v = 1) :
    (sphere C).MeanLE (fun c => √(Fintype.card C) * v ⬝ᵥ c) 1 := by
  have pos : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 Fintype.card_pos
  have square : (sphere C).MeanLE (fun c => (v ⬝ᵥ c) ^ 2) (1 / Fintype.card C) :=
    .of_nonneg (integrable_sphere_dotProduct_pow unit 2) (fun _ => sq_nonneg _) <| by
      simp [sq, ex_sphere_dotProduct_mul, dotProduct_self_of_unit unit]
  refine .of_sq ?_ one_pos
  simpa only [mul_pow, Real.sq_sqrt pos.le, mul_one_div_cancel pos.ne', one_pow] using square.const_mul pos.le

/-- The product `α β` is such a coordinate of Alice's direction. So `w = √M α β` is at most 1 on average. -/
theorem talk_product (hF : F * Fᵀ = 1) (hd : l2Norm d = 1) :
    (talk F d).MeanLE (fun (Us, c) => √((n : ℝ) ^ (t + 1)) * (((F *ᵥ c) ⬝ᵥ Us.line) * (d ⬝ᵥ Us.line))) 1 := by
  have small := sphere_coordinate_le ((l2Norm_isometry_mulVec (V := Fᵀ) hF d).trans hd)
  rw [← talk_map_direction F d, Random.MeanLE.map_iff, Fintype.card_fin, Nat.cast_pow] at small
  exact small.congr ((ae_talk hF hd).mono fun _ ⟨_, _, _, product⟩ => congrArg _ product)

/-! ## The cores of a run -/

/-- One tensor at each node. -/
abbrev Tensors (k n : ℕ) := Fin k → Triple (side k n) → ℝ

/-- One core at each node. -/
abbrev Cores (k n : ℕ) := Fin k → Core n (turnCount k)

/-- The core of one node of a null run, with the parameters of the protocol. -/
abbrev oneCore (k n : ℕ) : Random (Core n (turnCount k)) := core n (turnCount k) (bobStrength k n / 3)

/-- The cores of all nodes of a null run. -/
abbrev cores (k n : ℕ) : Random (Cores k n) := (oneCore k n).iid (Fin k)

theorem ae_cores : ∀ᵐ ω ∂(cores k n).toMeasure, ∀ u, (ω u).Regular := Random.ae_pi fun _ => ae_regular

end PlantedClique.Pca
