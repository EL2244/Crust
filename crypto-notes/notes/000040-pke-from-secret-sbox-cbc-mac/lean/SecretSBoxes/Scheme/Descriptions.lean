import Bridges.ThreeXors.Descriptions
import Shared.Complexity.Circuit.OnBits

/-!
# Writing a parameter into the description of a circuit

The hint problem hands its solver a circuit for the labels, in a fixed format. Our labels are one circuit applied to a
parameter and the hidden bits. So we describe that circuit once, and turn the inputs that read the parameter into constant
gates. Each bit of the resulting description is a constant or a bit of the parameter.
-/

set_option backward.isDefEq.respectTransparency false -- `Fin 2` and `F2` are the same type
noncomputable section
namespace SecretSBoxes
open Complexity Cryptography
open ThreeXors (wire nth)

variable {n p W L : ℕ}

/-- The description `c` on `W` wires, with its `p` inputs after the first `n` fixed to `ρ`. -/
def fixInputs (n W : ℕ) (c : Str L) (ρ : Str p) : Str (4 * W ^ 2) := fun i =>
  if h : n ≤ i.val / 4 / W ∧ i.val / 4 / W < n + p then ρ ⟨i.val / 4 / W - n, by omega⟩ else nth (k := L) c i

theorem fixInputs_isProj (n W : ℕ) (c : Str L) : IsProj (fixInputs (p := p) n W c) := .pi fun i => by
  unfold fixInputs
  split_ifs
  exacts [.apply _, .const _]

theorem nth_fixInputs (c : Str L) (ρ : Str p) {i j : ℕ} (row : i < W) (column : j < W) (u v : Fin 2) :
    nth (k := 4 * W ^ 2) (fixInputs n W c ρ) (4 * (W * i + j) + 2 * u.val + v.val) =
      if h : n ≤ i ∧ i < n + p then ρ ⟨i - n, by omega⟩ else nth (k := L) c (4 * (W * i + j) + 2 * u.val + v.val) := by
  have inside : W * i + W ≤ W ^ 2 := by rw [sq, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ row
  have same_row : (4 * (W * i + j) + 2 * u.val + v.val) / 4 / W = i := by
    rw [show (4 * (W * i + j) + 2 * u.val + v.val) / 4 = W * i + j by omega, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt column, add_zero]
  refine (dite_eq_left (by omega)).trans ?_
  simp only [fixInputs, same_row]

theorem wire_fixInputs (pos : 0 < n) (c : Str L) (x : Str n) (ρ : Str p) (i : ℕ) (row : i < W) :
    wire (n := n) (L := 4 * W ^ 2) W (fixInputs n W c ρ) x i = wire (n := n + p) (L := L) W c (Fin.append x ρ) i := by
  induction i using Nat.strong_induction_on with | _ i earlier => ?_
  refine (wire.eq_1 ..).trans (Eq.trans ?_ (wire.eq_1 ..).symm)
  by_cases hidden : i < n
  · rw [dite_eq_left hidden, dite_eq_left (by omega)]
    exact (Fin.append_left x ρ ⟨i, hidden⟩).symm
  rw [dite_eq_right hidden]
  by_cases parameter : i < n + p
  · have value : Fin.append x ρ ⟨i, parameter⟩ = ρ ⟨i - n, by omega⟩ :=
      (congrArg _ (Fin.ext (by simp; omega))).trans (Fin.append_right x ρ _)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := i) (by omega)
    rw [dite_eq_left parameter, Fin.foldl_succ_last]
    exact ((nth_fixInputs c ρ row (show i < W by omega) _ _).trans (dite_eq_left ⟨by omega, parameter⟩)).trans value.symm
  · rw [dite_eq_right parameter]
    refine congrArg (Fin.foldl i · 0) (funext₂ fun v j => ?_)
    rw [earlier j j.2 (by omega)]
    exact (nth_fixInputs c ρ row (by omega) _ _).trans (dite_eq_right (by omega))

/-- A circuit with a parameter has a description that just copies bits of the parameter. The `m` outputs are its last
wires. -/
theorem exists_description {R : Type} [Bits R] {m T s : ℕ} {f : R × Str n → Str m} (small : HasCirc f T) (pos : 0 < n)
    (room : len R + 2 * T + m ≤ s) : ∃ code : R → Str (4 * (n + s + m) ^ 2), IsProj code ∧
      ∀ ρ (x : Str n) (k : Fin m),
        wire (n := n) (L := 4 * (n + s + m) ^ 2) (n + s + m) (code ρ) x (n + s + k) = f (ρ, x) k := by
  obtain ⟨p, fits, rfl⟩ : ∃ p, len R ≤ p ∧ s = p + 2 * T + m := ⟨s - 2 * T - m, by omega, by omega⟩
  letI := Fintype.ofFinite (Idx R)
  obtain ⟨place⟩ : Nonempty (Idx R ↪ Fin p) := Function.Embedding.nonempty_of_card_le (by simpa [len] using fits)
  let write (ρ : R) : Str p := Function.extend place (bits ρ) 0
  obtain ⟨F, F_small, F_right⟩ := small.exists_on_bits
  let input (z : Str (n + p)) : Idx (R × Str n) → F2 := fun i => z (Sum.elim (Fin.natAdd n ∘ place) (Fin.castAdd p ·.1) i)
  have output : IsProj fun y : Idx (Str m) → F2 => Fin.append (0 : Str T) fun k => y ⟨k, ()⟩ :=
    .append (.const _) (.pi fun _ => .apply _)
  obtain ⟨C, C_right⟩ := hasCirc_iff_gates.1 <|
    (output.comp_circ (F_small.comp_proj (f := input) (.pi fun _ => .apply _))).mono (Nat.le_add_right T m)
  let c := Bridges.describe (C.rename (ι' := Fin (n + p)) (·.1) fun k : Fin (T + m) => ⟨k, ()⟩)
  refine ⟨fun ρ => fixInputs n _ c (write ρ), (fixInputs_isProj _ _ c).comp (.extend place IsProj.id.bits (.const _)),
    fun ρ x k => ?_⟩
  have reads : input (Fin.append x (write ρ)) = bits (ρ, x) := funext fun
    | Sum.inl i => (Fin.append_right _ _ _).trans (place.injective.extend_apply _ _ i)
    | Sum.inr i => Fin.append_left x (write ρ) i.1
  beta_reduce
  rw [wire_fixInputs pos _ _ _ _ (by omega), show n + (p + 2 * T + m) + m = n + p + (T + m) + (T + m) by omega,
    show n + (p + 2 * T + m) + k = n + p + (T + m) + (T + k) by omega]
  refine (congrFun (Bridges.run_describe _ (Fin.append x (write ρ)) (by omega)) (Fin.natAdd T k)).trans ?_
  rw [Gates.run_rename]
  refine (congrFun (C_right (Fin.append x (write ρ))) ⟨Fin.natAdd T k, ()⟩).trans ?_
  change Fin.append (0 : Str T) (fun k => F (input (Fin.append x (write ρ))) ⟨k, ()⟩) (Fin.natAdd T k) = _
  rw [Fin.append_right, reads, F_right]
  rfl

end SecretSBoxes
