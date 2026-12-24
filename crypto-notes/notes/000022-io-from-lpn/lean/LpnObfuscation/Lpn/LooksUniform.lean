import LpnObfuscation.General.Demands
import Shared.Cryptography.ExtraGates.Probabilistic
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Part

/-! # Rules for pseudorandomness -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography

theorem two_pow_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos h

theorem inv_two_pow_le {a b : ℕ} (h : a ≤ b) : (1 / 2 ^ b : ℝ) ≤ 1 / 2 ^ a :=
  one_div_pow_le_one_div_pow_of_le one_le_two h

/-- A union bound or a hybrid argument over `2 ^ a` cases costs `a` levels. -/
theorem mul_inv_two_pow_le {N a L L' : ℕ} (hN : N ≤ 2 ^ a) (h : L + a ≤ L') : N * (1 / 2 ^ L' : ℝ) ≤ 1 / 2 ^ L :=
  calc N * (1 / 2 ^ L' : ℝ) ≤ 2 ^ a * (1 / 2 ^ (L + a)) :=
        mul_le_mul (by exact_mod_cast hN) (inv_two_pow_le h) (by positivity) (by positivity)
    _ = 1 / 2 ^ L := by rw [pow_add]; field_simp

theorem inv_two_pow_add_self (L : ℕ) : (1 / 2 ^ (L + 1) + 1 / 2 ^ (L + 1) : ℝ) = 1 / 2 ^ L := by ring

/-- A quantity that loses a fraction `a ≥ 1 / k` in each step is halved in `k` steps. -/
theorem one_sub_pow_le {a : ℝ} {k T N : ℕ} (ha : a ≤ 1) (hk : 1 ≤ k * a) (hN : k * T ≤ N) :
    (1 - a) ^ N ≤ 1 / 2 ^ T := by
  have pos : 0 ≤ a := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have nonneg : 0 ≤ 1 - a := sub_nonneg.2 ha
  have half : (1 - a) ^ k ≤ 1 / 2 := by grw [Real.one_sub_pow_le_inv pos ha, ← hk]; norm_num
  calc (1 - a) ^ N ≤ (1 - a) ^ (k * T) := pow_le_pow_of_le_one nonneg (by linarith) hN
    _ ≤ (1 / 2) ^ T := by rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg nonneg k) half T
    _ = 1 / 2 ^ T := one_div_pow 2 T

/-- Two independent samples can be drawn in either order. -/
theorem bind_map_comm {α β γ : Type} (μ : Law α) (ν : Law β) (f : α → β → γ) :
    (μ.bind fun a => ν.map fun b => f a b) = ν.bind fun b => μ.map fun a => f a b := Law.bind_comm ..

variable {G : GateSet} {X Y Ω : Type} [Bits X] [Bits Y]

/-- The hybrid argument for many independent samples that share the public value `x`. -/
theorem indist_copies {μ : Law X} {f g : X → Law Y} {S T t : ℕ} {ε : ℝ} (J : Type) [Fintype J]
    (h : (μ.bind fun x => (f x).map (x, ·)) ≈[G; T, ε] μ.bind fun x => (g x).map (x, ·))
    (hf : HasProbCirc G f t) (hg : HasProbCirc G g t) (size : S + Fintype.card J * t ≤ T) :
    (μ.bind fun x => (f x).iid J) ≈[G; S, Fintype.card J * ε] μ.bind fun x => (g x).iid J := by
  classical
  let mixed (U : Finset J) (x : X) (j : J) := if j ∈ U then f x else g x
  have hybrid := IndistWith.chain_insert (G := G) (s := S) (e := fun _ => ε) (fun _ : J => 0)
    (H := fun U => μ.bind fun x => Law.pi (mixed U x)) (fun i U hi _ => ?_) Finset.univ
  · simpa [mixed] using hybrid
  have others : HasProbCirc G (fun p : X × Y => Law.pi (mixed U p.1)) (Fintype.card J * t) := by
    refine HasProbCirc.comp_proj (k := fun x => Law.pi (mixed U x)) (.pi fun j => ?_) IsProj.id.fst
    by_cases hj : j ∈ U
    · simpa [mixed, hj] using hf
    · simpa [mixed, hj] using hg
  have step := h.bind_circ (others.map_proj (g := fun p y => Function.update y i p.2) (by fun_prop)) size
  have place (x : X) (ν : Law Y) : Law.pi (Function.update (mixed U x) i ν) =
      ν.bind fun y => (Law.pi (mixed U x)).map (Function.update · i y) := by
    rw [Law.pi_update]; exact Law.bind_comm ..
  have before (x : X) : mixed (insert i U) x = Function.update (mixed U x) i (f x) :=
    funext fun j => by by_cases hj : j = i <;> simp [mixed, hj]
  have after (x : X) : Function.update (mixed U x) i (g x) = mixed U x :=
    funext fun j => by by_cases hj : j = i <;> simp [mixed, hj, hi]
  simpa only [Law.bind_bind, Law.map_bind, ← place, before, after] using step

namespace LooksUniform
variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {μ ν : Law X} {L L' : ℕ}

theorem mono (h : LooksUniform G L μ) (le : L' ≤ L) : LooksUniform G L' μ :=
  IndistWith.mono h (two_pow_le le) (inv_two_pow_le le)

/-- Copying and negating bits is free. -/
theorem map (h : LooksUniform G L μ) {f : X → Y} (hf : IsShift f) (onto : law f = unif Y) :
    LooksUniform G L (μ.map f) := by
  rw [LooksUniform, ← onto]; exact IndistWith.map_shift h hf

theorem bind (ρ : Law Ω) {f : Ω → Law X} (h : ∀ ω, LooksUniform G L (f ω)) : LooksUniform G L (ρ.bind f) := by
  rw [LooksUniform, ← ρ.bind_const (unif X)]; exact IndistWith.bind ρ h

/-- A rare change costs one level. -/
theorem of_rarely_ne {ρ : Law Ω} {f g : Ω → X} (h : LooksUniform G (L + 1) (ρ.map g))
    (rare : (ρ.pr fun ω => f ω ≠ g ω) ≤ 1 / 2 ^ (L + 1)) : LooksUniform G L (ρ.map f) :=
  (((close_map_map ρ f g).mono rare).indistWith.trans h).mono (two_pow_le L.le_succ) (inv_two_pow_add_self L).le

theorem iid (h : LooksUniform G L μ) (ι : Type) [Fintype ι] {a : ℕ} (few : Fintype.card ι ≤ 2 ^ a) (le : L' + a ≤ L) :
    LooksUniform G L' (μ.iid ι) := by
  rw [LooksUniform, unif_fun]
  exact (IndistWith.iid h ι).mono (two_pow_le (by omega)) (mul_inv_two_pow_le few le)

end LooksUniform
end LpnObfuscation
