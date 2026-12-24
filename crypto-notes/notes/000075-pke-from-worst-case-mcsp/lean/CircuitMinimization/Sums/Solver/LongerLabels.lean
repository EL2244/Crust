import CircuitMinimization.Basic.Averages
import CircuitMinimization.Sums.Plantings.Basic
import ThreeXors.ThreeObjects.HintProblem.GuessingAnyHiddenBit

/-! # Labels may be made longer

A Coord is a set of hidden bits, some of which are one-sided: they select a label only when they are 1. X.Finds g τ S η says that a random
circuit of size S finds τ x with error η from a description d and labels in which g d x is planted at x.

To turn keys into long labels, draw uniform long labels and add their encryptions to the description. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace CircuitMinimization.Sums
open Pke Finset
open Pke.Kdm (Str Coord)

variable {C : Cipher}

/-- A random circuit that rarely errs on each of several distributions rarely errs on anything that looks like a mixture of them. -/
@[elab_without_expected_type]
theorem Cipher.Near.error_le {α Ω Ξ U R : Type} [Bits α] [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ] [Finite U] [Nonempty U]
    [Finite R] [Nonempty R] {n : ℕ} {X : Ω → α} {Y : Ξ × U → α} (h : C.Near n (law X) (law Y)) {A : R → α → F2}
    (small : ∀ r, HasCirc (A r) C.S) {c : F2} {η : ℝ} (good : ∀ ξ, ((unif (R × U)).pr fun p => A p.1 (Y (ξ, p.2)) ≠ c) ≤ η) :
    ((unif (R × Ω)).pr fun p => A p.1 (X p.2) ≠ c) ≤ η + n * C.ε := by
  have wrong : ∀ a c : F2, a = c + 1 ↔ a ≠ c := by decide
  have each (r : R) : (unif Ω).pr (fun ω => A r (X ω) ≠ c) ≤
      ((unif Ξ).ex fun ξ => (unif U).pr fun u => A r (Y (ξ, u)) ≠ c) + n * C.ε := by
    have := (abs_le.1 (Indist.accept h (small r) (c + 1))).2
    rw [pr_law, pr_law, pr_unif_prod] at this
    simp only [wrong] at this
    linarith
  rw [pr_unif_prod]
  refine (Law.ex_mono _ each).trans ?_
  rw [Law.ex_add, Law.ex_const, Law.ex_comm]
  exact add_le_add (Law.ex_le_const _ fun ξ => (pr_unif_prod fun p : R × U => A p.1 (Y (ξ, p.2)) ≠ c).ge.trans (good ξ)) le_rfl

variable {E : Type} [Bits E] [Finite E] [Nonempty E] {key : E → C.Key} (uniform : law key = unif _) (P : Str)
include uniform

/-- Under a uniform key, a ciphertext looks independent of its random message. -/
theorem unrelated : C.Near (C.t * (len P + 1))
    (law fun e : (P × P) × (C.on P).Ω × E => ((C.on P).enc e.2.1 (key e.2.2, e.1.1), e.1.1))
    (law fun e : (P × P) × (C.on P).Ω × E => ((C.on P).enc e.2.1 (key e.2.2, e.1.1), e.1.2)) := by
  have keyed : (law fun p : (C.on P).Ω × E => (p.1, key p.2)) = unif _ := law_pair_unif law_id fun _ => uniform
  have swapped : C.Near (C.t * (len P + 1))
      (law fun e : (P × P) × (C.on P).Ω × E => ((C.on P).enc e.2.1 (key e.2.2, e.1.1), e.1.1))
      (law fun e : (P × P) × (C.on P).Ω × E => ((C.on P).enc e.2.1 (key e.2.2, e.1.2), e.1.1)) :=
    Indist.law_prod fun π => by
      have := Indist.map_proj (Cipher.Near.recoin (C := C) ((C.on P).secure π.1 π.2) keyed keyed) (f := fun c => (c, π.1))
        (by fun_prop)
      rwa [law_map, law_map] at this
  exact swapped.recoin law_id (reorder (fun e : (P × P) × (C.on P).Ω × E => (e.1.swap, e.2)) fun e => (e.1.swap, e.2))

/-- A solver for the decrypted long labels gives a solver for the keys. -/
theorem finds_of_longer (free : IsProj key) {X : Coord} {D : Type} [Bits D] {g : D → (X.X → F2) → X.X → E} {τ : (X.X → F2) → F2}
    {S m : ℕ} {η : ℝ}
    (h : X.Finds (fun (d : D × (X.X → F2 → (C.on P).Ct)) x a => (C.on P).dec (key (g d.1 x a), d.2 a (x a))) τ S η)
    (small : S ≤ C.S) (cost : Fintype.card X.X * (2 * (C.t * (len P + 1))) ≤ m) : X.Finds g τ (m + S) (η + m * C.ε) := by
  obtain ⟨R, _, _, A, circuit, solves⟩ := h
  let Coin := X.X → F2 → (P × P) × (C.on P).Ω
  let texts (ω : Coin) (Y : X.X → F2 → E) (a b) := (C.on P).enc (ω a b).2 (key (Y a b), (ω a b).1.1)
  refine ⟨R × Coin, inferInstance, inferInstance, fun p v => A p.1 ((v.1, texts p.2 v.2), fun a b => (p.2 a b).1.1),
    fun p => ?_, fun d x => ?_⟩
  · have shift : IsShift fun v : D × (X.X → F2 → E) => texts p.2 v.2 := .pi fun a => .pi fun b =>
      ((C.on P).shift _).comp (.prodMk (free.comp (f := fun v : D × (X.X → F2 → E) => v.2 a b) (by fun_prop)).isShift (.const _))
    refine (shift.hasCirc.mono (le_trans ?_ cost)).share (g := fun s => A p.1 ((s.1.1, s.2), fun a b => (p.2 a b).1.1))
      ((circuit p.1).comp_proj (by fun_prop))
    rw [len_fun, len_fun, ZMod.card]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (C.on P).short)
  -- The labels that x does not select are encrypted under uniform keys.
  have entry (a b) : C.Near (C.t * (len P + 1))
      (law fun e : (P × P) × (C.on P).Ω × E => ((C.on P).enc e.2.1 (key (X.plant (g d x) x (fun _ _ => e.2.2) a b), e.1.1), e.1.1))
      (law fun e : (P × P) × (C.on P).Ω × E => ((C.on P).enc e.2.1 (key (X.plant (g d x) x (fun _ _ => e.2.2) a b), e.1.1),
        X.plant (fun _ => e.1.1) x (fun _ _ => e.1.2) a b)) := by
    by_cases selected : b = x a ∧ ¬(X.one a ∧ x a = 0)
    · simp only [Coord.plant, ite_eq_left selected]
      exact .of_eq rfl
    · simp only [Coord.plant, ite_eq_right selected]
      exact unrelated uniform P
  have all := ((Cipher.Near.pi fun a => Cipher.Near.pi (entry a)).mono (m := m) (by rwa [ZMod.card])).recoin
    (reorder (fun (p : Coin × (X.X → F2 → E)) a b => ((p.1 a b).1, (p.1 a b).2, p.2 a b))
      fun e => (fun a b => ((e a b).1, (e a b).2.1), fun a b => (e a b).2.2))
    (reorder (fun (p : (X.X → F2 → P × (C.on P).Ω × E) × (X.X → F2 → P)) a b => (((p.1 a b).1, p.2 a b), (p.1 a b).2))
      fun e => (fun a b => ((e a b).1.1, (e a b).2), fun a b => (e a b).1.2))
  refine (pr_of_law_eq (reorder (fun p : R × Coin × (X.X → F2 → E) => ((p.1, p.2.1), p.2.2)) fun p => (p.1.1, p.1.2, p.2)) _).ge.trans
    (all.error_le (A := fun r v => A r ((d, fun a b => (v a b).1), fun a b => (v a b).2)) (c := τ x)
      (fun r => ((circuit r).comp_proj (by fun_prop)).mono small) fun ξ => ?_)
  let T (a b) := (C.on P).enc (ξ a b).2.1 (key (X.plant (g d x) x (fun _ _ => (ξ a b).2.2) a b), (ξ a b).1)
  have planted (U : X.X → F2 → P) : X.plant (fun a => (C.on P).dec (key (g d x a), T a (x a))) x U =
      fun a b => X.plant (fun _ => (ξ a b).1) x (fun _ _ => U a b) a b := by
    funext a b
    by_cases selected : b = x a ∧ ¬(X.one a ∧ x a = 0)
    · obtain ⟨rfl, live⟩ := selected
      simp only [T, Coord.plant, live, not_false_eq_true, and_self, ite_true, (C.on P).correct]
    · simp only [Coord.plant, ite_eq_right selected]
  have := solves (d, T) x
  simp only [planted] at this
  exact this

end CircuitMinimization.Sums
