import Shared.Cryptography.Approximate

/-! # Polynomially many randomized steps, one after the other -/

noncomputable section
namespace Cryptography
open Complexity

section
variable {X Ω : Type} {n : ℕ}

/-- The state after the first `k` of the randomized steps `f 0, …, f (n - 1)`, starting from `x`. -/
def randomSteps (f : Fin n → X → Law X) (x : X) : ℕ → Law X
  | 0 => .pure x
  | k + 1 => if h : k < n then (randomSteps f x k).bind (f ⟨k, h⟩) else randomSteps f x k

theorem randomSteps_succ (f : Fin n → X → Law X) (x : X) (i : Fin n) :
    randomSteps f x (i.val + 1) = (randomSteps f x i).bind (f i) := by
  rw [randomSteps, dite_eq_left i.2]

theorem close_randomSteps {f f' : Fin n → X → Law X} {ε : ℝ} (nonneg : 0 ≤ ε) (h : ∀ i y, Close ε (f i y) (f' i y)) (x : X) :
    ∀ k : ℕ, Close (k * ε) (randomSteps f x k) (randomSteps f' x k)
  | 0 => .of_eq rfl (by simp)
  | k + 1 => by
    rw [randomSteps, randomSteps, Nat.cast_succ, add_mul, one_mul]
    split_ifs
    · exact (close_randomSteps nonneg h x k).bind_bind (h _)
    · exact (close_randomSteps nonneg h x k).mono (le_add_of_nonneg_right nonneg)

/-- The same loop when step `i` is given the coins `ρ i`. -/
def stepsWithCoins (g : Fin n → X → Ω → X) (x : X) (ρ : Fin n → Ω) : ℕ → X
  | 0 => x
  | k + 1 => if h : k < n then g ⟨k, h⟩ (stepsWithCoins g x ρ k) (ρ ⟨k, h⟩) else stepsWithCoins g x ρ k

theorem stepsWithCoins_update (g : Fin n → X → Ω → X) (x : X) (ρ : Fin n → Ω) (i : Fin n) (ω : Ω) :
    ∀ k ≤ i.val, stepsWithCoins g x (Function.update ρ i ω) k = stepsWithCoins g x ρ k
  | 0, _ => rfl
  | k + 1, le => by
    rw [stepsWithCoins, stepsWithCoins, stepsWithCoins_update g x ρ i ω k (by omega)]
    split_ifs with h
    · rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only; omega))]
    · rfl

theorem randomSteps_law [Finite Ω] [Nonempty Ω] (g : Fin n → X → Ω → X) (x : X) :
    ∀ k, randomSteps (fun i y => law (g i y)) x k = law fun ρ => stepsWithCoins g x ρ k
  | 0 => (law_const x).symm
  | k + 1 => by
    by_cases h : k < n
    · simp only [randomSteps, stepsWithCoins, dite_eq_left h, randomSteps_law g x k]
      refine Law.ext' fun φ => ?_
      simp only [Law.ex_bind, ex_law]
      rw [unif_fun]
      refine Eq.trans ?_ (Law.ex_pi_update _ ⟨k, h⟩ _).symm
      simp only [stepsWithCoins_update g x _ ⟨k, h⟩ _ k le_rfl, Function.update_self]
    · simp only [randomSteps, stepsWithCoins, dite_eq_right h, randomSteps_law g x k]

end

universe u
variable {α : Type u} {e : α → Tree} {X : α → Type} [∀ a, Coded (X a)] {n k : α → ℕ}
  {f : ∀ a, Fin (n a) → X a → Law (X a)} {x : ∀ a, X a}

theorem ptime_stepsWithCoins {Ω : α → Type} [∀ a, Coded (Ω a)] {g : ∀ a, Fin (n a) → X a → Ω a → X a}
    {ρ : ∀ a, Fin (n a) → Ω a} (hX : Bounded e X) (hn : PTime e n)
    (hg : PTime (ext e fun a => Fin (n a) × X a × Ω a) fun p => g p.1 p.2.1 p.2.2.1 p.2.2.2) (hx : PTime e x)
    (hρ : PTime e ρ) (hk : PTime e k) : PTime e fun a => stepsWithCoins (g a) (x a) (ρ a) (k a) :=
  PTime.recurrence (σ := fun a => stepsWithCoins (g a) (x a) (ρ a))
    (f := fun a k y => if h : k < n a then g a ⟨k, h⟩ y (ρ a ⟨k, h⟩) else y) hX (fun _ _ _ => rfl) hk hx (by ptime)

@[ptime] theorem PSample.randomSteps (hX : Bounded e X) (hn : PTime e n)
    (hf : PSample (ext e fun a => Fin (n a) × X a) fun p => f p.1 p.2.1 p.2.2) (hx : PTime e x) (hk : PTime e k) :
    PSample e fun a => randomSteps (f a) (x a) (k a) := by
  obtain ⟨r, g, hr, hg, eq⟩ := PSample.common (X := fun a => Fin (n a) × X a) (Z := fun a _ => X a)
    (f := fun a p => f a p.1 p.2) hf ((Listed.fin hn).bounded.prod hX)
  refine (PSample.law (e := e) (f := fun a (ρ : Fin (n a) → Str (r a)) =>
    stepsWithCoins (fun i y ω => g a (i, y) ω) (x a) ρ (k a)) (by ptime) (by ptime [ptime_stepsWithCoins])).congr fun a => ?_
  rw [← randomSteps_law]
  exact congrArg (Cryptography.randomSteps · _ _) (funext fun i => funext fun y => eq a (i, y))

@[ptime] theorem PApprox.randomSteps (hX : Bounded e X) (hn : PTime e n)
    (hf : PApprox (ext e fun a => Fin (n a) × X a) fun p => f p.1 p.2.1 p.2.2) (hx : PTime e x) (hk : PTime e k) :
    PApprox e fun a => randomSteps (f a) (x a) (k a) := by
  obtain ⟨σ, ε, hσ, close⟩ := PApprox.exists_samples (X := fun a => Fin (n a) × X a) (Z := fun a _ => X a)
    (f := fun a p => f a p.1 p.2) hf hk
  refine ⟨fun p => Cryptography.randomSteps (fun i y => σ p (i, y)) (x p.1) (k p.1),
    PSample.randomSteps (hX.pull _ ptree_ext) hn.weaken hσ hx.weaken hk.weaken, fun p =>
      (close_randomSteps (le_max_left 0 (ε p)) (fun i y => ((close p).2 (i, y)).mono (le_max_right _ _)) _ _).mono ?_⟩
  rcases le_total 0 (ε p) with h | h
  · rw [max_eq_right h]
    exact (close p).1
  · rw [max_eq_left h, mul_zero]
    positivity

end Cryptography
