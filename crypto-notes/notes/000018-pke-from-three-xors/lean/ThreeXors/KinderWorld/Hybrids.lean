import ThreeXors.KinderWorld.Moves
import Shared.Cryptography.Monotonic

/-! # General facts on pseudorandomness

Nothing here is about pads or circuits. -/

noncomputable section
namespace ThreeXors.KinderWorld
open Complexity Cryptography BeyondAlekhnovich

variable {Ω X Y : Type} [Bits X] [Bits Y] {S T B : ℕ} {ε δ : ℝ}

theorem hasCirc_of_affine {f : X → Y} (affine : IsAffine f) (hX : len X < B) (hY : len Y ≤ B) : HasCirc f (B ^ 2) :=
  affine.hasCirc.mono (sq B ▸ Nat.mul_le_mul hY hX)

/-- Two independent samples for each bit are a selected one and another one. -/
theorem iid_select {I : Type} [Finite I] (μ : Law Ω) (c : I → F2) :
    (μ.iid F2).iid I = (μ.iid I).bind fun selected => (μ.iid I).map (select c selected) := by
  have one (b : F2) : μ.iid F2 = (μ.prod μ).map fun p β => if β = b then p.1 else p.2 := by
    let e : Ω × Ω ≃ (F2 → Ω) := ⟨fun p β => if β = b then p.1 else p.2, fun f => (f b, f (b + 1)), fun p => by simp,
      fun f => funext fun β => by
        by_cases same : β = b
        · simp [same]
        · simp [show β = b + 1 by revert β b; decide]⟩
    refine Law.eq_map_of_mass_equiv e fun p => ?_
    rw [Law.mass_pi, Law.mass_prod, show (Finset.univ : Finset F2) = {b, b + 1} by clear e; revert b; decide]
    simp [e]
  rw [show (μ.iid F2).iid I = Law.pi _ from congrArg Law.pi (funext fun v => one (c v)), Law.pi_map, Law.pi_prod]
  rfl

/-- **An attacker reveals a secret bit.** Suppose that a reduction turns a puzzle with the solution τ into something that looks
like `target τ`. If τ is hard to guess, then the two targets look alike. -/
theorem indist_of_unpredictable {secret : Law Ω} {puzzle : Ω → Law X} {τ : Ω → F2} {reduction : Law (X → Y)}
    {target : F2 → Law Y}
    (hard : Unpredictable (secret.bind fun ω => (puzzle ω).map fun x => (x, τ ω)) (S + T + 1) (1 / 2 + ε))
    (small : ∀ f ∈ reduction.support, HasCirc f T) (works : ∀ ω, reduction.bind (puzzle ω).map ≈[S, δ] target (τ ω)) :
    target 0 ≈[S, 4 * ε + 2 * δ] target 1 := by
  intro D hD
  have by_value {α : Type} (μ : Law α) (b : α → F2) (φ : F2 → ℝ) :
      (μ.ex fun a => φ (b a)) = φ 0 + (φ 1 - φ 0) * μ.pr (b · = 1) := by
    rw [Law.pr_eq, ← Law.ex_const_mul, ← μ.ex_const (φ 0), ← Law.ex_add]
    exact μ.ex_congr fun a => by obtain h | h := zero_or_one (b a) <;> simp [h]
  have pr_zero {α : Type} (μ : Law α) (b : α → F2) : μ.pr (b · = 0) = 1 - μ.pr (b · = 1) := by
    rw [Law.pr_eq, by_value μ b fun x => if x = 0 then 1 else 0]
    simp [sub_eq_add_neg]
  -- A constant does not guess τ, so τ is nearly unbiased.
  have unbiased (b : F2) : secret.pr (τ · = b) ≤ 1 / 2 + ε := by
    refine le_of_eq_of_le ?_ (hard (fun _ => b) (IsProj.const b).hasCirc)
    simp only [Law.pr_bind, Law.pr_map, eq_comm (a := b)]
    simp only [Law.pr_eq, Law.ex_const]
  -- Nor does the attacker's answer, or its negation.
  have no_guess (b : F2) : (secret.ex fun ω => (target (τ ω)).pr (D · = τ ω + b)) ≤ 1 / 2 + ε + δ := by
    have guess (f) (drawn : f ∈ reduction.support) : (secret.ex fun ω => (puzzle ω).pr fun x => D (f x) = τ ω + b) ≤ 1 / 2 + ε := by
      refine le_of_eq_of_le ?_ (hard _ ((hD.comp (small f drawn)).op (· - ·) (t := 0) (IsProj.const b).hasCirc))
      simp only [Law.pr_bind, Law.pr_map, sub_eq_iff_eq_add]
    have average := (Law.ex_comm ..).trans_le (reduction.ex_le_const_support guess)
    have close := (abs_le.1 (secret.abs_ex_sub_le_const fun ω => (works ω).accept hD (τ ω + b))).1
    simp only [Law.pr_bind, Law.pr_map] at close
    linarith
  have h₀ := no_guess 0
  have h₁ := no_guess 1
  have q₀ := unbiased 0
  have q₁ := unbiased 1
  rw [by_value secret τ fun x => (target x).pr (D · = x + _)] at h₀ h₁
  simp only [add_zero, zero_add, add_same, pr_zero] at h₀ h₁ q₀
  have low := add_nonneg ((target 0).pr_nonneg (D · = 1)) ((target 1).pr_nonneg (D · = 1))
  have high := sub_nonneg.2 (add_le_add ((target 0).pr_le_one (D · = 1)) ((target 1).pr_le_one (D · = 1)))
  rw [abs_le]
  constructor
  · linarith [mul_nonneg (sub_nonneg.2 q₀) low, mul_nonneg (sub_nonneg.2 q₁) high]
  · linarith [mul_nonneg (sub_nonneg.2 q₁) low, mul_nonneg (sub_nonneg.2 q₀) high]

variable [Finite X]

theorem pseudorandom_bind [Nonempty X] (μ : Law Ω) {f : Ω → Law X} (h : ∀ a, Pseudorandom (f a) S ε) :
    Pseudorandom (μ.bind f) S ε := by
  simpa only [Pseudorandom, Law.bind_const] using Indist.bind μ h

theorem pseudorandom_rearrange [Nonempty X] [Finite Y] [Nonempty Y] {μ : Law X} {f : X → Y} (h : Pseudorandom μ S ε)
    (proj : IsProj f) (uniform : law f = unif Y) : Pseudorandom (μ.map f) S ε := by
  rw [Pseudorandom, ← uniform]
  exact Indist.map_proj h proj

variable [AddCommGroup X] [LinearBits X]

/-- A pseudorandom string hides whatever is added to it. -/
theorem pseudorandom_add {μ : Law X} (h : Pseudorandom μ (S + 1) ε) (x : X) : Pseudorandom (μ.map (· + x)) S ε := by
  rw [Pseudorandom, ← law_add_right x]
  exact Indist.add_const h x

/-- Independent pads hide, one after the other, messages that depend only on later pads. -/
theorem pseudorandom_in_turn {μ : Law Ω} {view : Ω → X} (h : Pseudorandom (μ.map view) (S + 1) ε) {t : ℕ}
    (message : (Fin t → Ω) → Fin t → X) (later : ∀ p p' g, (∀ g' > g, p g' = p' g') → message p g = message p' g) :
    Pseudorandom ((μ.iid (Fin t)).map fun p g => view (p g) + message p g) S (t * ε) := by
  induction t with
  | zero => simpa [Pseudorandom] using Indist.of_eq (Subsingleton.elim _ _)
  | succ t ih =>
    obtain ⟨a₀⟩ := μ.nonempty
    have ignores (a p g) : message (Fin.cons a p) g = message (Fin.cons a₀ p) g :=
      later _ _ g (Fin.cases (fun h => absurd h (Fin.not_lt_zero g)) fun _ _ => by simp)
    have others := ih (fun p g => message (Fin.cons a₀ p) g.succ) fun p p' g same =>
      later _ _ _ (Fin.cases (fun _ => by simp) fun g' lt => by simpa using same g' (Fin.succ_lt_succ_iff.1 lt))
    have both := Indist.pair (μ.iid (Fin t)) others fun p => pseudorandom_add h (message (Fin.cons a₀ p) 0)
    rw [unif_prod_unif] at both
    have joined := pseudorandom_rearrange (f := fun q : (Fin t → X) × X => (Fin.cons q.2 q.1 : Fin (t + 1) → X)) both
      (by fun_prop) (law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun x => (Fin.tail x, x 0), fun _ => by simp,
        fun _ => by simp⟩))
    rw [Nat.cast_succ, add_one_mul]
    convert joined using 1
    ext φ
    simp only [Law.pi_finCons, Law.ex_bind, Law.ex_map]
    rw [Law.ex_comm]
    refine Law.ex_congr _ fun p => Law.ex_congr _ fun a => congrArg φ (funext (Fin.cases ?_ fun g => ?_)) <;>
      simp only [Fin.cons_zero, Fin.cons_succ, ignores a]

/-! ## Noisy linear combinations -/

variable [Module F2 X]

/-- The law of (T, T(s) + E), where the entries of T are indexed by κ. -/
def noisySample (κ : Type) [Fintype κ] (D : Law X) : Law ((κ → X) × X) :=
  D.bind fun E => (unif (κ → F2)).bind fun s => law fun T : κ → X => (T, combine T s + E)

omit [LinearBits X] in
theorem hidesSecret_iff {D : Law X} {J : ℕ} : HidesSecret D J S ε ↔ Pseudorandom (noisySample (Fin J) D) S ε := by
  refine iff_of_eq (congrArg (Pseudorandom · S ε) ?_)
  simp only [noisySample, Law.bind_eq, Law.pure_eq, Law.bind_comm _ D]
  exact D.bind_congr fun E => Law.bind_comm ..

/-- A longer secret is hidden at least as well. -/
theorem hidesSecret_of_fewer {κ : Type} [Fintype κ] {D : Law X} {J : ℕ} (h : Pseudorandom (noisySample κ D) (S + 1) ε)
    (le : Fintype.card κ ≤ J) : HidesSecret D J S ε := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le le
  let e : Fin (Fintype.card κ + r) ≃ κ ⊕ Fin r := Fintype.equivOfCardEq (by simp)
  have split {A : Type} [Finite A] [Nonempty A] (φ : (Fin (Fintype.card κ + r) → A) → ℝ) :
      (unif _).ex φ = (unif (Fin r → A)).ex fun b => (unif (κ → A)).ex fun a => φ fun j => Sum.elim a b (e j) :=
    (ex_unif_equiv ((Equiv.prodComm _ _).trans ((Equiv.sumArrowEquivProdArrow κ (Fin r) A).symm.trans
      (e.symm.arrowCongr (.refl A)))) φ).symm.trans (ex_unif_pair _)
  have combine_split (T T' s s') : combine (V := X) (fun j => Sum.elim T T' (e j)) (fun j => Sum.elim s s' (e j)) =
      combine T s + combine T' s' :=
    (e.sum_comp fun i => Sum.elim s s' i • Sum.elim T T' i).trans (Fintype.sum_sum_type _)
  have extended := Indist.bind (unif (Fin r → X)) fun T' =>
    Indist.map_proj (pseudorandom_bind (unif (Fin r → F2)) fun s' => pseudorandom_add h (0, combine T' s'))
      (f := fun x : (κ → X) × X => (fun j => Sum.elim x.1 T' (e j), x.2))
      (.prodMk (.pi fun j => (IsProj.apply (e j)).comp (f := fun x : (κ → X) × X => Sum.elim x.1 T') (by fun_prop)) (by fun_prop))
  rw [hidesSecret_iff, Pseudorandom]
  convert extended using 1 <;> ext φ
  · simp only [noisySample, Law.ex_bind, Law.ex_map, ex_law, split, combine_split, Prod.mk_add_mk, add_zero,
      Law.ex_comm _ D, Law.ex_comm (unif (Fin r → F2)) (unif (Fin r → X)), Law.ex_comm (unif (κ → F2)) (unif (Fin r → X)),
      add_right_comm]
  · simp only [ex_unif_pair, Law.ex_bind, Law.ex_map, split]

end ThreeXors.KinderWorld
