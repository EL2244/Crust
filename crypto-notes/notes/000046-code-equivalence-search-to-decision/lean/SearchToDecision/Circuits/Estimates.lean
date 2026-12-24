import SearchToDecision.Circuits.Samples

/-!
# Means of randomized circuits

They contain the constants, and are closed under averages (draw one term) and products (use independent runs).
-/

noncomputable section
namespace SearchToDecision
open Complexity
open Fintype (card)

theorem ex_sign_coin {x : ℝ} (hx : |x| ≤ 1) : ((coin ((1 + x) / 2)).ex fun b => if b then 1 else -1) = x := by
  obtain ⟨low, high⟩ := abs_le.1 hx
  rw [ex_coin (by linarith) (by linarith), ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
  ring

namespace Machine.Estimates
variable {F α β τ : Type} [Fintype F] [Bits F] [Bits α] [Bits β] {M : Machine F} {s t : ℝ} {y z : α → ℝ}

theorem abs_le (hy : M.Estimates y s) (x : α) : |y x| ≤ 1 := by
  obtain ⟨κ, -, mean⟩ := hy
  exact mean x ▸ (κ x).abs_ex_le_const fun b => by cases b <;> simp

/-- The mean determines the distribution of the output. -/
theorem samples (hy : M.Estimates y s) : M.Samples (fun x => coin ((1 + y x) / 2)) s := by
  obtain ⟨κ, hκ, mean⟩ := hy
  refine hκ.congr fun x => .trans (congrArg coin ?_) ((κ x).map_eq_coin fun b => b).symm
  rw [mean, Law.ex_ite]
  ring

theorem mono (hy : M.Estimates y s) (le : s ≤ t) : M.Estimates y t := by
  obtain ⟨κ, hκ, mean⟩ := hy
  exact ⟨κ, hκ.mono le, mean⟩

theorem congr (hy : M.Estimates y s) (same : ∀ x, z x = y x) : M.Estimates z s := funext same ▸ hy

theorem comp {f : β → α} (hy : M.Estimates y s) (hf : M.Computes f t) : M.Estimates (fun x => y (f x)) (s + t) := by
  obtain ⟨κ, hκ, mean⟩ := hy
  exact ⟨_, hκ.comp hf, fun x => mean (f x)⟩

theorem ex {Ω : Type*} (μ : Law Ω) {y : Ω → α → ℝ} (hy : ∀ ω, M.Estimates (y ω) s) :
    M.Estimates (fun x => μ.ex fun ω => y ω x) s := by
  choose κ hκ mean using hy
  exact ⟨_, .mix μ hκ, fun x => μ.ex_congr fun ω => mean ω x⟩

/-- The outcome of a test, as a sign. -/
theorem sign {p : α → Bool} (hp : M.Computes p s) : M.Estimates (fun x => if p x then 1 else -1) s :=
  ⟨_, hp.samples, fun _ => rfl⟩

theorem const {c : ℝ} (hc : |c| ≤ 1) : M.Estimates (fun _ : α => c) 0 :=
  (ex (coin ((1 + c) / 2)) fun b => sign (.const b)).congr fun _ => (ex_sign_coin hc).symm

theorem half_add (hy : M.Estimates y s) (hz : M.Estimates z s) : M.Estimates (fun x => (y x + z x) / 2) s :=
  (ex (unif Bool) (y := fun b => cond b z y) fun | false => hy | true => hz).congr fun x =>
    (ex_unif_bool fun b => cond b z y x).symm

variable [Nonempty F]

theorem nonneg (hy : M.Estimates y s) : 0 ≤ s := hy.samples.nonneg

/-- The probability that a randomized circuit accepts. -/
theorem of_samples {κ : α → Law Bool} (hκ : M.Samples κ s) : M.Estimates (fun x => (κ x).pr (· = true)) s := by
  refine (half_add ⟨κ, hκ, fun _ => rfl⟩ ((const abs_one.le).mono hκ.nonneg)).congr fun x => ?_
  rw [Law.ex_ite]
  ring

/-- The indicator of a test. -/
theorem indicator {p : α → Bool} (hp : M.Computes p s) : M.Estimates (fun x => if p x then 1 else 0) s :=
  (of_samples hp.samples).congr fun x => (Law.pr_pure (p x) (· = true)).symm

theorem mul (hy : M.Estimates y s) (hz : M.Estimates z t) : M.Estimates (fun x => y x * z x) (s + t + 1) := by
  obtain ⟨κ, hκ, mean⟩ := hy
  obtain ⟨κ', hκ', mean'⟩ := hz
  have agree : M.Computes (fun x : α × Bool × Bool => x.2.1 == x.2.2) 1 :=
    (Computes.gate (· == ·) Computes.id.snd.fst Computes.id.snd.snd).mono (by norm_num)
  refine ⟨_, (hκ.prod hκ').map (fun _ b => b.1 == b.2) agree, fun x => ?_⟩
  beta_reduce
  rw [mean, mean', ← Law.ex_prod_mul, Law.ex_map]
  refine Law.ex_congr _ ?_
  rintro ⟨_ | _, _ | _⟩ <;> simp

theorem prod [Fintype τ] {y : τ → α → ℝ} (hy : ∀ i, M.Estimates (y i) s) :
    M.Estimates (fun x => ∏ i, y i x) (card τ * (s + 1)) := by
  classical
  suffices ∀ I : Finset τ, M.Estimates (fun x => ∏ i ∈ I, y i x) (I.card * (s + 1)) from this _
  intro I
  induction I using Finset.induction_on with
  | empty => simpa using const (M := M) (α := α) abs_one.le
  | insert i I new ih =>
    refine (((hy i).mul ih).mono ?_).congr fun x => Finset.prod_insert new
    rw [Finset.card_insert_of_notMem new, Nat.cast_succ]
    linarith

theorem const_mul (hy : M.Estimates y s) {c : ℝ} (hc : |c| ≤ 1) : M.Estimates (fun x => c * y x) (s + 1) :=
  ((const hc).mul hy).mono (by linarith)

theorem half_sub (hy : M.Estimates y s) (hz : M.Estimates z s) : M.Estimates (fun x => (y x - z x) / 2) (s + 1) :=
  (half_add (hy.mono (by linarith)) (hz.const_mul (c := -1) (by simp))).congr fun x => by ring

end Machine.Estimates

end SearchToDecision
