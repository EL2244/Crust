import WhiteBox.Separation.Stable

/-!
# The helper cannot invert `f` (Lemma 8.6, Step 1)

Instead of computing `y = f(x)`, draw `y` first and plant it at a random point `x`. A stable adversary does not notice
whether it has been planted at all. So `f(x)` looks like a random string, which almost surely has no preimage.
-/

noncomputable section
namespace WhiteBox.Separation
open Complexity Cryptography Filter

theorem ex_le_ex_add {α : Type} {μ : Law α} {φ ψ : α → ℝ} {c : ℝ} (h : ∀ a ∈ μ.support, φ a ≤ ψ a + c) :
    μ.ex φ ≤ μ.ex ψ + c :=
  (μ.ex_mono_support h).trans_eq (by rw [Law.ex_add, Law.ex_const])

/-- `ObfuscationOracle.inversion`, for arbitrary answers. -/
def inversion (t : ℕ) (Γ : Answers) (A : BitString → Law BitString) : ℝ :=
  (randomString t).ex fun x => (A (Γ (.f x))).pr fun x' => Γ (.f x') = Γ (.f x)

/-- How much more often `D` accepts an image under `f` than a random string. -/
def gap (t : ℕ) (Γ : Answers) (D : BitString → Law Bool) : ℝ :=
  ((randomString t).ex fun x => (D (Γ (.f x))).pr (· = true)) - (randomString (2 * t)).ex fun y => (D y).pr (· = true)

namespace Helper
variable {Cell α : Type} [Coded Cell] (h : Helper Cell) (t : ℕ) {K : ℕ}

/-- On average over the oracles, an image under `f` is no better than a random string. -/
theorem mean_image_le {X : BitString → Experiment Cell α} (stable : ∀ y, h.Stable (X y) K) (score : α → ℝ)
    (bounded : ∀ a, |score a| ≤ 1) : ∀ᶠ N in atTop,
      (h.mean N fun Γ B => (randomString t).ex fun x => (X (Γ (.f x)) Γ B).ex score) ≤
        (h.mean N fun Γ B => (randomString (2 * t)).ex fun y => (X y Γ B).ex score) + 2 * (K * (1 / 2 ^ t)) := by
  filter_upwards [eventually_forall_length t fun x => eventually_uniformAt (.image x)] with N uniform
  let μ := (hashLaw N).map values
  let result (y : BitString) (V : Values) : ℝ :=
    ((h.law N (answersOf (triple V))).bind (X y (answersOf (triple V)))).ex score
  rw [mean_ex, mean_ex]
  simp only [mean_eq_values, answersOf_f]
  calc ((randomString t).ex fun x => μ.ex fun V => result (V (.image x)) V)
      = (randomString t).ex fun x => ((randomString (2 * t)).prod μ).ex fun w =>
          result w.1 (Function.update w.2 (.image x) w.1) :=
        Law.ex_congr_support _ fun x hx => by
          rw [mem_support_randomString] at hx
          rw [(uniform x hx).ex_update (isProduct_values N), Name.length, hx]
          simp only [Function.update_self, Law.ex_prod, μ]
    _ = (randomString (2 * t)).ex fun y => μ.ex fun V => (randomString t).ex fun x =>
          result y (Function.update V (.image x) y) := Law.ex_comm ..
    _ ≤ ((randomString (2 * t)).ex fun y => μ.ex (result y)) + 2 * (K * (1 / 2 ^ t)) :=
        ex_le_ex_add fun y _ => ex_le_ex_add fun V _ => ?_
  refine (((stable y).insensitive N []).ex_le (triple V) (randomString t) (fun x => triple (Function.update V (.image x) y))
    (p := 1 / 2 ^ t) ?_ (fun _ => score) fun _ => bounded).trans_eq (by rw [Law.ex_const]; rfl)
  rintro (x' | _ | _)
  · exact pr_randomString_le x' fun x changed => by_contra fun ne =>
      changed (Function.update_of_ne (by simpa using Ne.symm ne) ..)
  all_goals exact pr_randomString_le [] fun x changed => absurd (by simp [triple]) changed

/-- **Lemma 8.6, one-wayness.** -/
theorem mean_inversion_le {A : BitString → Experiment Cell BitString} (stable : ∀ y, h.Stable (A y) K) :
    ∀ᶠ N in atTop, (h.mean N fun Γ B => inversion t Γ (A · Γ B)) ≤ (2 * K + 2 * t + 3 : ℕ) * (1 / 2 ^ t) := by
  classical
  let checked (y : BitString) : Experiment Cell Prop :=
    fun Γ B => (A y Γ B).map fun x => x.length = t ∧ Γ (.f (x.take t)) = y
  have checks (y : BitString) : h.Stable (checked y) (K + (t + 1)) :=
    (stable y).bind fun x => (Stable.query (q := .f (x.take t)) (by simp [Query.size])).map (x.length = t ∧ · = y)
  filter_upwards [h.mean_image_le t checks (if · then 1 else 0) fun _ => by split_ifs <;> simp] with N planted
  simp only [← Law.pr_eq] at planted
  have real : (h.mean N fun Γ B => inversion t Γ (A · Γ B)) ≤
      h.mean N fun Γ B => (randomString t).ex fun x => (checked (Γ (.f x)) Γ B).pr fun wins => wins :=
    Law.ex_mono _ fun H => Law.ex_mono _ fun B => Law.ex_mono_support _ fun x hx => (A _ _ B).pr_mono fun x' same => by
      have lengths := ((obfuscationOracle H).length_f x').symm.trans
        ((congrArg List.length same).trans ((obfuscationOracle H).length_f x))
      have length : x'.length = t := by rw [mem_support_randomString] at hx; omega
      exact ⟨length, by rwa [List.take_of_length_le length.le]⟩
  have hybrid :
      (h.mean N fun Γ B => (randomString (2 * t)).ex fun y => (checked y Γ B).pr fun wins => wins) ≤ 1 / 2 ^ t := by
    refine Law.ex_le_const _ fun H => Law.ex_le_const _ fun B =>
      le_trans ?_ (pr_in_image_le t fun x => gamma H (.f (x.take t)))
    exact (Law.ex_le_add_pr _ le_rfl (fun _ => Law.pr_le_one ..)
      fun y outside => ((A y _ B).pr_eq_zero fun x wins => outside ⟨x, wins⟩).le).trans_eq (zero_add _)
  push_cast at planted ⊢
  linarith

/-- **`f` is even pseudorandom.** An adversary that first tries itself out on one sample of each kind, to see which way it
leans, gains the square of the gap. -/
theorem mean_gap_sq_le {D : BitString → Experiment Cell Bool} (stable : ∀ y, h.Stable (D y) K) :
    ∀ᶠ N in atTop, (h.mean N fun Γ B => gap t Γ (D · Γ B) ^ 2) ≤ (6 * K + 2 * t + 2 : ℕ) * (1 / 2 ^ t) := by
  let accepts (b : Bool) : ℝ := if b = true then 1 else 0
  let trial : Experiment Cell (Bool × Bool) := fun Γ B =>
    ((randomString t).bind fun x => D (Γ (.f x)) Γ B).prod ((randomString (2 * t)).bind (D · Γ B))
  have tries : h.Stable trial (t + 1 + K + K) :=
    (Stable.coins (randomString t) fun x hx => (Stable.query (q := .f x) (by simp_all [Query.size])).bind stable).prod
      (.coins (randomString (2 * t)) fun y _ => stable y)
  have leans (Γ B) : ((trial Γ B).ex fun b => accepts b.1 - accepts b.2) = gap t Γ (D · Γ B) := by
    simp only [trial, Law.ex_prod, Law.ex_sub, Law.ex_const, Law.ex_bind, gap, Law.pr_eq]
    rfl
  filter_upwards [h.mean_image_le t (fun y => tries.prod (stable y)) (fun b => (accepts b.1.1 - accepts b.1.2) * accepts b.2)
    fun _ => by simp only [accepts]; split_ifs <;> simp] with N planted
  have square : (h.mean N fun Γ B => gap t Γ (D · Γ B) ^ 2) =
      (h.mean N fun Γ B => gap t Γ (D · Γ B) * (randomString t).ex fun x => (D (Γ (.f x)) Γ B).ex accepts) -
        h.mean N fun Γ B => gap t Γ (D · Γ B) * (randomString (2 * t)).ex fun y => (D y Γ B).ex accepts := by
    simp only [mean_eq_world, ← Law.ex_sub, ← mul_sub, sq, accepts, ← Law.pr_eq]
    rfl
  simp only [Law.ex_prod (trial _ _), Law.ex_const_mul, Law.ex_mul_const, leans] at planted
  push_cast at planted ⊢
  linarith

end Helper
end WhiteBox.Separation
