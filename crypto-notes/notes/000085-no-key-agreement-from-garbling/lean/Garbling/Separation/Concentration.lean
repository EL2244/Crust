import Garbling.Common.Guessing
import Garbling.Separation.Locality

/-!
# Bounds that hold given any `K` facts, and concentration (Step 2 of Lemma 7.4)

To condition on facts is to weight the tables by a function that hardly notices a change that is spread out. The
probability of winning a game is itself such a weight, and so are its powers. A bound on the mean that holds under every
such weight therefore bounds all the low moments, and then it holds on all but very few tables.
-/

noncomputable section
namespace Garbling.Separation
open Cryptography Classical

variable {α ι A : Type} (F : Format) (T : Law Table)

/-- A weight that behaves like the indicator of `K` facts: a change that is `ε`-spread takes away at most a fraction
`K ε` of it. -/
structure Insensitive (K : ℕ) (W : Table → ℝ) : Prop where
  nonneg : ∀ H, 0 ≤ W H
  loss : ∀ H {ι : Type} (ν : Law ι) H' ε, Spread F H ν H' ε → (ν.ex fun i => max 0 (W H - W (H' i))) ≤ K * ε * W H

/-- The indicator of the collision-free tables. -/
def clean (H : Table) : ℝ := if CollisionFree 0 H then 1 else 0

/-- Given any `K` facts about a collision-free table, the mean of `γ` is at most that of `γ'`. -/
def Dominated (K : ℕ) (γ γ' : Table → ℝ) : Prop :=
  ∀ W, Insensitive F K W → (T.ex fun H => clean H * W H * γ H) ≤ T.ex fun H => clean H * W H * γ' H

/-- Applying `patch` with random coins is as likely to lead from `H` to `H'` as back. Drawing some entries again is an
example. -/
def Reversible (μ : Law A) (patch : A → Table → Table) : Prop :=
  ∀ φ : Table → Table → ℝ, (T.ex fun H => μ.ex fun a => φ (patch a H) H) = T.ex fun H => μ.ex fun a => φ H (patch a H)

variable {F T} {K m n : ℕ} {W W' γ γ' γ'' δ δ' : Table → ℝ}

theorem clean_nonneg (H : Table) : 0 ≤ clean H := by unfold clean; split_ifs <;> norm_num

namespace Insensitive

theorem const {c : ℝ} (h : 0 ≤ c) : Insensitive F K fun _ => c := ⟨fun _ => h, fun H _ ν H' ε spread => by
  have : 0 ≤ ε := (ν.pr_nonneg _).trans (spread (.ask (.hash [])))
  simp only [sub_self, max_self, Law.ex_const]; positivity⟩

theorem average (μ : Law ι) {W : ι → Table → ℝ} (h : ∀ i ∈ μ.support, Insensitive F K (W i)) :
    Insensitive F K fun H => μ.ex (W · H) where
  nonneg H := μ.const_le_ex_support fun i hi => (h i hi).nonneg H
  loss H _ ν H' ε spread := calc
    _ ≤ ν.ex fun j => μ.ex fun i => max 0 (W i H - W i (H' j)) := ν.ex_mono fun j =>
      max_le (μ.ex_nonneg _ fun _ => le_max_left _ _) (by rw [← Law.ex_sub]; exact μ.ex_mono fun _ => le_max_right _ _)
    _ ≤ _ := by
      rw [Law.ex_comm, ← Law.ex_const_mul]
      exact μ.ex_mono_support fun i hi => (h i hi).loss H ν H' ε spread

theorem bind {f : Table → α} (hf : Local F f m) {W : α → Table → ℝ} (h : ∀ a, Insensitive F n (W a)) :
    Insensitive F (m + n) fun H => W (f H) H where
  nonneg H := (h _).nonneg H
  loss H _ ν H' ε spread := by
    have pos := (h (f H)).nonneg H
    calc _ ≤ ν.ex fun i => max 0 (W (f H) H - W (f H) (H' i)) + (if f (H' i) ≠ f H then 1 else 0) * W (f H) H := by
          refine ν.ex_mono fun i => ?_
          by_cases same : f (H' i) = f H
          · simp [same]
          · have := (h (f (H' i))).nonneg (H' i)
            have := le_max_left 0 (W (f H) H - W (f H) (H' i))
            rw [ite_eq_left same]; apply max_le <;> linarith
      _ ≤ _ := by
          rw [Law.ex_add, Law.ex_mul_const, ← Law.pr_eq]
          have := (h (f H)).loss H ν H' ε spread
          have := mul_le_mul_of_nonneg_right (hf.pr_ne_le spread) pos
          push_cast; linarith

theorem mono (h : Insensitive F m W) (le : m ≤ n) : Insensitive F n W :=
  Nat.sub_add_cancel le ▸ bind (Local.const ()) fun _ => h

theorem mul (h : Insensitive F m W) (h' : Insensitive F n W') : Insensitive F (m + n) fun H => W H * W' H where
  nonneg H := mul_nonneg (h.nonneg H) (h'.nonneg H)
  loss H _ ν H' ε spread := by
    have a := h.nonneg H
    have b := h'.nonneg H
    calc _ ≤ ν.ex fun i => max 0 (W H - W (H' i)) * W' H + W H * max 0 (W' H - W' (H' i)) := by
          refine ν.ex_mono fun i => max_le (by positivity) ?_
          have a' := h.nonneg (H' i)
          have b' := h'.nonneg (H' i)
          rcases le_total 0 (W H - W (H' i)) with x | x <;> rcases le_total 0 (W' H - W' (H' i)) with y | y <;>
            simp only [max_eq_left, max_eq_right, x, y] <;> nlinarith
      _ ≤ _ := by
          rw [Law.ex_add, Law.ex_mul_const, Law.ex_const_mul]
          have := mul_le_mul_of_nonneg_right (h.loss H ν H' ε spread) b
          have := mul_le_mul_of_nonneg_left (h'.loss H ν H' ε spread) a
          push_cast; linarith

end Insensitive

theorem RandomLocal.insensitive {B : Table → Law α} (h : RandomLocal F B K) (test : α → Prop) :
    Insensitive F K fun H => (B H).pr test := by
  obtain ⟨ι, μ, f, hf, eq⟩ := h
  simp only [eq, Law.pr_map, Law.pr_eq]
  exact .average μ fun i hi => Insensitive.bind (n := 0) (W := fun a _ => if test a then 1 else 0) (hf i hi) fun a =>
    .const (by split_ifs <;> norm_num)

namespace Dominated

theorem of_le (h : ∀ H, CollisionFree 0 H → γ H ≤ γ' H) : Dominated F T K γ γ' := fun W hW => T.ex_mono fun H => by
  unfold clean; split_ifs with free
  · simpa using mul_le_mul_of_nonneg_left (h H free) (hW.nonneg H)
  · simp

theorem trans (h : Dominated F T K γ γ') (h' : Dominated F T K γ' γ'') : Dominated F T K γ γ'' :=
  fun W hW => (h W hW).trans (h' W hW)

theorem add (h : Dominated F T K γ γ') (h' : Dominated F T K δ δ') :
    Dominated F T K (fun H => γ H + δ H) fun H => γ' H + δ' H := fun W hW => by
  simp only [mul_add, Law.ex_add]; exact add_le_add (h W hW) (h' W hW)

theorem add_const (h : Dominated F T K γ γ') (c : ℝ) : Dominated F T K (fun H => γ H + c) fun H => γ' H + c :=
  h.add (of_le fun _ _ => le_rfl)

theorem average (μ : Law ι) {γ γ' : ι → Table → ℝ} (h : ∀ i, Dominated F T K (γ i) (γ' i)) :
    Dominated F T K (fun H => μ.ex (γ · H)) fun H => μ.ex (γ' · H) := fun W hW => by
  simp only [← Law.ex_const_mul, Law.ex_comm T μ]; exact μ.ex_mono fun i => h i W hW

/-- A value that depends on few facts may be treated as fixed. -/
theorem cases [Fintype α] {y : Table → α} (hy : Local F y m) {γ γ' : α → Table → ℝ}
    (h : ∀ a, Dominated F T (m + K) (γ a) (γ' a)) : Dominated F T K (fun H => γ (y H) H) fun H => γ' (y H) H := by
  intro W hW
  have split (γ : α → Table → ℝ) :
      (T.ex fun H => clean H * W H * γ (y H) H) =
        ∑ a, T.ex fun H => clean H * (if y H = a then W H else 0) * γ a H := by
    rw [← Law.ex_sum]; exact T.ex_congr fun H => by simp
  rw [split γ, split γ']
  refine Finset.sum_le_sum fun a _ => h a _ (Insensitive.bind (W := fun b H => if b = a then W H else 0) hy fun b => ?_)
  split_ifs
  exacts [hW, .const le_rfl]

/-- Entries that no fact is likely to concern may be drawn again. -/
theorem redraw {ν : Law ι} {μ : Law A} {patch : ι → A → Table → Table} {ε : ℝ} {Φ : ι → Table → ℝ}
    (reversible : ∀ i, Reversible T μ (patch i)) (spread : ∀ H a, Spread F H ν (patch · a H) ε)
    (collide : ∀ i H, CollisionFree 0 H → (μ.pr fun a => ¬CollisionFree 0 (patch i a H)) ≤ ε)
    (nonneg : ∀ i H, 0 ≤ Φ i H) (le_one : ∀ i H, Φ i H ≤ 1) :
    Dominated F T K (fun H => ν.ex (Φ · H)) fun H => (ν.ex fun i => μ.ex fun a => Φ i (patch i a H)) + (K + 1) * ε := by
  intro W hW
  have swap : (T.ex fun H => clean H * W H * ν.ex fun i => μ.ex fun a => Φ i (patch i a H)) =
      T.ex fun H => ν.ex fun i => μ.ex fun a => clean (patch i a H) * W (patch i a H) * Φ i H := by
    simp only [← Law.ex_const_mul, Law.ex_comm T ν]
    exact ν.ex_congr fun i => (reversible i fun H' H => clean H' * W H' * Φ i H).symm
  simp only [mul_add _ _ ((K + 1) * ε), Law.ex_add]
  rw [swap, ← Law.ex_add]
  refine T.ex_mono fun H => ?_
  have pos (i a) : 0 ≤ clean (patch i a H) * W (patch i a H) * Φ i H :=
    mul_nonneg (mul_nonneg (clean_nonneg _) (hW.nonneg _)) (nonneg i H)
  by_cases free : CollisionFree 0 H
  swap
  · rw [show clean H = 0 from ite_eq_right free]; simpa using ν.ex_nonneg _ fun i => μ.ex_nonneg _ (pos i)
  have point (i a) : W H * Φ i H ≤ clean (patch i a H) * W (patch i a H) * Φ i H +
      (max 0 (W H - W (patch i a H)) + (if ¬CollisionFree 0 (patch i a H) then 1 else 0) * W H) := by
    have := nonneg i H; have := le_one i H; have := hW.nonneg H
    have := le_max_left 0 (W H - W (patch i a H)); have := le_max_right 0 (W H - W (patch i a H))
    by_cases free' : CollisionFree 0 (patch i a H) <;>
      simp only [clean, free', ite_true, ite_false, not_true, not_false_iff] <;> nlinarith
  have mean := ν.ex_mono fun i => μ.ex_mono (point i)
  simp only [Law.ex_add, Law.ex_const] at mean
  have lost : (ν.ex fun i => μ.ex fun a => max 0 (W H - W (patch i a H))) ≤ K * ε * W H := by
    rw [Law.ex_comm]; exact μ.ex_le_const fun a => hW.loss H ν _ ε (spread H a)
  have dirty : (ν.ex fun i => μ.ex fun a => (if ¬CollisionFree 0 (patch i a H) then 1 else 0) * W H) ≤ ε * W H :=
    ν.ex_le_const fun i => by
      rw [Law.ex_mul_const, ← Law.pr_eq]; exact mul_le_mul_of_nonneg_right (collide i H free) (hW.nonneg H)
  rw [Law.ex_const_mul] at mean
  rw [show clean H = 1 from ite_eq_left free]
  linarith

/-- The moment method: play the game `2 w b` times on the same table. -/
theorem concentration {w b : ℕ} (pos : 0 < w) (hγ : Insensitive F m γ)
    (h : Dominated F T (2 * w * b * m) γ fun _ => 1 + 1 / (4 * w)) :
    (T.pr fun H => CollisionFree 0 H ∧ 1 + 1 / w ≤ γ H) ≤ 1 / 2 ^ b := by
  have one : (1 : ℝ) ≤ w := by exact_mod_cast pos
  set g : ℝ := 1 + 1 / (4 * w) with hg
  have gpos : 0 < g := by positivity
  have power (t : ℕ) : Insensitive F (t * m) fun H => γ H ^ t := by
    induction t with
    | zero => simpa using Insensitive.const zero_le_one
    | succ t ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul hγ
  have moment (t : ℕ) (le : t ≤ 2 * w * b) : (T.ex fun H => clean H * γ H ^ t) ≤ g ^ t := by
    induction t with
    | zero => exact T.ex_le_const fun H => by unfold clean; split_ifs <;> simp
    | succ t ih =>
      have := h _ ((power t).mono (Nat.mul_le_mul_right m (by omega)))
      rw [Law.ex_mul_const] at this
      simp only [pow_succ, ← mul_assoc]
      exact this.trans (mul_le_mul_of_nonneg_right (ih (by omega)) gpos.le)
  have ratio : g * (1 + 1 / (2 * w)) ≤ 1 + 1 / w := by rw [hg]; field_simp; nlinarith
  have double : (2 : ℝ) ≤ (1 + 1 / (2 * w)) ^ (2 * w) := by
    refine le_trans (le_of_eq ?_)
      (one_add_mul_le_pow (le_trans (by norm_num) (by positivity : (0 : ℝ) ≤ 1 / (2 * w))) _)
    push_cast; field_simp; norm_num
  calc _ ≤ T.pr fun H => g ^ (2 * w * b) * 2 ^ b ≤ clean H * γ H ^ (2 * w * b) := T.pr_mono fun H ⟨free, big⟩ => by
        rw [show clean H = 1 from ite_eq_left free, one_mul]
        calc _ ≤ g ^ (2 * w * b) * ((1 + 1 / (2 * (w : ℝ))) ^ (2 * w)) ^ b := by gcongr
          _ = (g * (1 + 1 / (2 * w))) ^ (2 * w * b) := by rw [← pow_mul, mul_pow]
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (ratio.trans big) _
    _ ≤ g ^ (2 * w * b) / (g ^ (2 * w * b) * 2 ^ b) :=
        (T.pr_ge_le (fun H => mul_nonneg (clean_nonneg H) ((power _).nonneg H)) (by positivity)).trans
          (div_le_div_of_nonneg_right (moment _ le_rfl) (by positivity))
    _ = _ := by field_simp

end Dominated
end Garbling.Separation
