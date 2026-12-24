import Reproof.Divergences
/-! Sums of symmetric steps. -/
open Finset Classical
noncomputable section
namespace Reproofs.ShownLeak
open Reproofs Reproofs.Law

theorem E_ite {Z : Type} [Finite Z] [Nonempty Z] (d : Z) (x y : ℝ) :
    ((unif Z).E fun z => if z = d then x else y)
      = (Nat.card Z : ℝ)⁻¹ * x + (1 - (Nat.card Z : ℝ)⁻¹) * y := by
  have : (fun z : Z => if z = d then x else y) = fun z => (if z = d then x - y else 0) + y := by
    funext z; split_ifs <;> ring
  rw [this, E_add, E_ind (f := fun _ => x - y), E_const, w_unif]; ring

theorem swap_snd {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β] (θ : α × β → α × β)
    (hθ : Function.Involutive θ) (φ : β → ℝ) :
    ((unif α).E fun a => (unif β).E fun b => φ (θ (a, b)).2) = (unif β).E φ := by
  rw [← E_unif_prod (fun p => φ (θ p).2), E_unif_inj hθ.injective (fun p => φ p.2), E_unif_prod]
  simp

theorem swap_fst {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β] (θ : α × β → α × β)
    (hθ : Function.Involutive θ) (φ : α → ℝ) :
    ((unif α).E fun a => (unif β).E fun b => φ (θ (a, b)).1) = (unif α).E φ := by
  rw [← E_unif_prod (fun p => φ (θ p).1), E_unif_inj hθ.injective (fun p => φ p.1), E_unif_prod]
  simp

/-- expectation over a sum of n independent steps 1, -1, 0 with weights a, a, 1 - 2a -/
def walk (a : ℝ) : ℕ → (ℤ → ℝ) → ℝ
  | 0, f => f 0
  | n + 1, f => walk a n fun z => a * f (z + 1) + a * f (z - 1) + (1 - 2 * a) * f z

def stp {Z : Type} (d : Z) (g : Z × Z) : ℤ := (if g.1 = d then 1 else 0) - (if g.2 = d then 1 else 0)

theorem E_stp {Z : Type} [Finite Z] [Nonempty Z] (d : Z) (f : ℤ → ℝ) (z : ℤ) {p : ℝ}
    (hp : p = (Nat.card Z : ℝ)⁻¹) : ((unif (Z × Z)).E fun g => f (z + stp d g))
      = p * (1 - p) * f (z + 1) + p * (1 - p) * f (z - 1) + (1 - 2 * (p * (1 - p))) * f z := by
  rw [E_unif_prod]
  have : ∀ x : Z, ((unif Z).E fun y => f (z + stp d (x, y))) =
      if x = d then p * f z + (1 - p) * f (z + 1) else p * f (z - 1) + (1 - p) * f z := fun x => by
    split_ifs with h <;> rw [hp, ← E_ite d] <;> refine E_congr _ fun y => ?_ <;>
      by_cases e : y = d <;> simp [stp, h, e, sub_eq_add_neg]
  simp only [this]; rw [E_ite, ← hp]; ring

theorem sum_walk {ι Z : Type} [Finite ι] [Finite Z] [Nonempty Z] (d : ι → Z) {p : ℝ}
    (hp : p = (Nat.card Z : ℝ)⁻¹) (S : Finset ι) : ∀ f : ℤ → ℝ,
    ((unif (ι → Z × Z)).E fun G => f (∑ i ∈ S, stp (d i) (G i))) = walk (p * (1 - p)) S.card f := by
  induction S using Finset.induction_on with
  | empty => simp [walk]
  | insert a S ha ih =>
    intro f
    rw [card_insert_of_notMem ha, walk, ← ih, ← swap_fst (β := Z × Z)
      (fun q => (Function.update q.1 a q.2, q.1 a)) (fun q => by simp)]
    refine E_congr _ fun G => ?_
    rw [← E_stp (d a) f _ hp]
    refine E_congr _ fun t => ?_
    rw [sum_insert ha, add_comm]
    simp only [Function.update_self]
    rw [sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]]

section
variable {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 4)

theorem walk_lin (n : ℕ) : ∀ (f g : ℤ → ℝ) (c : ℝ),
    walk a n (fun z => f z + c * g z) = walk a n f + c * walk a n g := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro f g c; simp only [walk]; rw [← ih]; congr 1; funext z; ring

include h0 h1 in
theorem walk_mono (n : ℕ) : ∀ {f g : ℤ → ℝ}, (∀ z, f z ≤ g z) → walk a n f ≤ walk a n g := by
  induction n with
  | zero => intro f g h; exact h 0
  | succ n ih =>
    intro f g h
    exact ih fun z => by
      have := h (z + 1); have := h (z - 1); have := h z
      have : 0 ≤ 1 - 2 * a := by linarith
      gcongr

theorem walk_sq (n : ℕ) : ∀ c e : ℝ, walk a n (fun z => c + e * (z : ℝ) ^ 2) = c + e * (n * (2 * a)) := by
  induction n with
  | zero => intro c e; simp [walk]
  | succ n ih =>
    intro c e
    have : (fun z : ℤ => a * (c + e * ((z + 1 : ℤ) : ℝ) ^ 2) + a * (c + e * ((z - 1 : ℤ) : ℝ) ^ 2)
        + (1 - 2 * a) * (c + e * (z : ℝ) ^ 2)) = fun z : ℤ => (c + e * (2 * a)) + e * (z : ℝ) ^ 2 := by
      funext z; push_cast; ring
    simp only [walk]; rw [this, ih]; push_cast; ring

/-- mass of the walk at k -/
def mass (a : ℝ) (n : ℕ) (k : ℤ) : ℝ := walk a n fun z => if z = k then 1 else 0

theorem mass_succ (n : ℕ) (k : ℤ) : mass a (n + 1) k
    = a * mass a n (k - 1) + a * mass a n (k + 1) + (1 - 2 * a) * mass a n k := by
  have z0 := walk_sq (a := a) n 0 0
  have : mass a (n + 1) k = walk a n fun z => (((0 + 0 * (z : ℝ) ^ 2) + a * if z = k - 1 then 1 else 0)
      + a * if z = k + 1 then 1 else 0) + (1 - 2 * a) * if z = k then 1 else 0 := by
    simp only [mass, walk]; congr 1; funext z
    simp only [eq_sub_iff_add_eq, sub_eq_iff_eq_add]; ring
  rw [this, walk_lin, walk_lin, walk_lin, z0]; simp [mass]

include h0 h1 in
theorem mass_shape (n : ℕ) :
    (∀ k, mass a n (-k) = mass a n k) ∧ ∀ k, 0 ≤ k → mass a n (k + 1) ≤ mass a n k := by
  induction n with
  | zero =>
    refine ⟨fun k => by simp [mass, walk, eq_comm], fun k hk => ?_⟩
    simp only [mass, walk]; rw [ite_eq_right (by omega)]; split_ifs <;> norm_num
  | succ n ih =>
    obtain ⟨s, m⟩ := ih
    refine ⟨fun k => ?_, fun k hk => ?_⟩
    · rw [mass_succ, mass_succ, show -k - 1 = -(k + 1) by ring, show -k + 1 = -(k - 1) by ring, s, s, s]
      ring
    · rw [mass_succ, mass_succ, add_sub_cancel_right]
      have m1 := m k hk; have m2 := m (k + 1) (by omega)
      rcases hk.eq_or_lt with rfl | hk'
      · have : mass a n (0 - 1) = mass a n (0 + 1) := by simpa using s 1
        rw [this]; nlinarith
      · have := m (k - 1) (by omega); rw [sub_add_cancel] at this; nlinarith

/-- Pr[-y < Z ≤ y] -/
def gap (a : ℝ) (n y : ℕ) : ℝ :=
  (walk a n fun z => if 0 < (y : ℤ) + z then 1 else 0) - walk a n fun z => if 0 < -(y : ℤ) + z then 1 else 0

theorem gap_eq (n y : ℕ) : gap a n y = walk a n fun z =>
    (if 0 < (y : ℤ) + z then 1 else 0) + (-1) * if 0 < -(y : ℤ) + z then 1 else 0 := by
  rw [walk_lin, gap]; ring

theorem gap_succ (n y : ℕ) : gap a n (y + 1) = gap a n y + 1 * mass a n (-y) + 1 * mass a n (y + 1) := by
  rw [gap_eq, gap_eq, mass, mass, ← walk_lin, ← walk_lin]; congr 1; funext z
  push_cast; split_ifs <;> first | omega | norm_num

include h0 h1 in
theorem gap_lower (n y m : ℕ) (hy : y ≤ m) (hm : 0 < m) :
    y * (1 - n * (2 * a) / (m : ℝ) ^ 2) ≤ gap a n y * m := by
  obtain ⟨s, mo⟩ := mass_shape h0 h1 n
  let D : ℕ → ℝ := fun k => mass a n k + mass a n (k + 1)
  have e : ∀ k, gap a n (k + 1) = gap a n k + D k := fun k => by rw [gap_succ, s]; ring
  have an : Antitone D := antitone_nat_of_succ_le fun k => by
    have := mo k (by omega); have := mo (k + 1) (by omega); simp only [D]; push_cast; linarith
  have lo : ∀ k ≤ y, k * D y ≤ gap a n k := fun k => by
    induction k with
    | zero => simp [gap]
    | succ k ih => intro hk; have := ih (by omega); have := an (show k ≤ y by omega)
                   rw [e]; push_cast; linarith
  have cc : ∀ k, y ≤ k → gap a n k * y ≤ gap a n y * k := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have := lo y le_rfl; have := mul_le_mul_of_nonneg_left (an hk) (Nat.cast_nonneg (α := ℝ) y)
      rw [e]; push_cast; nlinarith
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have ch : 1 - n * (2 * a) / (m : ℝ) ^ 2 ≤ gap a n m := by
    rw [gap_eq, show 1 - n * (2 * a) / (m : ℝ) ^ 2 = 1 + -((m : ℝ) ^ 2)⁻¹ * (n * (2 * a)) by ring, ← walk_sq]
    refine walk_mono h0 h1 n fun z => ?_
    have q : 0 ≤ ((m : ℝ) ^ 2)⁻¹ * (z : ℝ) ^ 2 := by positivity
    have big : (m : ℤ) ≤ |z| → 1 ≤ ((m : ℝ) ^ 2)⁻¹ * (z : ℝ) ^ 2 := fun h => by
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul, ← sq_abs (z : ℝ)]
      have : (m : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast h
      gcongr
    split_ifs with a1 a2 a2
    · have := big (le_abs.mpr (by omega)); linarith
    · linarith
    · omega
    · have := big (le_abs.mpr (by omega)); linarith
  calc _ ≤ y * gap a n m := by gcongr
    _ ≤ _ := by rw [mul_comm]; exact cc m hy
end
end Reproofs.ShownLeak
