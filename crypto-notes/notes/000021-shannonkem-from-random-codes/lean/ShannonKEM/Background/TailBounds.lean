import ShannonKEM.Background.Means
/-! This file proves elementary facts about averages and variances under the uniform distribution on
a finite type, among them that a function with values in [0, 1] has variance at most 1/4 (`var_le`).
It also treats tuples of independent uniform values and maps that preserve the uniform distribution
(`Unif`), and computes the probability that independent events of equal probability all occur
(`avg_all`). -/
noncomputable section
namespace ShannonKEM
open Classical
variable {α β κ X : Type}

/-- The variance under the uniform distribution. -/
def var (f : α → ℚ) : ℚ := avg (fun a => f a * f a) - avg f * avg f
/-- The mean square deviation from `c` is the variance plus the square of the bias. -/
theorem avg_dev [Finite α] [Nonempty α] (f : α → ℚ) (c : ℚ) :
    (avg fun a => (f a - c) * (f a - c)) = var f + (avg f - c) * (avg f - c) := by
  rw [avg_congr (g := fun a => f a * f a + (-2 * c) * f a + c * c) fun a => by grind, avg_add, avg_add, avg_mul, avg_const, var]; grind
theorem var_eq [Finite α] [Nonempty α] (f : α → ℚ) : var f = avg fun a => (f a - avg f) * (f a - avg f) := by
  rw [avg_dev]; grind
theorem var_nonneg [Finite α] [Nonempty α] (f : α → ℚ) : 0 ≤ var f := by
  rw [var_eq]; exact const_le_avg fun a => mul_self_nonneg _
/-- The square of the mean is at most the mean of the square. -/
theorem jensen [Finite α] [Nonempty α] (f : α → ℚ) : avg f * avg f ≤ avg fun a => f a * f a := by
  have := var_nonneg f; unfold var at this; grind
/-- A function with values in [0, 1] has variance at most 1/4. -/
theorem var_le [Finite α] [Nonempty α] {f : α → ℚ} (h : ∀ a, 0 ≤ f a ∧ f a ≤ 1) : var f ≤ 1 / 4 := by
  have h1 : (avg fun a => f a * f a) ≤ avg f := avg_le fun a => by
    have := Rat.mul_le_mul_of_nonneg_left (h a).2 (h a).1; grind
  have := mul_self_nonneg (avg f - 1 / 2); unfold var; grind

/-! The following lemmas concern tuples. -/
theorem cons_eta {n : ℕ} (G : Fin (n + 1) → α) : Matrix.vecCons (G 0) (fun i => G i.succ) = G := funext (Fin.cases rfl fun _ => rfl)
theorem cons_map {n : ℕ} (φ : α → β) (x : α) (G : Fin n → α) : (fun i => φ (Matrix.vecCons x G i)) = Matrix.vecCons (φ x) fun i => φ (G i) :=
  (cons_eta _).symm
/-- The first entry of a uniform tuple can be drawn after the others. -/
theorem avg_cons [Finite α] {n : ℕ} (f : (Fin (n + 1) → α) → ℚ) : avg f = avg fun G => avg fun x => f (Matrix.vecCons x G) := by
  rw [← avg_inv (fun p : (Fin n → α) × α => Matrix.vecCons p.2 p.1) (fun G => (fun i => G i.succ, G 0)) (fun _ => rfl) cons_eta, avg_prod]
theorem avg_nil [Finite α] (f : (Fin 0 → α) → ℚ) (G : Fin 0 → α) : avg f = f G := by
  have : Nonempty (Fin 0 → α) := ⟨G⟩
  rw [avg_congr (g := fun _ => f G) fun H => congrArg f (funext fun i => i.elim0), avg_const]
/-- The elements of a finite type can be numbered. -/
theorem equiv_fin (κ : Type) [Finite κ] : ∃ n, Nat.card κ = n ∧ ∃ (e : Fin n → κ) (e' : κ → Fin n), (∀ i, e' (e i) = i) ∧ ∀ k, e (e' k) = k :=
  let e := Finite.equivFin κ
  ⟨_, rfl, e.symm, e, e.apply_symm_apply, e.symm_apply_apply⟩
/-- Renaming the indices of a tuple does not change a mean. -/
theorem avg_reindex [Finite α] [Finite β] [Finite κ] (e : β → κ) (e' : κ → β) (h : ∀ i, e' (e i) = i) (h' : ∀ k, e (e' k) = k)
    (f : (κ → α) → ℚ) : avg f = avg fun G : β → α => f fun k => G (e' k) :=
  (avg_inv (fun (G : β → α) k => G (e' k)) (fun G i => G (e i)) (fun G => by simp only [h]) (fun G => by simp only [h']) f).symm

/-- The map `φ` sends the uniform distribution on `α` to the uniform distribution on `β`. -/
def Unif (φ : α → β) : Prop := ∀ f : β → ℚ, (avg fun a => f (φ a)) = avg f
/-- A permutation preserves the uniform distribution. -/
theorem Unif.of_inj [Finite α] {φ : α → α} (h : ∀ a b, φ a = φ b → a = b) : Unif φ := avg_bij φ h (Finite.surjective_of_injective (f := φ) h)
theorem Unif.comp {φ : α → β} {ψ : β → X} (h : Unif ψ) (h' : Unif φ) : Unif fun a => ψ (φ a) :=
  fun f => (h' fun b => f (ψ b)).trans (h f)
/-- A map that preserves the uniform distribution does so on every entry of a tuple at once. -/
theorem Unif.pi [Finite α] [Finite β] [Finite κ] {φ : α → β} (h : Unif φ) : Unif fun (G : κ → α) k => φ (G k) := by
  have key (n : ℕ) : Unif fun (G : Fin n → α) k => φ (G k) := by
    induction n with
    | zero => intro f; rw [avg_nil _ Fin.elim0]; exact (avg_nil _ _).symm
    | succ n ih =>
      intro f
      rw [avg_cons, avg_cons f, ← ih]
      exact avg_congr fun G => by simp only [cons_map]; exact h fun y => f (Matrix.vecCons y _)
  obtain ⟨n, -, e, e', h1, h2⟩ := equiv_fin κ
  intro f
  rw [avg_reindex e e' h1 h2, avg_reindex e e' h1 h2 f]
  exact key n fun G => f fun k => G (e' k)
/-- A uniform tuple of pairs is a pair of independent uniform tuples. -/
theorem avg_zip [Finite α] [Finite β] [Finite κ] (f : (κ → α × β) → ℚ) :
    avg f = avg fun G : κ → α => avg fun H : κ → β => f fun k => (G k, H k) := by
  rw [← avg_inv (fun (p : (κ → α) × (κ → β)) k => (p.1 k, p.2 k)) (fun G => (fun k => (G k).1, fun k => (G k).2)) (fun _ => rfl) (fun _ => rfl), avg_prod]

/-! `Function.extend e y x` is `x`, overwritten with `y` along `e`. -/
theorem extend_on {e : α → β} (he : ∀ a a', e a = e a' → a = a') (x : β → X) (y : α → X) (a : α) : Function.extend e y x (e a) = y a :=
  Function.Injective.extend_apply he y x a
theorem extend_off {e : α → β} {b : β} (h : ∀ a, e a ≠ b) (x : β → X) (y : α → X) : Function.extend e y x b = x b :=
  Function.extend_apply' y x b (not_exists.2 h)
/-- A uniform function stays uniform if its values at some points are drawn again. -/
theorem avg_extend [Finite α] [Finite β] [Finite X] [Nonempty X] {e : α → β} (he : ∀ a a', e a = e a' → a = a') (f : (β → X) → ℚ) :
    avg f = avg fun x => avg fun y => f (Function.extend e y x) := by
  let s := fun p : (β → X) × (α → X) => (Function.extend e p.2 p.1, fun a => p.1 (e a))
  have ss (p) : s (s p) = p := Prod.ext (funext fun b => by
    by_cases h : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := h; exact extend_on he _ _ a
    · exact (extend_off (not_exists.1 h) _ _).trans (extend_off (not_exists.1 h) _ _)) (funext (extend_on he _ _))
  have := avg_inv s s ss ss fun p => f p.1
  simp only [avg_prod, avg_const] at this
  exact this.symm
/-- The values of a uniform function at distinct points are independent and uniform. -/
theorem unif_restrict [Finite α] [Finite β] [Finite X] [Nonempty X] {e : α → β} (he : ∀ a a', e a = e a' → a = a') :
    Unif fun (x : β → X) a => x (e a) := fun f => by
  rw [avg_extend he]; simp only [extend_on he, avg_const]
/-- The transpose of a uniform table is uniform. -/
theorem unif_flip [Finite α] [Finite β] [Finite X] : Unif fun (G : α → β → X) b a => G a b :=
  avg_inv _ (fun (G : β → α → X) a b => G b a) (fun _ => rfl) (fun _ => rfl)
/-- If each event `p k` has probability `c`, then on independent uniform samples `G k` they all
occur with probability `c ^ Nat.card κ`. -/
theorem avg_all [Finite α] [Finite κ] (p : κ → α → Prop) (c : ℚ) (h : ∀ k, (avg fun a => ind (p k a)) = c) :
    (avg fun G : κ → α => ind (∀ k, p k (G k))) = c ^ Nat.card κ := by
  have key (n : ℕ) (e : Fin n → κ) : (avg fun G : Fin n → α => ind (∀ k, p (e k) (G k))) = c ^ n := by
    induction n with
    | zero => rw [avg_nil _ Fin.elim0, ind_pos fun k => k.elim0, pow_zero]
    | succ n ih =>
      rw [avg_cons]
      simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, ind_and]
      rw [avg_congr fun G => avg_mul' _ _, avg_mul, h, ih, pow_succ, Rat.mul_comm]
  obtain ⟨n, hn, e, e', h1, h2⟩ := equiv_fin κ
  rw [avg_reindex e e' h1 h2, hn, ← key n e]
  exact avg_congr fun G => ind_congr ⟨fun a k => by simpa only [h1] using a (e k), fun a k => by simpa only [h2] using a (e' k)⟩
end ShannonKEM
