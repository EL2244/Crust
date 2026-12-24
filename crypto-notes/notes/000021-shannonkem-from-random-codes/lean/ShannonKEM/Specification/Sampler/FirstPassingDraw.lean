import ShannonKEM.Specification.Sampler.FromRanks
/-! This file proves lemmas on `firstPassing`, which selects the first of several draws that passes
a test, as key generation does with the overlap test. The main result, `first_le`, shows that the
mean of a nonnegative function at the draw selected from `r + 2` independent draws is at most `β`
times its mean at the draw selected from `r + 1`, plus `x`, where `β` bounds the probability that
one draw fails and `x` bounds the mean over one draw with failures counted as zero. The file also
shows that the bits at distinct positions of a flattened uniform matrix are jointly uniform, and
proves two arithmetic facts. -/
noncomputable section
namespace ShannonKEM.Scheme
open Classical Counting Sum Basic
variable {a b t l J r : ℕ} {top : OverlapBounds} {α β X Y : Type} {ρ c : ℚ}
attribute [local irreducible] avg
/-- Selecting the first draw that passes commutes with a function of the draws. -/
theorem first_map (g : X → Y) (ok : Y → Prop) : ∀ {r} (w : Fin (r + 1) → X), firstPassing ok (fun i => g (w i)) = g (firstPassing (fun x => ok (g x)) w)
  | 0, _ => rfl
  | _ + 1, w => by rw [firstPassing, firstPassing, first_map g ok fun i => w i.succ]; split <;> rfl
/-- Either the first draw passes, which contributes at most `x` to the mean, or it fails, with
probability at most `β`, and the remaining draws decide. -/
theorem first_le [Finite Y] [Nonempty Y] (φ : Y → X) (ok : X → Prop) (f : X → ℚ) (f0 : ∀ x, 0 ≤ f x) {x β : ℚ} (hβ : (Pr fun y => ¬ ok (φ y)) ≤ β) (hx : (avg fun y => ind (ok (φ y)) * f (φ y)) ≤ x) :
    (avg fun Z : Fin (r + 2) → Y => f (firstPassing ok fun i => φ (Z i))) ≤ β * (avg fun Z : Fin (r + 1) → Y => f (firstPassing ok fun i => φ (Z i))) + x := by
  rw [avg_cons, ← avg_mul, ← avg_const (α := Fin (r + 1) → Y) x, ← avg_add]
  refine avg_le fun G => Rat.le_trans (le_of_eq ?_) (Rat.le_trans (Rat.add_le_add_left.2 hx) (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_right hβ (f0 _))))
  rw [Pr, ← avg_mul', ← avg_add]
  refine avg_congr fun y => ?_
  show f (if ok (φ y) then φ y else firstPassing ok fun i => φ (G i)) = _
  by_cases q : ok (φ y) <;> simp [q, ind]
theorem first_one [Finite Y] (φ : Y → X) (ok : X → Prop) (f : X → ℚ) : (avg fun Z : Fin 1 → Y => f (firstPassing ok fun i => φ (Z i))) = avg fun y => f (φ y) := by rw [avg_cons, avg_nil _ nofun]; rfl
/-- `(1 + x) ^ k ≤ 1 / (1 - k x)`, without the division. -/
theorem grow {x : ℚ} (h : 0 ≤ x) : ∀ k : ℕ, (1 + x) ^ k * (1 - k * x) ≤ 1
  | 0 => by simp
  | k + 1 => by
    have a := grow h k
    have b := Rat.mul_nonneg (pow_nonneg (a := 1 + x) (n := k) (by keep h; lin)) (Rat.mul_nonneg (Rat.natCast_nonneg (a := k + 1)) (mul_self_nonneg x))
    rw [pow_succ]; rw [Nat.cast_succ] at b ⊢; generalize (1 + x) ^ k = y at *; keep a b; lin
/-- Distinct positions of a uniform table hold independent uniform bits. -/
theorem unif_flat {n m : ℕ} {I : Type} [Finite I] (e : I → ℕ) (he : ∀ i j, e i = e j → i = j) (lt : ∀ i, e i < n * m) : Unif fun (y : Table (Fin n) (Fin m)) i => flat y (e i) := fun f => by
  rw [← avg_inv (fun (y : Fin n × Fin m → Bit) i j => y (i, j)) (fun y p => y p.1 p.2) (fun _ => rfl) fun _ => rfl,
    ← unif_restrict (e := fun i => rp ⟨e i, lt i⟩) (fun i j q => he i j (congrArg Fin.val ((pr_rp ⟨e i, lt i⟩).symm.trans ((congrArg pr q).trans (pr_rp _))))) f]
  exact avg_congr fun y => congrArg f (funext fun i => dite_eq_left ⟨(rp ⟨e i, lt i⟩).1.2, (rp ⟨e i, lt i⟩).2.2⟩)
/-- A number determines its quotient and its remainder. -/
theorem digits {m i j x y : ℕ} (h : i * m + x = j * m + y) (hx : x < m) (hy : y < m) : i = j ∧ x = y := by
  have a := congrArg (· % m) h
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at a
  exact ⟨Nat.eq_of_mul_eq_mul_right (show 0 < m by omega) (by omega), a⟩
end ShannonKEM.Scheme
