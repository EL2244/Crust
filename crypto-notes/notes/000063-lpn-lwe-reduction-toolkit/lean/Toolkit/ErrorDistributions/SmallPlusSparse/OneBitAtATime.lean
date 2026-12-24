import Toolkit.Background
import Toolkit.Statements.ErrorDistributions
/-!
# An LPN instance becomes one bit of an LWE error

Read in `ZMod q`, an equation modulo 2 is true up to an even carry. The program multiplies it by the place value `t` of a bit
and adds a uniform multiple of `2 t`, which absorbs the carry. What remains is an equation modulo `q`, with the LPN error in
the place `t`.
-/
namespace Toolkit.SmallPlusSparse
noncomputable section
open Classical Law Matrix
variable {q m n : ℕ} [NeZero q]

/-! ## A uniform residue plus a uniform multiple of its modulus -/

section
variable {d : ℕ} [NeZero d] (divides : d ∣ q)
include divides

omit [NeZero d] in
/-- Two elements that agree modulo `d` differ by a multiple of `d`. -/
theorem exists_carry {x y : ZMod q} (h : ZMod.castHom divides (ZMod d) x = ZMod.castHom divides (ZMod d) y) :
    ∃ carry, x = y + d * carry := by
  obtain ⟨a, ha⟩ := ZMod.natCast_zmod_surjective (x - y)
  rw [← sub_eq_zero, ← map_sub, ← ha, map_natCast, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨carry, rfl⟩ := h
  exact ⟨carry, by rw [← Nat.cast_mul, ha]; ring⟩

/-- An integer that is uniform modulo `d`, plus a uniform multiple of `d`, is uniform modulo `q`. -/
theorem ex_add_multiple {α : Type} {μ : Law α} {g : α → ℤ} (h : μ.map (fun x => (g x : ZMod d)) = unif _)
    (F : ZMod q → ℝ) : (μ.ex fun x => (unif (ZMod q)).ex fun v => F (g x + d * v)) = (unif _).ex F := by
  let G (r : ZMod d) : ℝ := (unif (ZMod q)).ex fun v => F (r.val + d * v)
  have residue (y : ZMod q) : ((unif (ZMod q)).ex fun v => F (y + d * v)) = G (ZMod.castHom divides _ y) := by
    obtain ⟨carry, hy⟩ := exists_carry divides (x := y) (y := (ZMod.castHom divides (ZMod d) y).val)
      (by rw [map_natCast, ZMod.natCast_zmod_val])
    refine Eq.trans (ex_congr _ fun v => ?_) (ex_unif_add_left carry _)
    rw [mul_add, ← add_assoc, ← hy]
  calc _ = (unif (ZMod d)).ex G := by simp only [residue, map_intCast, ← h, ex_map]
    _ = (unif (ZMod q)).ex fun y => (unif (ZMod q)).ex fun v => F (y + d * v) := by
      simp only [residue]
      exact (ex_unif_onto _ (map_add _) (ZMod.ringHom_surjective _) G).symm
    _ = _ := by rw [ex_comm]; simp only [ex_unif_add_right, ex_const]

end

/-- If `f x y` is uniform, then so is the vector that `f` makes of independent copies of `x` and `y`. -/
theorem ex_entrywise {α β : Type} [Finite β] [Nonempty β] {μ : Law α} (f : α → β → β) (k : ℕ)
    (h : ∀ F : β → ℝ, (μ.ex fun x => (unif β).ex fun y => F (f x y)) = (unif β).ex F) (F : (Fin k → β) → ℝ) :
    ((μ.iid (Fin k)).ex fun x => (unif (Fin k → β)).ex fun y => F fun i => f (x i) (y i)) = (unif _).ex F := by
  have entry : (μ.bind fun x => (unif β).map (f x)) = unif β := Law.ext' h
  have all := congrArg (fun ν : Law β => (ν.iid (Fin k)).ex F) entry
  simpa only [unif_fun, iid, pi_bind, pi_map, ex_bind, ex_map] using all

/-- The element of `ZMod q` with the lowest bit `x` and the higher bits of `2 v`. -/
def withLowBit (x : ZMod 2) (v : ZMod q) : ZMod q := x.val + 2 * v

/-- A uniform vector of lowest bits, with uniform higher bits, is a uniform vector. -/
theorem ex_withLowBit (even : 2 ∣ q) (k : ℕ) (F : (Fin k → ZMod q) → ℝ) :
    ((unif (Fin k → ZMod 2)).ex fun x => (unif (Fin k → ZMod q)).ex fun v => F fun i => withLowBit (x i) (v i))
      = (unif _).ex F := by
  rw [unif_fun _ (ZMod 2)]
  refine ex_entrywise withLowBit k (fun F => ?_) F
  have bit : (unif (ZMod 2)).map (fun x : ZMod 2 => ((x.val : ℤ) : ZMod 2)) = unif _ := by
    simp only [int_val, Law.map_id]
  simpa only [withLowBit, Int.cast_natCast, Nat.cast_ofNat] using ex_add_multiple even bit F

/-! ## The errors of the hybrids -/

/-- An error from `ν`, plus a uniform multiple of `t` in each entry. -/
def uniformAbove (ν : Law (Fin m → ZMod q)) (t : ZMod q) : Law (Fin m → ZMod q) :=
  conv ν ((unif (Fin m → ZMod q)).map (t • ·))

/-- A vector of bits from `χ`, put in the place with the value `t`. -/
def inPlace (t : ZMod q) (χ : Law (Fin m → ZMod 2)) : Law (Fin m → ZMod q) := χ.map fun x i => t * (x i).val

variable (q m) in
/-- The paper's `e_j`: the small error and the lowest `j` sparse bits. -/
abbrev lowError (a : ℤ) (w : ℕ) [NeZero w] (τ : ℝ) (j : ℕ) : Law (Fin m → ZMod q) :=
  (inRing _ (smallPlusSparseError a w j τ)).iid _

section
variable {a : ℤ} {w : ℕ} [NeZero w] {τ : ℝ}
omit [NeZero q]

theorem lowError_zero : lowError q m a w τ 0 = (inRing _ (interval a w)).iid _ :=
  congrArg (fun ψ => (inRing (ZMod q) ψ).iid (Fin m)) (Law.ext' fun F => by simp [smallPlusSparseError, conv])

theorem lowError_succ (j : ℕ) :
    lowError q m a w τ (j + 1) = conv (lowError q m a w τ j) (inPlace (2 ^ j * w) ((lpnError (ZMod 2) τ).iid _)) := by
  have entry : inRing (ZMod q) (smallPlusSparseError a w (j + 1) τ) =
      conv (inRing _ (smallPlusSparseError a w j τ)) ((lpnError (ZMod 2) τ).map fun x => 2 ^ j * w * (x.val : ZMod q)) := by
    refine Law.ext' fun F => ?_
    simp only [smallPlusSparseError, conv, inRing, ex_map, ex_bind', ex_pure']
    refine ex_congr _ fun u => ?_
    rw [iid, pi_finSnoc, ex_bind]
    refine ex_congr _ fun x => (lpnError _ τ).ex_congr fun top => congrArg F ?_
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    push_cast; ring
  rw [lowError, entry, iid, ← conv_pi, pi_map]; rfl

end

/-! ## The program -/

/-- Given `(A₀, b₀)`, output `A = A₀ + 2 A₁` and `b = A r + e + t (b₀ + 2 v)`, where `e` is drawn from `ν`. -/
def plantBit (ν : Law (Fin m → ZMod q)) (t : ZMod q) (x : Samples (ZMod 2) (Fin m) (Fin n)) :
    Law (Samples (ZMod q) (Fin m) (Fin n)) := do
  let A₁ ← unif (Matrix (Fin m) (Fin n) (ZMod q))
  let A ← pure (of fun i j => withLowBit (x.1 i j) (A₁ i j))
  let r ← unif (Fin n → ZMod q)
  let e ← ν
  let v ← unif (Fin m → ZMod q)
  pure (A, A *ᵥ r + fun i => e i + t * withLowBit (x.2 i) (v i))

section
variable (even : 2 ∣ q) (ν : Law (Fin m → ZMod q)) (t : ZMod q)
include even

/-- If `A` lifts `A₀`, then the label `A₀ s₀ + x` is `A s₀ + x` up to an even carry. -/
theorem exists_carries (A₀ : Matrix (Fin m) (Fin n) (ZMod 2)) (A₁ : Matrix (Fin m) (Fin n) (ZMod q)) (s₀ : Fin n → ZMod 2)
    (x : Fin m → ZMod 2) (i : Fin m) : ∃ carry, (((A₀ *ᵥ s₀ + x) i).val : ZMod q) =
      ((of fun i j => withLowBit (A₀ i j) (A₁ i j)) *ᵥ fun j => (s₀ j).val) i + (x i).val + (2 : ℕ) * carry := by
  have two : (2 : ZMod 2) = 0 := rfl
  refine exists_carry even ?_
  simp only [withLowBit, mulVec, dotProduct, of_apply, Pi.add_apply, map_add, map_mul, map_sum, map_natCast, map_ofNat,
    ZMod.natCast_zmod_val, two, zero_mul, add_zero]

/-- For the labels `A₀ s₀ + x`, the uniform `v` absorbs the carries and the uniform `r` absorbs `t s₀`. So the output is a
real instance, with `x` in the place `t` of its error. -/
theorem ex_plantBit (s₀ : Fin n → ZMod 2) (x : Fin m → ZMod 2) (F : Samples (ZMod q) (Fin m) (Fin n) → ℝ) :
    ((unif _).ex fun A₀ => (plantBit ν t (A₀, A₀ *ᵥ s₀ + x)).ex F) =
      (unif _).ex fun A => (unif _).ex fun s => ν.ex fun e => (unif (Fin m → ZMod q)).ex fun v =>
        F (A, A *ᵥ s + fun i => e i + t * withLowBit (x i) (v i)) := by
  have matrix (G : Matrix (Fin m) (Fin n) (ZMod q) → ℝ) :
      ((unif (Matrix _ _ (ZMod 2))).ex fun A₀ => (unif (Matrix _ _ (ZMod q))).ex fun A₁ =>
        G (of fun i j => withLowBit (A₀ i j) (A₁ i j))) = (unif _).ex G := by
    have rows := ex_entrywise (β := Fin n → ZMod q) _ m (ex_withLowBit even n) G
    rwa [iid, ← unif_pi] at rows
  simp only [plantBit, ex_bind', ex_pure']
  rw [← matrix]
  refine ex_congr _ fun A₀ => ex_congr _ fun A₁ => ?_
  choose carry carries using exists_carries even A₀ A₁ s₀ x
  generalize (of fun i j => withLowBit (A₀ i j) (A₁ i j)) = A at carries ⊢
  refine Eq.trans (ex_congr _ fun r => ?_) (ex_unif_add_right (t • fun j => ((s₀ j).val : ZMod q)) _)
  refine ex_congr _ fun e => Eq.trans (ex_congr _ fun v => ?_) (ex_unif_add_right carry _)
  refine congrArg (fun b => F (A, b)) (funext fun i => ?_)
  simp only [withLowBit, carries]
  simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat]; ring

/-- A real LPN instance gives an error with one more sparse bit, which is uniform from the place `2 t` on. -/
theorem plantBit_real (χ : Law (Fin m → ZMod 2)) :
    (Plain _ n m χ).decision.real >>= plantBit ν t
      = (Plain _ n m (uniformAbove (conv ν (inPlace t χ)) (2 * t))).decision.real := Law.ext' fun F => by
  simp only [decision_def, uniformAbove, conv, inPlace, ex_bind', ex_pure', ex_map]
  rw [ex_reverse]
  simp only [ex_plantBit even, ex_const, ex_comm χ]
  refine ex_congr _ fun A => ex_congr _ fun s => ex_congr _ fun e => ex_congr _ fun v => ex_congr _ fun x => ?_
  refine congrArg (fun error => F (A, A *ᵥ s + error)) (funext fun i => ?_)
  simp only [withLowBit, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- A random LPN instance gives an error that is uniform from the place `t` on. -/
theorem plantBit_random (χ : Law (Fin m → ZMod 2)) :
    (Plain _ n m χ).decision.random >>= plantBit ν t = (Plain _ n m (uniformAbove ν t)).decision.real := Law.ext' fun F => by
  rw [show (Plain _ n m χ).decision.random = (Plain _ n m (unif _)).decision.real from random_eq_real _ _ _]
  simp only [decision_def, uniformAbove, conv, ex_bind', ex_pure', ex_map]
  rw [ex_reverse]
  simp only [ex_plantBit even, ex_const, ex_comm (unif (Fin m → ZMod 2))]
  refine ex_congr _ fun A => ex_congr _ fun s => ex_congr _ fun e => ?_
  exact (ex_comm _ _ _).trans (ex_withLowBit even m fun v => F (A, A *ᵥ s + (e + t • v)))

end

/-! ## Steps -/

variable {B : Operations} [Arith B (ZMod q)] {c : ℕ} {a : ℤ} {w : ℕ} [NeZero w] {τ : ℝ}

theorem inPlace_steps (read : ReadsBits B q) (bit : Draws B (lpnError (ZMod 2) τ) c) (t : ZMod q) :
    Draws B (inPlace t ((lpnError (ZMod 2) τ).iid (Fin m))) (m * (c + 5)) :=
  ((Program.pi fun _ => bit).map (Computes.array fun _ => Computes.const.mul (read.call Computes.id.snd.get))).le (by cost)

theorem lowError_steps (read : ReadsBits B q) (small : Draws B (inRing (ZMod q) (interval a w)) 1)
    (bit : Draws B (lpnError (ZMod 2) τ) c) (j : ℕ) : Draws B (lowError q m a w τ j) (m * (j * (c + 7) + 2)) := by
  induction j with
  | zero => rw [lowError_zero]; exact (Program.pi fun _ => small).le (by cost)
  | succ j lower =>
    rw [lowError_succ]
    have both := (Program.pair lower (inPlace_steps read bit (2 ^ j * w))).comp (Computes.id.fst.addVec Computes.id.snd)
    exact (both.le (by cost)).congr fun _ => by simp only [conv, bind_assoc, pure_bind]

theorem plantBit_steps (read : ReadsBits B q) {ν : Law (Fin m → ZMod q)} (draw : Draws B ν c) (t : ZMod q) :
    Program B (plantBit (n := n) ν t) (c + (m + 1) * (10 * n + 20)) := by
  have low : Computes B (fun p : ZMod 2 × ZMod q => withLowBit p.1 p.2) 4 :=
    Computes.add (read.call Computes.id.fst) (Computes.const.mul Computes.id.snd)
  unfold plantBit; wire [low, draw]; cost

end
end Toolkit.SmallPlusSparse
