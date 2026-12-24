import SizeDepth.Uniform.Rules
import Shared.Complexity.Math.F2
import Shared.Complexity.Timed.BigO

/-!
# The logic of uniform formulas

Statements that uniform formulas decide are closed under the connectives, and under quantifiers over numbers of `O(d)` bits.
They include the bits of the input, and whatever can be decided in polynomial time from the short data. So a formula is
obtained by writing down, in first-order logic, what it is to say.
-/

noncomputable section

namespace SizeDepth

open Complexity

variable {Ω Ω' ι κ ν : Type} [Coded ι] [Coded κ] [Coded ν] [DecidableEq ν] {e : Ω → Tree} {e' : Ω' → Tree}
  {P Q : Ω → Prop} {x : Ω → ι → Bool} {d d' g g' m n : Ω → ℕ}

/-- The number `n ω` has `O(d ω)` bits. -/
def HasBits (n d : Ω → ℕ) : Prop := ∃ c, ∀ ω, n ω ≤ 2 ^ (c * (d ω + 1))

namespace HasBits

theorem of_le_two_pow (le : ∀ ω, n ω ≤ 2 ^ d ω) : HasBits n d :=
  ⟨1, fun ω => (le ω).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))⟩

theorem const (c : ℕ) : HasBits (fun _ => c) d :=
  ⟨c, fun _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right Nat.two_pos (Nat.le_mul_of_pos_right _ (by omega)))⟩

theorem of_le (h : HasBits n d) (le : ∀ ω, m ω ≤ n ω) : HasBits m d := h.imp fun _ h ω => (le ω).trans (h ω)

theorem mono (h : HasBits n d) (le : ∀ ω, d ω ≤ d' ω) : HasBits n d' :=
  h.imp fun c h ω => (h ω).trans (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_left c (Nat.succ_le_succ (le ω))))

theorem comp (h : HasBits n d) (φ : Ω' → Ω) : HasBits (fun ω => n (φ ω)) fun ω => d (φ ω) := h.imp fun _ h ω => h (φ ω)

theorem mul (hm : HasBits m d) (hn : HasBits n d) : HasBits (fun ω => m ω * n ω) d :=
  let ⟨a, ha⟩ := hm
  let ⟨b, hb⟩ := hn
  ⟨a + b, fun ω => by rw [Nat.add_mul a b, Nat.pow_add]; exact Nat.mul_le_mul (ha ω) (hb ω)⟩

theorem succ (h : HasBits n d) : HasBits (fun ω => n ω + 1) d :=
  let ⟨c, le⟩ := h
  ⟨c + 1, fun ω => (le ω).trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two (by rw [Nat.add_mul]; omega))⟩

theorem add (hm : HasBits m d) (hn : HasBits n d) : HasBits (fun ω => m ω + n ω) d :=
  (hm.succ.mul hn.succ).of_le fun ω => by rw [Nat.add_mul, Nat.mul_add]; omega

theorem pow (h : HasBits n d) (k : ℕ) : HasBits (fun ω => n ω ^ k) d := by
  induction k with
  | zero => exact const 1
  | succ k ih => exact ih.mul h

end HasBits

namespace Definable

/-! ## Changing the parameters, the bounds and the input -/

theorem pull (h : Definable e P ν x d g) (φ : Ω' → Ω) (hφ : PTree e' fun ω => e (φ ω)) :
    Definable e' (fun ω => P (φ ω)) ν (fun ω => x (φ ω)) (fun ω => d (φ ω)) fun ω => g (φ ω) :=
  let ⟨_, c, uniform, decides, cost⟩ := h
  ⟨_, c, uniform.pull φ hφ, fun ω => decides (φ ω), fun ω => cost (φ ω)⟩

theorem congr (h : Definable e P ν x d g) (iff : ∀ ω, Q ω ↔ P ω) : Definable e Q ν x d g :=
  (funext fun ω => propext (iff ω) : Q = P) ▸ h

/-- The bounds matter only up to a constant factor. -/
theorem mono (h : Definable e P ν x d g) (hd : BigO d d') (hg : ∃ c, ∀ ω, g ω ≤ c * g' ω) : Definable e P ν x d' g' := by
  obtain ⟨F, c, uniform, decides, cost⟩ := h
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := hg
  refine ⟨F, c * (a + 1 + b), uniform, decides, fun ω s => (cost ω s).trans ?_⟩
  have nodes : d ω + 1 ≤ (a + 1 + b) * (d' ω + 1) := by have := ha ω; grind
  have bits : g ω ≤ (a + 1 + b) * g' ω := (hb ω).trans (Nat.mul_le_mul_right _ (by omega))
  exact (Nat.mul_le_mul_left c (Nat.add_le_add (Nat.mul_le_mul_left s nodes) bits)).trans_eq (by ring)

theorem of_le (h : Definable e P ν x d g) (hd : ∀ ω, d ω ≤ d' ω) (hg : ∀ ω, g ω ≤ g' ω) : Definable e P ν x d' g' :=
  h.mono (.of_le hd) ⟨1, fun ω => by simpa using hg ω⟩

/-- The bits of the input `x` may themselves be computed, by formulas, from another input `y`. -/
theorem subst {y : Ω → κ → Bool} (h : Definable e P ν x d g)
    (hx : Definable (ext e fun _ => ι) (fun p => x p.1 p.2 = true) ν (fun p => y p.1) (fun p => d p.1) fun p => g p.1) :
    Definable e P ν y d g := by
  obtain ⟨F, c, uniform, decides, cost⟩ := h
  obtain ⟨G, c', uniform', decides', cost'⟩ := hx
  refine ⟨fun ω => (F ω).subst fun i => G ⟨ω, i⟩, c + c', uniform.subst uniform', fun ω γ => ?_, fun ω s => ?_⟩
  · have bit : ∀ (v : F2) (b : Bool), (v = 1 ↔ b = true) → v = ofBit b := by decide
    rw [Expr.eval_subst _ (fun i => ofBit (x ω i)) _ fun i γ => bit _ _ (decides' ⟨ω, i⟩ γ)]
    exact decides ω γ
  · rw [Nat.add_mul]
    exact (Expr.cost_subst_le _ fun i => cost' ⟨ω, i⟩ s).trans (Nat.add_le_add_right (cost ω s) _)

/-! ## Atoms and connectives -/

theorem of_pdec (h : PDec e P) : Definable e P ν x d g := by
  classical
  exact ⟨fun ω => .const (decide (P ω)), 0, .bit (.decide h), fun ω γ => by simp, by simp⟩

theorem lookup {i : Ω → ι} (hi : PTime e i) : Definable e (fun ω => x ω (i ω) = true) ν x d g :=
  ⟨fun ω => .var (i ω), 0, .var hi, fun ω γ => by simp, by simp⟩

protected theorem not (h : Definable e P ν x d g) : Definable e (fun ω => ¬P ω) ν x d g := by
  obtain ⟨F, c, uniform, decides, cost⟩ := h
  have flip : ∀ v : F2, 1 + v = 1 ↔ ¬v = 1 := by decide
  refine ⟨fun ω => 1 + F ω, c + 1, .add .one uniform, fun ω γ => (flip _).trans (not_congr (decides ω γ)), fun ω s => ?_⟩
  have := cost ω s
  simp only [Expr.cost_add, Expr.cost_one, Nat.add_mul, Nat.mul_add s] at this ⊢
  omega

protected theorem and (hP : Definable e P ν x d g) (hQ : Definable e Q ν x d g) :
    Definable e (fun ω => P ω ∧ Q ω) ν x d g := by
  obtain ⟨F, c, uniform, decides, cost⟩ := hP
  obtain ⟨G, c', uniform', decides', cost'⟩ := hQ
  refine ⟨fun ω => F ω * G ω, c + c' + 1, uniform.mul uniform',
    fun ω γ => F2.mul_eq_one_iff.trans (and_congr (decides ω γ) (decides' ω γ)), fun ω s => ?_⟩
  have := And.intro (cost ω s) (cost' ω s)
  simp only [Expr.cost_mul, Nat.add_mul, Nat.mul_add s] at this ⊢
  omega

protected theorem imp (hP : Definable e P ν x d g) (hQ : Definable e Q ν x d g) :
    Definable e (fun ω => P ω → Q ω) ν x d g :=
  (hP.and hQ.not).not.congr fun _ => by simp

protected theorem or (hP : Definable e P ν x d g) (hQ : Definable e Q ν x d g) :
    Definable e (fun ω => P ω ∨ Q ω) ν x d g :=
  (hP.not.imp hQ).congr fun _ => or_iff_not_imp_left

protected theorem iff (hP : Definable e P ν x d g) (hQ : Definable e Q ν x d g) :
    Definable e (fun ω => P ω ↔ Q ω) ν x d g :=
  ((hP.imp hQ).and (hQ.imp hP)).congr fun _ => iff_iff_implies_and_implies

/-- The formulas for `P` need exist only where the short data satisfy `Q`. -/
theorem guard (hQ : PDec e Q)
    (h : Definable (sub e Q) (fun p => P p.1) ν (fun p => x p.1) (fun p => d p.1) fun p => g p.1) :
    Definable e (fun ω => Q ω ∧ P ω) ν x d g := by
  classical
  obtain ⟨F, c, uniform, decides, cost⟩ := h
  refine ⟨fun ω => if q : Q ω then F ⟨ω, q⟩ else 0, c,
    .branch hQ (uniform.congr fun p => by simp [p.2]) (Uniform.zero.congr fun p => by simp [p.2]),
    fun ω γ => ?_, fun ω s => ?_⟩ <;> by_cases q : Q ω
  · simpa [q] using decides ⟨ω, q⟩ γ
  · simp [q]
  · simpa [q] using cost ⟨ω, q⟩ s
  · simp [q]

/-- A case distinction on the short data. -/
theorem branch (hQ : PDec e Q)
    (yes : Definable (sub e Q) (fun p => P p.1) ν (fun p => x p.1) (fun p => d p.1) fun p => g p.1)
    (no : Definable (sub e fun ω => ¬Q ω) (fun p => P p.1) ν (fun p => x p.1) (fun p => d p.1) fun p => g p.1) :
    Definable e P ν x d g :=
  ((guard hQ yes).or (guard hQ.not no)).congr fun ω => by by_cases q : Q ω <;> simp [q]

/-! ## Quantifiers -/

section
variable {P : Ω → ℕ → Prop}

/-- A universal quantifier is a product, with one level for each bit of the bound. -/
theorem forall_lt (hn : BTime e n) (short : HasBits n d)
    (h : Definable (ext e fun _ => Binary ℕ) (fun p => P p.1 p.2.val) ν (fun p => x p.1) (fun p => d p.1) fun p => g p.1) :
    Definable e (fun ω => ∀ i < n ω, P ω i) ν x d g := by
  obtain ⟨F, c, uniform, decides, cost⟩ := h
  obtain ⟨c', le⟩ := short
  refine ⟨fun ω => .prodRange (n ω) fun i => F ⟨ω, ⟨i⟩⟩, c' + c, .prodRange hn uniform, fun ω γ => ?_, fun ω s => ?_⟩
  · simp only [Expr.eval_prodRange]
    induction n ω with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, F2.mul_eq_one_iff, Nat.forall_lt_succ_right]
      exact and_congr ih (decides ⟨ω, ⟨k⟩⟩ γ)
  · refine (Expr.cost_prodRange_le (c := c * (s * (d ω + 1) + g ω)) (le ω) fun i _ => cost ⟨ω, ⟨i⟩⟩ s).trans ?_
    grind

theorem exists_lt (hn : BTime e n) (short : HasBits n d)
    (h : Definable (ext e fun _ => Binary ℕ) (fun p => P p.1 p.2.val) ν (fun p => x p.1) (fun p => d p.1) fun p => g p.1) :
    Definable e (fun ω => ∃ i < n ω, P ω i) ν x d g :=
  (forall_lt (P := fun ω i => ¬P ω i) hn short h.not).not.congr fun _ => by simp

end

section
variable {ρ : Type} [Finite ρ] {P : ρ → Ω → Prop}

theorem forall_finite (h : ∀ r, Definable e (P r) ν x d g) : Definable e (fun ω => ∀ r, P r ω) ν x d g := by
  have list (l : List ρ) : Definable e (fun ω => ∀ r ∈ l, P r ω) ν x d g := by
    induction l with
    | nil => exact (of_pdec (.const True)).congr (by simp)
    | cons r l ih => exact ((h r).and ih).congr (by simp)
  have := Coded.ofFinite ρ
  exact (list (allOf ρ)).congr (by simp)

theorem exists_finite (h : ∀ r, Definable e (P r) ν x d g) : Definable e (fun ω => ∃ r, P r ω) ν x d g :=
  (forall_finite fun r => (h r).not).not.congr fun _ => by simp

end

end Definable

end SizeDepth
