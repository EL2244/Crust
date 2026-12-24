import Mathlib
import Shared.Cryptography.Noise.Elimination
import Shared.Complexity.Circuit.Bool

/-!
# Counting the gates of linear algebra

Every reduction in the paper is a short formula. Its steps are operations of linear algebra over `F₂`, in dimension at most `n`,
and calls of given circuits with at most `S` gates. Each step costs `O(n⁵ + S)` gates. The exponent never matters; the paper has 3.

The tactic `circuit [h₁, h₂]` proves `HasCirc f (K * (n ^ 5 + S))`, for a numeral `K`, by following the formula for `f`. Here `h₁` and
`h₂` bound the circuits that `f` calls. The bounds on the dimensions and on those circuits are left to `omega`.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Cryptography.Noise Matrix
open Fintype (card)

variable {X Y Z ι ι' κ κ' : Type} [Bits X] [Bits Y] [Bits Z] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem isProj_of : IsProj fun A : ι → κ → F2 => of A := IsProj.id (α := ι → κ → F2)

/-- `f` is computed in `k` steps, each of them linear algebra in dimension `n` or a circuit with `S` gates. -/
structure Steps (n S k : ℕ) (f : X → Y) : Prop where
  hasCirc : HasCirc f (k * (n ^ 5 + S))

namespace Steps
variable {n S j k l m : ℕ}

theorem le {f : X → Y} (h : Steps n S k f) (le : k ≤ l) : HasCirc f (l * (n ^ 5 + S)) :=
  h.hasCirc.mono (Nat.mul_le_mul_right _ le)

theorem wiring {f : X → Y} (h : IsProj f) : Steps n S 0 f := ⟨h.hasCirc⟩

theorem rewire {f : X → Y} {g : Y → Z} (hg : IsProj g) (hf : Steps n S k f) : Steps n S k fun x => g (f x) :=
  ⟨hg.comp_circ hf.hasCirc⟩

theorem call {f : X → Y} {g : Y → Z} {s : ℕ} (hg : HasCirc g s) (le : s ≤ S) (hf : Steps n S k f) :
    Steps n S (k + 1) fun x => g (f x) :=
  ⟨(hg.comp hf.hasCirc).mono (by rw [add_mul]; omega)⟩

theorem pair {f : X → Y} {g : X → Z} (hf : Steps n S k f) (hg : Steps n S l g) : Steps n S (k + l) fun x => (f x, g x) :=
  ⟨(hf.hasCirc.prodMk hg.hasCirc).mono (add_mul ..).ge⟩

private theorem pow_le (e : ℕ) (h : 1 ≤ e ∧ e ≤ 5 := by decide) : n ^ e ≤ n ^ 5 := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · rw [Nat.zero_pow (by omega)]; exact Nat.zero_le _
  · exact Nat.pow_le_pow_right pos h.2

private theorem le_pow {a : ℕ} (ha : a ≤ n) : a ≤ n ^ 5 := ha.trans (by simpa using pow_le (n := n) 1)

private theorem mul_le_pow {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) : a * b ≤ n ^ 5 :=
  (Nat.mul_le_mul ha hb).trans (by simpa [sq] using pow_le (n := n) 2)

theorem fst {f : X → Y × Z} (hf : Steps n S k f) : Steps n S k fun x => (f x).1 := rewire IsProj.id.fst hf

theorem snd {f : X → Y × Z} (hf : Steps n S k f) : Steps n S k fun x => (f x).2 := rewire IsProj.id.snd hf

theorem reindex {f : X → ι → Y} {r : ι' → ι} (hf : Steps n S k f) : Steps n S k fun x => f x ∘ r :=
  rewire (IsProj.pi fun i => IsProj.apply (r i)) hf

theorem append {a b : ℕ} {f : X → Fin a → Y} {g : X → Fin b → Y} (hf : Steps n S k f) (hg : Steps n S l g) :
    Steps n S (k + l) fun x => Fin.append (f x) (g x) :=
  rewire (IsProj.id.fst.append IsProj.id.snd) (hf.pair hg)

theorem of {f : X → ι → κ → F2} (hf : Steps n S k f) : Steps n S k fun x => Matrix.of (f x) := rewire isProj_of hf

theorem transpose {f : X → Matrix ι κ F2} (hf : Steps n S k f) : Steps n S k fun x => (f x)ᵀ :=
  rewire (IsProj.transpose .id) hf

theorem submatrix {f : X → Matrix ι κ F2} {r : ι' → ι} {c : κ' → κ} (hf : Steps n S k f) :
    Steps n S k fun x => (f x).submatrix r c :=
  rewire (g := fun A : Matrix ι κ F2 => A.submatrix r c) (IsProj.submatrix r c .id) hf

theorem addBit {f g : X → F2} (hf : Steps n S k f) (hg : Steps n S l g) (pos : 1 ≤ n) :
    Steps n S (k + l + 1) fun x => f x + g x :=
  ⟨(HasCirc.op (· + ·) hf.hasCirc hg.hasCirc).mono (by have := le_pow pos; simp only [add_mul]; omega)⟩

theorem mulBit {f g : X → F2} (hf : Steps n S k f) (hg : Steps n S l g) (pos : 1 ≤ n) :
    Steps n S (k + l + 1) fun x => f x * g x :=
  ⟨(hf.hasCirc.mul hg.hasCirc).mono (by have := le_pow pos; simp only [add_mul]; omega)⟩

theorem addVec {f g : X → ι → F2} (hf : Steps n S k f) (hg : Steps n S l g) (hι : card ι ≤ n) :
    Steps n S (k + l + 1) fun x => f x + g x :=
  ⟨(ringCirc_F2.addVec hf.hasCirc hg.hasCirc).mono (by have := le_pow hι; simp only [add_mul]; omega)⟩

theorem dot {f g : X → ι → F2} (hf : Steps n S k f) (hg : Steps n S l g) (hι : card ι ≤ n) :
    Steps n S (k + l + 2) fun x => f x ⬝ᵥ g x :=
  ⟨(ringCirc_F2.dotProduct hf.hasCirc hg.hasCirc).mono (by have := le_pow hι; simp only [add_mul]; omega)⟩

theorem mulVec {f : X → Matrix ι κ F2} {g : X → κ → F2} (hf : Steps n S k f) (hg : Steps n S l g) (hι : card ι ≤ n)
    (hκ : card κ ≤ n) : Steps n S (k + l + 2) fun x => f x *ᵥ g x :=
  ⟨(ringCirc_F2.mulVec hf.hasCirc hg.hasCirc).mono (by have := mul_le_pow hι hκ; simp only [add_mul, mul_assoc]; omega)⟩

theorem vecMul {f : X → ι → F2} {g : X → Matrix ι κ F2} (hf : Steps n S k f) (hg : Steps n S l g) (hι : card ι ≤ n)
    (hκ : card κ ≤ n) : Steps n S (l + k + 2) fun x => f x ᵥ* g x := by
  simpa only [mulVec_transpose] using hg.transpose.mulVec hf hκ hι

theorem addMatrix {f g : X → Matrix ι κ F2} (hf : Steps n S k f) (hg : Steps n S l g) (hι : card ι ≤ n) (hκ : card κ ≤ n) :
    Steps n S (k + l + 2) fun x => f x + g x :=
  ⟨(ringCirc_F2.matrixAdd hι hκ hf.hasCirc hg.hasCirc).mono (by have := pow_le (n := n) 3; simp only [add_mul]; omega)⟩

theorem mul {f : X → Matrix ι κ F2} {g : X → Matrix κ κ' F2} (hf : Steps n S k f) (hg : Steps n S l g) (hι : card ι ≤ n)
    (hκ : card κ ≤ n) (hκ' : card κ' ≤ n) : Steps n S (k + l + 2) fun x => f x * g x :=
  ⟨(ringCirc_F2.matrixMul hι hκ hκ' hf.hasCirc hg.hasCirc).mono (by have := pow_le (n := n) 3; simp only [add_mul]; omega)⟩

/-- Gaussian elimination. -/
theorem inverse [DecidableEq ι] [DecidableEq κ] {f : X → Matrix ι κ F2} (hf : Steps n S k f) (hι : card ι ≤ n)
    (hκ : card κ ≤ n) : Steps n S (k + 21) fun x => generalizedInverse (f x) :=
  ⟨((hasCirc_generalizedInverse ringCirc_F2 (IsProj.op (fun x _ => x⁻¹) .id .id) hι hκ).comp hf.hasCirc).mono
    (by simp only [add_mul]; omega)⟩

/-- A choice between two values, by a test for equality. -/
theorem ite [Faithful Y] [DecidableEq Y] {a b : X → Y} {f g : X → Z} (ha : Steps n S j a) (hb : Steps n S k b)
    (hf : Steps n S l f) (hg : Steps n S m g) (hY : len Y ≤ n ^ 5) (hZ : len Z ≤ n ^ 5) :
    Steps n S (j + k + l + m + 5) fun x => if a x = b x then f x else g x :=
  ⟨((ha.hasCirc.decideEq hb.hasCirc).ifThenElse hf.hasCirc hg.hasCirc).mono (by simp only [add_mul]; omega)⟩

theorem len_bit (pos : 1 ≤ n) : len F2 ≤ n ^ 5 := by simpa using le_pow pos

theorem len_vector (hι : card ι ≤ n) : len (ι → F2) ≤ n ^ 5 := by simpa using le_pow hι

theorem len_matrix (hι : card ι ≤ n) (hκ : card κ ≤ n) : len (Matrix ι κ F2) ≤ n ^ 5 :=
  show len (ι → κ → F2) ≤ _ by simpa using mul_le_pow hι hκ

end Steps

/-- Bounds the size of a formula of linear algebra that calls the given circuits. -/
syntax "circuit" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| circuit) => `(tactic| circuit [])
  | `(tactic| circuit [$hs,*]) => do
    let calls ← hs.getElems.foldlM (fun t h => `(tactic| first | $t:tactic | apply Steps.call $h)) (← `(tactic| fail))
    `(tactic| (
      apply Steps.le
      · repeat' first
          | (refine Steps.wiring ?_; fun_prop)
          | with_reducible first
            | $calls:tactic | apply Steps.pair | apply Steps.mulVec | apply Steps.vecMul | apply Steps.dot
            | apply Steps.transpose | apply Steps.submatrix | apply Steps.inverse | apply Steps.append | apply Steps.of
            | apply Steps.reindex | apply Steps.ite | apply Steps.fst | apply Steps.snd
          | with_reducible_and_instances first
            | apply Steps.addBit | apply Steps.addVec | apply Steps.addMatrix | apply Steps.mulBit | apply Steps.mul
            | apply Steps.len_bit | apply Steps.len_vector | apply Steps.len_matrix
          | ((try simp only [Fintype.card_fin, Fintype.card_sum]); omega)
      · decide))

end AlekhnovichSize
