import SecretSBoxes.Basic
import Shared.Complexity.Circuit.Boolean

/-!
# Circuits of size polynomial in `N`

A circuit of this size can try all words, and can compute any function of a constant number of words. The size of a
circuit is never worked out by hand. Lean reads it off the construction, and `poly_in_N` checks that it is polynomial.
-/

namespace SecretSBoxes
open Complexity

/-- `s w` is at most a fixed power of `N`. -/
def PolyInN (s : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ w ≥ 1, s w ≤ N w ^ c

namespace PolyInN
variable {s t : ℕ → ℕ}

theorem words : PolyInN fun w => N w := ⟨1, fun _ _ => (pow_one _).ge⟩

theorem bits : PolyInN fun w => w := ⟨1, fun _ _ => Nat.lt_two_pow_self.le.trans (pow_one _).ge⟩

theorem const (k : ℕ) : PolyInN fun _ => k :=
  ⟨k, fun _ hw => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos hw) k)⟩

theorem mul : PolyInN s → PolyInN t → PolyInN fun w => s w * t w
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, fun w hw => (Nat.mul_le_mul (ha w hw) (hb w hw)).trans (pow_add _ _ _).ge⟩

theorem pow (k : ℕ) : PolyInN s → PolyInN fun w => s w ^ k
  | ⟨a, ha⟩ => ⟨a * k, fun w hw => (Nat.pow_le_pow_left (ha w hw) k).trans (pow_mul _ _ _).ge⟩

theorem add : PolyInN s → PolyInN t → PolyInN fun w => s w + t w
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b + 1, fun w hw =>
    calc s w + t w ≤ N w ^ (a + b) + N w ^ (a + b) :=
          Nat.add_le_add ((ha w hw).trans (Nat.pow_le_pow_right (N_pos w) (by omega)))
            ((hb w hw).trans (Nat.pow_le_pow_right (N_pos w) (by omega)))
      _ = N w ^ (a + b) * 2 := by omega
      _ ≤ N w ^ (a + b) * N w := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hw)⟩

/-- The number of samples is polynomial. -/
theorem floor_rpow (ρ : ℝ) : PolyInN fun w => ⌊(N w : ℝ) ^ ρ⌋₊ :=
  ⟨⌈ρ⌉₊, fun w _ => Nat.floor_le_of_le <| by
    rw [Nat.cast_pow (N w), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_N w) (Nat.le_ceil ρ)⟩

end PolyInN

/-- Proves `PolyInN` of an expression in `w`, `N`, and the lengths and cardinalities of tuples of words. -/
macro "poly_in_N" : tactic => `(tactic| (
  try simp only [↓card_word, len_fun, len_prod, len_F2, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  repeat' with_reducible first
    | assumption | exact PolyInN.const _ | exact PolyInN.bits | exact PolyInN.words
    | apply PolyInN.add | apply PolyInN.mul | apply PolyInN.pow))

/-! ## Deciding properties -/

variable {X Y I : Type} [Bits X] [Bits Y] [Fintype I] {s t : ℕ} {P Q : X → Prop}

open Classical in
/-- The bit that records whether `p` holds. -/
noncomputable def truth (p : Prop) : F2 := if p then 1 else 0

theorem truth_eq (p : Prop) [Decidable p] : truth p = if p then 1 else 0 := by unfold truth; congr

@[simp] theorem truth_eq_one {p : Prop} : truth p = 1 ↔ p := by by_cases h : p <;> simp [truth, h]

/-- A circuit of size `s` decides `P`. -/
def Decides (P : X → Prop) (s : ℕ) : Prop := HasCirc (fun x => truth (P x)) s

namespace Decides

theorem hasCirc (h : Decides P s) : HasCirc (fun x => truth (P x)) s := h

theorem congr (h : Decides P s) (same : ∀ x, Q x ↔ P x) : Decides Q s := h.hasCirc.congr fun x => by rw [same]

theorem comp {f : Y → X} (h : Decides P s) (hf : HasCirc f t) : Decides (fun y => P (f y)) (s + t) := h.hasCirc.comp hf

/-- Any property of a short string can be looked up in a table. -/
theorem by_table [Faithful X] [Fintype X] (P : X → Prop) : Decides P (Fintype.card X * (len X + 2 * len F2)) :=
  HasCirc.table _

theorem eq [Faithful Y] {f g : X → Y} (hf : HasCirc f s) (hg : HasCirc g t) :
    Decides (fun x => f x = g x) (s + t + 2 * len Y) := by
  classical exact hf.eqTest hg

theorem connective (op : Prop → Prop → Prop) (hP : Decides P s) (hQ : Decides Q t) :
    Decides (fun x => op (P x) (Q x)) (s + t + 1) :=
  (HasCirc.op (fun a b => truth (op (a = 1) (b = 1))) hP hQ).congr fun x => by simp

theorem all {P : I → X → Prop} (h : ∀ i, Decides (P i) s) : Decides (fun x => ∀ i, P i x) (Fintype.card I * (s + 1)) :=
  (HasCirc.prod Finset.univ fun i _ => (h i).hasCirc).congr fun x => by
    classical exact (truth_eq _).trans (F2.prod_eq_ite _ _ (by simp))

theorem any {P : I → X → Prop} (h : ∀ i, Decides (P i) s) :
    Decides (fun x => ∃ i, P i x) (Fintype.card I * (s + 2) + 1) :=
  have not {Q : X → Prop} {t : ℕ} (hQ : Decides Q t) : Decides (fun x => ¬Q x) (t + 1) :=
    connective (fun p _ => ¬p) (Q := fun _ => True) (t := 0) hQ (IsProj.const _).hasCirc
  (not (all fun i => not (h i))).congr fun x => by simp

/-- A circuit can try a list of candidates and output one that passes its test. -/
theorem select [Zero Y] {good : X → Y → Prop} {candidate : I → X → Y}
    (test : ∀ i, Decides (fun x => good x (candidate i x)) s) (compute : ∀ i, HasCirc (candidate i) t) :
    ∃ A : X → Y, HasCirc A (Fintype.card I * (s + t + 3 * len Y)) ∧ ∀ x, (∃ i, good x (candidate i x)) → good x (A x) := by
  classical
  suffices ∀ L : Finset I, ∃ A : X → Y, HasCirc A (L.card * (s + t + 3 * len Y)) ∧
      ∀ x, (∃ i ∈ L, good x (candidate i x)) → good x (A x) by simpa using this Finset.univ
  intro L
  induction L using Finset.induction with
  | empty => exact ⟨fun _ => 0, (IsProj.const 0).hasCirc, by simp⟩
  | insert i L new ih =>
    obtain ⟨A, size, finds⟩ := ih
    refine ⟨_, ((test i).hasCirc.ite (compute i) size).mono ?_, fun x some => ?_⟩
    · rw [Finset.card_insert_of_notMem new, Nat.succ_mul L.card]
      omega
    · by_cases passes : good x (candidate i x)
      · simpa [passes]
      · simpa [passes] using finds x (by simpa [passes] using some)

end Decides

/-- Rearranging bits takes no gates. -/
theorem wires (f : X → Y) (h : IsProj f := by fun_prop) : HasCirc f 0 := h.hasCirc

/-! ## Searching for a word -/

variable {w : ℕ}

/-- The common value of the candidates that pass a test. -/
noncomputable def pick {I : Type} (passes : I → Prop) (value : I → Word w) : Word w :=
  fun t => truth (∃ i, passes i ∧ value i t = 1)

theorem pick_eq {I : Type} {passes : I → Prop} {value : I → Word w} {v : Word w} (some : ∃ i, passes i)
    (all : ∀ i, passes i → value i = v) : pick passes value = v := funext fun t => by
  have same : (∃ i, passes i ∧ value i t = 1) ↔ v t = 1 :=
    ⟨fun ⟨i, ok, one⟩ => all i ok ▸ one, fun one => some.imp fun i ok => ⟨ok, all i ok ▸ one⟩⟩
  rw [pick, same, truth_eq, ← F2.eq_ite]

theorem pick_circuit {passes : I → X → Prop} (test : ∀ i, Decides (passes i) s) (value : I → X → Word w)
    (free : ∀ i, IsProj (value i)) : HasCirc (fun x => pick (passes · x) (value · x)) (w * (Fintype.card I * (s + 5) + 1)) :=
  (HasCirc.pi_const fun t : Fin w => Decides.hasCirc <| .any fun i => .connective And (test i) <|
    .eq (wires _ ((IsProj.apply t).comp (free i))) (wires _ (.const (1 : F2)))).mono (by simp [add_assoc])

/-- The table that sends `v` to the word `v'` with `graph v v'`, if there is exactly one. -/
noncomputable def tabulate (graph : Word w → Word w → Prop) : Table w := fun v => pick (graph v) fun v' => v'

theorem tabulate_eq {graph : Word w → Word w → Prop} {f : Table w} (right : ∀ v v', graph v v' ↔ f v = v') :
    tabulate graph = f :=
  funext fun v => pick_eq ⟨_, (right v _).2 rfl⟩ fun v' h => ((right v v').1 h).symm

theorem tabulate_circuit {graph : X → Word w → Word w → Prop} (test : ∀ v v', Decides (graph · v v') s) :
    HasCirc (fun x => tabulate (graph x)) (N w * (w * (N w * (s + 5) + 1))) :=
  (HasCirc.pi_const fun v => pick_circuit (test v) (fun v' _ => v') fun _ => .const _).mono (by rw [card_word])

end SecretSBoxes
