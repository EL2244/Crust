import DecodingToLWE.Preliminaries.Programs.Rules

/-! # Formulas of small depth

The garbled program must be short, and it evaluates a formula in a number of passes that is exponential in the depth. So
decryption is written as a formula over the field with two elements, in which long sums and products are balanced trees.

The inputs are a ciphertext `ct` and a key `x`. The key consists of *segments* `x j`, with values in `Seg`. -/

noncomputable section
namespace DecodingToLWE
local notation "𝔽" => ZMod 2
variable {Ct J Seg I : Type} [Layout Ct] {d e k : ℕ}

/-- `φ` is one bit of the ciphertext, or a constant. So it needs no gates. -/
def IsBit (φ : Ct → 𝔽) : Prop := ∀ B, Fn B φ 1

theorem IsBit.const (a : 𝔽) : IsBit fun _ : Ct => a := fun _ => Fn.const

theorem IsBit.of_wire {φ : Ct → 𝔽} (h : ∀ {B}, Fn B φ 0) : IsBit φ := fun _ => Prog.le h (Nat.zero_le 1)

/-- A function has a formula of depth `d`. A leaf is a bit of the ciphertext, and one segment of the key decides which. -/
inductive Shallow : ℕ → (Ct → (J → Seg) → 𝔽) → Prop
  | const {d : ℕ} (a : 𝔽) : Shallow d fun _ _ => a
  | leaf {d : ℕ} (j : J) (φ : Seg → Ct → 𝔽) : (∀ v, IsBit (φ v)) → Shallow d fun ct x => φ (x j) ct
  | add {d : ℕ} {f h} : Shallow d f → Shallow d h → Shallow (d + 1) fun ct x => f ct x + h ct x
  | mul {d : ℕ} {f h} : Shallow d f → Shallow d h → Shallow (d + 1) fun ct x => f ct x * h ct x

/-- Induction on a list by cutting it in halves. -/
theorem halving (P : ℕ → List I → Prop) (nil : P 0 []) (one : ∀ i, P 0 [i])
    (append : ∀ k K L, P k K → P k L → P (k + 1) (K ++ L)) : ∀ k L, L.length ≤ 2 ^ k → P k L
  | 0, [], _ => nil
  | 0, [i], _ => one i
  | 0, _ :: _ :: _, h => by simp at h
  | k + 1, L, h => by
    rw [← List.take_append_drop (2 ^ k) L]
    exact append _ _ _ (halving P nil one append k _ (List.length_take_le _ _))
      (halving P nil one append k _ (by rw [List.length_drop]; rw [pow_succ] at h; omega))

namespace Shallow
variable {f h : Ct → (J → Seg) → 𝔽}

theorem le (hf : Shallow d f) (le : d ≤ e) : Shallow e f := by
  induction hf generalizing e with
  | const a => exact .const a
  | leaf j φ bit => exact .leaf j φ bit
  | add _ _ left right =>
    obtain _ | e := e
    exacts [by omega, (left (by omega)).add (right (by omega))]
  | mul _ _ left right =>
    obtain _ | e := e
    exacts [by omega, (left (by omega)).mul (right (by omega))]

theorem congr (hf : Shallow d f) (same : ∀ ct x, h ct x = f ct x) : Shallow d h := funext₂ same ▸ hf

/-- A formula on the first part of a ciphertext is one on the whole. -/
theorem fst {Ct' : Type} [Layout Ct'] (hf : Shallow d f) : Shallow d fun (ct : Ct × Ct') x => f ct.1 x := by
  induction hf with
  | const a => exact .const a
  | leaf j φ bit => exact .leaf j (fun v (ct : Ct × Ct') => φ v ct.1) fun v B => (Prog.call (bit v B) Fn.id.fst).le (by omega)
  | add _ _ left right => exact left.add right
  | mul _ _ left right => exact left.mul right

theorem sub (hf : Shallow d f) (hh : Shallow d h) : Shallow (d + 1) fun ct x => f ct x - h ct x :=
  (hf.add hh).congr fun _ _ => CharTwo.sub_eq_add _ _

theorem ite (p : Prop) [Decidable p] (hf : Shallow d f) (hh : Shallow d h) :
    Shallow d fun ct x => if p then f ct x else h ct x := by
  by_cases q : p <;> simpa only [q, ite_true, ite_false]

/-- Any function of one bit is a constant, or adds a constant. -/
theorem map (hf : Shallow d f) (φ : 𝔽 → 𝔽) : Shallow (d + 1) fun ct x => φ (f ct x) := by
  refine (ite (φ 0 = φ 1) (.const (φ 0)) (hf.add (.const (φ 0)))).congr fun ct x => ?_
  rcases (by decide : ∀ u : 𝔽, u = 0 ∨ u = 1) (f ct x) with value | value <;> rw [value]
  · exact (by decide : ∀ u v : 𝔽, u = if u = v then u else 0 + u) _ _
  · exact (by decide : ∀ u v : 𝔽, v = if u = v then u else 1 + u) _ _

/-- A sum of `2 ^ k` terms adds `k` to the depth. -/
theorem sum {f : I → Ct → (J → Seg) → 𝔽} {T : Finset I} (terms : ∀ i ∈ T, Shallow d (f i)) (few : T.card ≤ 2 ^ k) :
    Shallow (d + k) fun ct x => ∑ i ∈ T, f i ct x := by
  obtain ⟨⟨L⟩, _⟩ := T
  exact halving (fun k L => (∀ i ∈ L, Shallow d (f i)) → Shallow (d + k) fun ct x => (L.map fun i => f i ct x).sum)
    (fun _ => .const 0) (fun i h => by simpa using h)
    (fun k K L left right h => ((left fun i hi => h i (by simp [hi])).add (right fun i hi => h i (by simp [hi]))).congr (by simp))
    k L few terms

end Shallow
end DecodingToLWE
