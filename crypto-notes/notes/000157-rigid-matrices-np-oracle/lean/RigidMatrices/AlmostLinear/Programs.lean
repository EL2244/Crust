import RigidMatrices.AlmostLinear.Moderate
import RigidMatrices.AlmostLinear.Runs
import RigidMatrices.AlmostLinear.Stack
import RigidMatrices.Universal.Margin

/-!
# Straight-line programs

`Yields p e d s X` says that the verifier knows a program of about `2 ^ e` steps which pushes `X` on the stack `s`. The
rules of this file turn formulas into such programs. If there are fewer than `K` steps, the result is verifiable.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Filter Finset Matrix

variable (p : ℕ) {Γ : Type} [Context Γ] {e e' n : Γ → ℕ} {d : ℕ} {s s' : ∀ γ : Γ, List (IntMatrix (logOrder γ))}
  {X Y Z : ∀ γ : Γ, IntMatrix (logOrder γ)}

/-- On the inputs that leave it `Room`, a known program of `2 ^ e · polylog(N)` steps turns the stack `s` into `s'`. Its
numbers have polylog(N) bits. -/
def Turns (e : Γ → ℕ) (Room : Γ → Prop) (s s' : ∀ γ : Γ, List (IntMatrix (logOrder γ))) : Prop :=
  ∃ (c : ℕ) (L : Γ → ℕ) (P : ∀ γ : Γ, Program p (logOrder γ)), Accessible L ∧ HasExponent e L ∧ Known P ∧
    ∀ γ, Room γ → Transforms ((logOrder γ + 2) ^ c) (L γ) (P γ) (s γ) (s' γ)

/-- Such a program pushes `X` on the stack `s`, if `d` more registers are free. -/
structure Yields (e : Γ → ℕ) (d : ℕ) (s : ∀ γ : Γ, List (IntMatrix (logOrder γ)))
    (X : ∀ γ : Γ, IntMatrix (logOrder γ)) : Prop where
  moderate : Moderate X
  pushes : Turns p e (fun γ => (s γ).length + d ≤ 32) s fun γ => X γ :: s γ

variable {p}

namespace Turns

variable {Room Room' : Γ → Prop}

theorem mono (h : Turns p e Room s s') (follows : ∀ γ, Room' γ → Room γ) : Turns p e Room' s s' :=
  let ⟨c, L, P, hL, short, known, transforms⟩ := h
  ⟨c, L, P, hL, short, known, fun γ room => transforms γ (follows γ room)⟩

theorem trans {s''} : Turns p e Room s s' → Turns p e Room s' s'' → Turns p e Room s s''
  | ⟨c, L, P, _, short, _, first⟩, ⟨c', L', P', _, short', _, second⟩ =>
    ⟨c + c', fun γ => L γ + L' γ, fun γ => andThen (L γ) (P γ) (P' γ), by checkable, AtMost.add short short',
      by checkable, fun γ room => .andThen ((first γ room).mono (Nat.pow_le_pow_right (by omega) (by omega)))
        ((second γ room).mono (Nat.pow_le_pow_right (by omega) (by omega)))⟩

/-- A single step, which computes `Z`. -/
theorem step (S : ∀ γ : Γ, Step p (logOrder γ)) (moderate : Moderate Z)
    (h : ∀ γ b, Room γ → Small b (Z γ) → Transforms b 1 (fun _ => S γ) (s γ) (s' γ))
    (hS : Accessible S := by checkable) : Turns p e Room s s' :=
  let ⟨c, small⟩ := moderate
  ⟨c, fun _ => 1, fun γ _ => S γ, .const, AtMost.const, by checkable, fun γ room => h γ _ room (small γ)⟩

/-- A loop. All passes are padded to one length, so that the verifier can tell to which pass a step belongs. -/
theorem loop [Fact p.Prime] (s : ∀ γ : Γ, ℕ → List (IntMatrix (logOrder γ)))
    (body : Turns p (fun x : Σ γ, Fin (n γ) => e' x.1) (fun x => Room x.1)
      (fun x => s x.1 x.2) fun x => s x.1 (x.2 + 1))
    (total : HasExponent e fun γ => 2 ^ e' γ * n γ) (hn : Accessible n) (he : Accessible fun γ => 2 ^ e' γ) :
    Turns p e Room (fun γ => s γ 0) fun γ => s γ (n γ) := by
  obtain ⟨c, L, P, _, short, _, body⟩ := body
  obtain ⟨l, short⟩ := short.le_pow
  let T (γ : Γ) := 2 ^ e' γ * (logOrder γ + 2) ^ l
  let pass (γ : Γ) (i t : ℕ) : Step p (logOrder γ) :=
    if h : i < n γ then stopAfter (L ⟨γ, i, h⟩) (P ⟨γ, i, h⟩) t else .copy
  refine ⟨c, fun γ => T γ * n γ, fun γ t => pass γ (t / T γ) (t % T γ), by checkable, ?_, by checkable,
    fun γ room => .loop (P := pass γ) fun i lt => ?_⟩
  · exact (AtMost.mul_right (b := fun γ : Γ => (logOrder γ + 2) ^ l) total (by checkable)).of_le _
      fun _ => (Nat.mul_right_comm ..).le
  · exact ((body ⟨γ, i, lt⟩ room).stopAfter (short _)).congr fun _ _ => dite_eq_left lt

end Turns

namespace Yields

theorem congr (h : Yields p e d s X) (same : ∀ γ, Y γ = X γ) : Yields p e d s Y := (funext same : Y = X) ▸ h

variable [Fact p.Prime]

/-- An input of the program. -/
theorem described (F : ∀ γ : Γ, Description p (logOrder γ)) (hF : Accessible F := by checkable) :
    Yields p e d s fun γ => integers (F γ).value :=
  have moderate := Moderate.of_small (fun γ => logOrder γ + 2 * p + 1) fun γ => (F γ).small
  ⟨moderate, .step (fun γ => push ⟨0, 0, 0, 0, 0, F γ⟩) moderate fun _ _ _ small =>
    .push small fun _ _ => by simp [Assignment.eval]⟩

/-- The matrix at depth `i` of the stack. -/
theorem copy (i : Register) (moderate : Moderate X)
    (there : ∀ γ, (s γ)[i.val]? = some (X γ) := by exact fun _ => rfl) : Yields p e d s X :=
  ⟨moderate, .step (fun _ => push (.copy i)) moderate fun γ _ _ small =>
    .push small fun _ top => (Assignment.eval_copy ..).trans (top i _ (there γ))⟩

/-- An instruction, applied to the results of two programs. The second finds the first result on the stack. -/
theorem instruction (α β δ : Γ → ℤ) (h : Yields p e (d + 2) s X) (h' : Yields p e (d + 1) (fun γ => X γ :: s γ) Y)
    (moderate : Moderate Z) (value : ∀ γ, α γ • (X γ * Y γ) + β γ • X γ + δ γ • Y γ = Z γ)
    (hα : Accessible α := by checkable) (hβ : Accessible β := by checkable) (hδ : Accessible δ := by checkable) :
    Yields p e (d + 2) s Z := by
  refine ⟨moderate, (h.pushes.trans (h'.pushes.mono fun _ _ => by simp; omega)).trans ?_⟩
  exact .step (fun γ => combine (α γ) (β γ) (δ γ)) moderate fun γ _ _ small => .combine (by omega) small (value γ)

section

variable (h : Yields p e (d + 2) s X)
include h

/-- `X` is kept on the stack while `Y` is computed. -/
theorem bind (h' : Yields p e (d + 1) (fun γ => X γ :: s γ) Y) : Yields p e (d + 2) s Y :=
  instruction (fun _ => 0) (fun _ => 0) (fun _ => 1) h h' h'.moderate (by simp)

theorem add (h' : Yields p e (d + 1) (fun γ => X γ :: s γ) Y) : Yields p e (d + 2) s fun γ => X γ + Y γ :=
  instruction (fun _ => 0) (fun _ => 1) (fun _ => 1) h h' (h.moderate.add h'.moderate) (by simp)

theorem sub (h' : Yields p e (d + 1) (fun γ => X γ :: s γ) Y) : Yields p e (d + 2) s fun γ => X γ - Y γ :=
  instruction (fun _ => 0) (fun _ => 1) (fun _ => -1) h h' (h.moderate.sub h'.moderate) (by simp [sub_eq_add_neg])

theorem mul (h' : Yields p e (d + 1) (fun γ => X γ :: s γ) Y) : Yields p e (d + 2) s fun γ => X γ * Y γ :=
  instruction (fun _ => 1) (fun _ => 0) (fun _ => 0) h h' (h.moderate.mul h'.moderate) (by simp)

/-- A multiple by a power of two. -/
theorem shift (hn : Accessible n := by checkable) (few : Polylog n := by checkable) :
    Yields p e (d + 2) s fun γ => (2 ^ n γ : ℤ) • X γ :=
  instruction (fun _ => 0) (fun γ => (2 ^ n γ : ℕ)) (fun _ => 0) h (copy 0 h.moderate) (h.moderate.shift few) (by simp)

end

/-- A loop. Its body finds the previous value on top of the stack, and the new value replaces it. -/
theorem iterate (Z : ∀ γ : Γ, ℕ → IntMatrix (logOrder γ)) (start : Yields p e (d + 2) s fun γ => Z γ 0)
    (body : Yields p (fun x : Σ γ, Fin (n γ) => e' x.1) (d + 1) (fun x => Z x.1 x.2 :: s x.1) fun x => Z x.1 (x.2 + 1))
    (total : HasExponent e fun γ => 2 ^ e' γ * n γ := by checkable) (hn : Accessible n := by checkable)
    (he : Accessible fun γ => 2 ^ e' γ := by checkable) : Yields p e (d + 2) s fun γ => Z γ (n γ) where
  moderate := by
    obtain ⟨⟨k, first⟩, k', later⟩ := And.intro start.moderate body.moderate
    refine ⟨k + k', fun γ => Fin.cases (motive := fun i : Fin (n γ + 1) => Small _ (Z γ i)) ?_ (fun i => ?_) (.last _)⟩
    · exact (first γ).mono (Nat.pow_le_pow_right (by omega) (by omega))
    · exact (later ⟨γ, i⟩).mono (Nat.pow_le_pow_right (by omega) (by omega))
  pushes := by
    refine start.pushes.trans (.loop (fun γ i => Z γ i :: s γ) ?_ total hn he)
    refine (body.pushes.mono fun _ _ => by simp; omega).trans ?_
    exact .step (fun _ => combine 0 0 1) body.moderate fun _ _ _ small => .combine (by omega) small (by simp)

/-- A sum. Each term is computed with the partial sum on the stack. -/
theorem sum {X : ∀ γ, Fin (n γ) → IntMatrix (logOrder γ)}
    (terms : ∀ Z : ∀ x : Σ γ, Fin (n γ), IntMatrix (logOrder x),
      Yields p (fun x => e' x.1) (d + 2) (fun x => Z x :: s x.1) fun x => X x.1 x.2)
    (total : HasExponent e fun γ => 2 ^ e' γ * n γ := by checkable) (hn : Accessible n := by checkable)
    (he : Accessible fun γ => 2 ^ e' γ := by checkable) (short : PolySize n := by checkable) :
    Yields p e (d + 3) s fun γ => ∑ i, X γ i := by
  obtain ⟨c, small⟩ := (terms fun _ => 0).moderate.partial_sums short
  let Z (γ : Γ) (k : ℕ) := ∑ i : Fin (n γ) with i.val < k, X γ i
  have next (γ) (k : Fin (n γ)) : Z γ (k + 1) = X γ k + Z γ k := by
    rw [← sum_insert (by simp)]
    exact sum_congr (by ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]; omega) fun _ _ => rfl
  refine (iterate (e' := e') Z ((described fun _ => .zero p).congr (by simp [Z])) ?_ total hn he).congr (by simp [Z])
  exact ((terms _).add (Y := fun x => Z x.1 x.2) (copy 1 ⟨c, fun x => small x.1 _⟩)).congr fun x => next x.1 x.2

/-- If a program with fewer than `K` steps computes `X`, then it is verifiable that `m` divides `X`. The margin pays for
the logarithmic factors, once `N` is large. -/
theorem verifiable {P : Γ → Prop} (h : Yields p e 32 (fun _ => []) X) (m : Γ → ℕ)
    (short : ∀ γ, e γ + margin (logOrder γ) ≤ 4 * ((logOrder γ).sqrt + 1)) (same : ∀ γ, P γ ↔ Divides (m γ) (X γ))
    (hm : Accessible m := by checkable) (inNP : InNP P := by checkable) :
    ∃ ν₀, Verifiable p fun γ => ν₀ ≤ logOrder γ ∧ P γ := by
  obtain ⟨c, L, program, _, length, _, transforms⟩ := h.pushes
  obtain ⟨l, length⟩ := length.le_pow
  obtain ⟨ν₀, large⟩ := eventually_atTop.1
    ((eventually_le_margin (n := fun ν => (ν + 2) ^ l) (by checkable)).and (eventually_mul_sqrt_le 12))
  have fits (γ) (le : ν₀ ≤ logOrder γ) : L γ ≤ 2 ^ logRatio (logOrder γ) := by
    obtain ⟨polylog, root⟩ := large _ le
    refine (length γ).trans ((Nat.mul_le_mul_left _ polylog).trans ?_)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right Nat.two_pos (by have := short γ; unfold logRatio; omega)
  have runs (x : {γ : Γ // ν₀ ≤ logOrder γ}) E := (transforms x.1 le_rfl).stopAfter (fits x.1 x.2) E fun _ _ => nofun
  have succeeds (x : {γ : Γ // ν₀ ≤ logOrder γ}) E : Succeeds (m x.1) (stopAfter (L x.1) (program x.1)) E ↔ P x.1 := by
    rw [Succeeds, (runs x E).1 0 (X x.1) rfl, same]
  have verifiable : Verifiable p fun x : {γ : Γ // ν₀ ≤ logOrder γ} => P x.1 :=
    verifiable_of_program (program := fun x : {γ : Γ // ν₀ ≤ logOrder γ} => stopAfter (L x.1) (program x.1))
      (b := fun x => logOrder x + 2 * p + 1 + (logOrder x + 2) ^ c) (m := fun x => m x.1) (by checkable)
      (fun _ => Nat.le_add_right ..) (fun x E => (succeeds x E).1)
      fun x holds => ⟨0, (runs x 0).2 _ (Nat.le_add_left ..) fun _ => .zero, (succeeds x 0).2 holds⟩
  exact ⟨ν₀, (verifiable.andThen (Q := fun γ _ => P γ)).congr fun _ => exists_prop.symm⟩

end Yields

end RigidMatrices.AlmostLinear
