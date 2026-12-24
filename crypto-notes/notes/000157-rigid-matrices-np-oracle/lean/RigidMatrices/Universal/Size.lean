import RigidMatrices.Checking
import RigidMatrices.System
import RigidMatrices.Universal.BitSystem

/-!
# Verifiers with matrix multiplication gates

A gate multiplies two matrices of bits modulo `q`, and counts as `N²` ordinary steps. Since a verifier may guess, we can
hand it a list of correct products and let it look up those that it needs. Such a list is one more kind of system, with
no unknowns, and so the rules for systems apply. `HasSize` takes the place of the paper's circuits with MM gates.
-/

noncomputable section

namespace RigidMatrices

open Finset

variable {q ν : ℕ}

/-- The product over the integers. -/
def bitProduct (A B : BitMatrix ν) (u v : Fin (2 ^ ν)) : ℕ := ∑ t, (A u t).toNat * (B t v).toNat

/-- The values on the wires of one matrix multiplication gate. -/
@[ext] structure Gate (ν : ℕ) where
  (left right : BitMatrix ν)
  result : Square (2 ^ ν) (Fin (2 ^ (ν + 1)))

instance : Data (Gate ν) := .comap fun g => (g.left, g.right, g.result)

/-- The result is the product of the operands, modulo `q`. -/
def Gate.Correct (q : ℕ) (g : Gate ν) : Prop := ∀ u v, g.result u v ≡ bitProduct g.left g.right u v [MOD q]

theorem bitProduct_lt (A B : BitMatrix ν) (u v) : bitProduct A B u v < 2 ^ (ν + 1) :=
  (sum_le_sum (g := fun _ => 1) fun t _ => Nat.mul_le_mul (Bool.toNat_le (A u t)) (Bool.toNat_le (B t v))).trans_lt
    (by simpa using Nat.pow_lt_pow_right (show 1 < 2 by omega) ν.lt_succ_self)

/-- The gate with given operands and the exact product. -/
def Gate.exact (A B : BitMatrix ν) : Gate ν := ⟨A, B, .of fun u v => ⟨_, bitProduct_lt A B u v⟩⟩

theorem Gate.exact_correct (A B : BitMatrix ν) : (Gate.exact A B).Correct q := fun _ _ => rfl

/-- A product over a finite field is a combination of products of bits. The gate `g a b` multiplies the positions where
`X` has the entry `a` by those where `Y` has the entry `b`. -/
theorem Gate.sum_results {K : Type} [Field K] [Fintype K] [DecidableEq K] (char : (q : K) = 0)
    {X Y : Square (2 ^ ν) K} {g : K → K → Gate ν} (correct : ∀ a b, (g a b).Correct q)
    (operands : ∀ a b u v, (g a b).left u v = decide (X u v = a) ∧ (g a b).right u v = decide (Y u v = b)) (u v) :
    ∑ a, ∑ b, a * b * ((g a b).result u v : ℕ) = (X * Y) u v := by
  have entry a b :
      a * b * ((g a b).result u v : ℕ) = ∑ t, if Y t v = b then if X u t = a then a * b else 0 else 0 := by
    rw [CharP.natCast_eq_natCast' K _ ((correct a b u v).of_dvd (ringChar.dvd char)), bitProduct, Nat.cast_sum, mul_sum]
    exact sum_congr rfl fun t _ => by split_ifs <;> simp [*]
  simp only [entry, Matrix.mul_apply, sum_comm (t := (univ : Finset (Fin (2 ^ ν)))) (s := (univ : Finset K))]
  simp

/-- A list of gates is given by its length and its members. -/
def Gate.language (q ν : ℕ) : Language (ℕ × (ℕ → Gate ν)) Unit where
  Solves s _ := ∀ i < s.1, (s.2 i).Correct q
  Fact := {g : Gate ν // g.Correct q}
  dense _ := false
  Contains s _ f := ∃ i < s.1, s.2 i = f.1
  cost := 2 ^ (2 * ν)
  denseCost := 0
  slack := ν

variable {Γ Δ : Type} [Context Γ] [Context Δ] {a e e' n : Γ → ℕ} {P Q : Γ → Prop}

/-- `P` has a verifier of size `2 ^ e · N²`, up to a factor polylog(N). -/
def HasSize (q : ℕ) (e : Γ → ℕ) (P : Γ → Prop) : Prop :=
  Expressible (fun γ => Gate.language q (logOrder γ)) (fun γ => 2 ^ e γ) (fun _ => 0) fun γ _ => P γ

namespace HasSize

theorem congr (h : HasSize q e P) (same : ∀ γ, Q γ ↔ P γ) : HasSize q e Q := Expressible.congr h fun γ _ => same γ

/-- The number of gates is counted up to a factor polylog(N). -/
theorem of_atMost (h : Expressible (fun γ => Gate.language q (logOrder γ)) n (fun _ => 0) fun γ _ => P γ)
    (small : HasExponent e n) : HasSize q e P := by
  obtain ⟨c, le⟩ := small.absorb 0
  exact h.absorb (n := fun γ => (logOrder γ + 2) ^ c) ⟨c, fun _ => le_rfl⟩
    (fun γ => by simpa [Slack.base, Nat.mul_comm] using le γ) (by simp)

theorem mono (h : HasSize q e P) (le : ∀ γ, e γ ≤ e' γ) : HasSize q e' P :=
  Expressible.mono h (fun γ => Nat.pow_le_pow_right Nat.two_pos (le γ)) fun _ => le_rfl

/-- A verifier without gates. -/
theorem of_checkable (h : Checkable (fun γ => e γ + 2 * logOrder γ) P) : HasSize q e P :=
  ExpressibleBy.expressible <| .known <| h.of_le fun _ =>
    (Nat.pow_add ..).trans_le (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))

theorem and (hP : HasSize q e P) (hQ : HasSize q e Q) : HasSize q e fun γ => P γ ∧ Q γ := Expressible.and hP hQ

theorem or (hP : HasSize q e P) (hQ : HasSize q e Q) : HasSize q e fun γ => P γ ∨ Q γ := Expressible.or hP hQ

/-- The second part of a verifier may rely on what the first has checked. -/
theorem andThen {Q : ∀ γ, P γ → Prop} (hP : Checkable (fun γ => 2 * logOrder γ) P)
    (h : HasSize q (fun x : Subtype P => e x.1) fun x => Q x.1 x.2) : HasSize q e fun γ => ∃ p, Q γ p :=
  Exists.imp (fun _ h => .andThen (P := fun γ p _ => Q γ p) (hP.of_le fun _ =>
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right ..))) h) h

/-- Guessing is free. -/
theorem guess {D : Γ → Type} [∀ γ, Data (D γ)] {P : ∀ γ, D γ → Prop} (hD : Guessable .polylog D)
    (h : HasSize q (fun x : Σ γ, D γ => e x.1) fun x => P x.1 x.2) : HasSize q e fun γ => ∃ d, P γ d :=
  Expressible.exists_known (P := fun γ d _ => P γ d) hD h

/-- A loop multiplies the size by its length. -/
theorem all {P : ∀ γ, Fin (n γ) → Prop} (hn : Accessible n) (small : HasExponent a n)
    (h : HasSize q (fun x : Σ γ, Fin (n γ) => e x.1) fun x => P x.1 x.2) :
    HasSize q (fun γ => a γ + e γ) fun γ => ∀ i, P γ i := by
  obtain ⟨c, le⟩ := small
  refine of_atMost (Expressible.all (L := fun γ => Gate.language q (logOrder γ)) (w := fun γ => 2 ^ e γ)
    (v := fun _ => 0) (P := fun γ i _ => P γ i) hn h) ⟨c + 2, fun γ => ?_⟩
  have := Nat.two_pow_pos (a γ)
  have := Nat.two_pow_pos (e γ)
  calc n γ * (2 ^ e γ + 1) ≤ (2 * 2 ^ a γ) * (logOrder γ + 2) ^ c * (2 * 2 ^ e γ) :=
        Nat.mul_le_mul ((le γ).trans (Nat.mul_le_mul_right _ (by dsimp only; omega))) (by omega)
    _ = 2 ^ (a γ + e γ) * ((logOrder γ + 2) ^ c * 2 ^ 2) := by ring
    _ ≤ (2 ^ (a γ + e γ) + 1) * (logOrder γ + 2) ^ (c + 2) := by rw [Nat.pow_add _ c]; gcongr <;> omega

/-- A verifier is run on a computed input. -/
theorem comp (h : HasSize q e P) (g : Δ → Γ) (hg : Accessible g)
    (order : ∀ δ, logOrder (g δ) = logOrder δ := by exact fun _ => rfl) :
    HasSize q (fun δ => e (g δ)) fun δ => P (g δ) := by
  have general (ν : Δ → ℕ) (same : (fun δ => logOrder (g δ)) = ν) :
      Expressible (fun δ => Gate.language q (ν δ)) (fun δ => 2 ^ e (g δ)) (fun _ => 0) fun δ _ => P (g δ) := by
    subst same
    exact Expressible.comp h g hg order
  exact general _ (funext order)

/-- A fixed number of verifiers are run. -/
theorem finite {ι : Type} [Finite ι] {P : ι → Γ → Prop} (h : ∀ i, HasSize q e (P i)) :
    HasSize q e fun γ => ∀ i, P i γ :=
  Expressible.finite (P := fun i γ _ => P i γ) h

/-- One gate. -/
theorem gate {g : ∀ γ : Γ, Gate (logOrder γ)} (hg : Accessible g) : HasSize q e fun γ => (g γ).Correct q := by
  refine .of_equation (fun γ s _ => ∃ i < s.1, s.2 i = g γ) ?_
    (fun γ s _ _ ⟨i, lt, e⟩ solves => by simpa only [e] using solves i lt)
    fun γ _ correct => ⟨⟨g γ, correct⟩, rfl, fun _ _ => id⟩
  simp only [Gate.language, Gate.ext_iff]
  checkable

/-- A product over a fixed finite field takes one gate for each pair of elements. -/
theorem product {K : Type} [Field K] [Fintype K] (char : (q : K) = 0) {X Y Z : ∀ γ : Γ, Square (2 ^ logOrder γ) K}
    (hX : Accessible X) (hY : Accessible Y) (hZ : Accessible Z) : HasSize q e fun γ => X γ * Y γ = Z γ := by
  classical
  refine .congr (P := fun γ => ∃ g : K → K → Gate (logOrder γ), (∀ a b, (g a b).Correct q) ∧
      (∀ a b u v, (g a b).left u v = decide (X γ u v = a) ∧ (g a b).right u v = decide (Y γ u v = b)) ∧
      ∀ u v, ∑ a, ∑ b, a * b * ((g a b).result u v : ℕ) = Z γ u v)
    (guess (by checkable) ((finite fun a => finite fun b => gate (by checkable)).and (of_checkable (by checkable))))
    fun γ => ⟨fun e => ?_, fun ⟨g, correct, operands, e⟩ => ?_⟩
  · let g (a b : K) : Gate (logOrder γ) := .exact ((X γ).map (· = a)) ((Y γ).map (· = b))
    have correct (a b : K) : (g a b).Correct q := Gate.exact_correct _ _
    exact ⟨g, correct, fun _ _ _ _ => ⟨rfl, rfl⟩, e ▸ Gate.sum_results char correct fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  · exact Matrix.ext fun u v => by rw [← e, Gate.sum_results char correct operands]

/-- The verifier without its gates: a check `R` that reads their operands and results from a list. -/
theorem exists_gates (h : HasSize q e P) :
    ∃ (R : ∀ γ : Γ, ℕ × (ℕ → Gate (logOrder γ)) → Prop) (c : ℕ),
      (Checkable (fun x : Σ γ : Γ, ℕ × (ℕ → Gate (logOrder γ)) => e x.1 + 2 * logOrder x.1) fun x => R x.1 x.2) ∧
      (∀ {γ count gates}, R γ (count, gates) → (∀ i < count, (gates i).Correct q) → P γ) ∧
      ∀ {γ count}, (logOrder γ + 2) ^ c * (2 ^ e γ + 1) ≤ count → P γ → ∃ gates : ℕ → Gate (logOrder γ),
        (∀ i, (gates i).Correct q) ∧ ∀ gates', (∀ i < count, gates' i = gates i) → R γ (count, gates') := by
  obtain ⟨c, R, h⟩ := h
  refine ⟨fun γ s => R γ s fun _ => 0, c, ?_, fun r correct => h.sound (X := fun _ => ()) r correct,
    fun {γ count} room p => ?_⟩
  · refine (h.checks.comp
      (fun x : Σ γ : Γ, ℕ × (ℕ → Gate (logOrder γ)) => ⟨x.1, x.2, fun _ => ⟨0, Nat.two_pow_pos _⟩⟩)
      (by checkable)).mono ?_
    simp only [Language.budget, Gate.language, Nat.mul_zero, Nat.add_zero]
    checkable
  obtain ⟨(facts : List {g : Gate (logOrder γ) // g.Correct q}), length, -, ensures⟩ := h.complete (y := fun _ => ()) p
  let padding : {g : Gate (logOrder γ) // g.Correct q} := ⟨_, Gate.exact_correct default default⟩
  refine ⟨fun i => facts[i]?.getD padding, fun i => (facts[i]?.getD padding).2, fun gates same =>
    ensures _ (fun _ => 0) (fun _ => Nat.two_pow_pos _) fun f mem => ?_⟩
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem (l := facts) mem
  have within := lt.trans_le (length.trans room)
  exact ⟨i, within, (same i within).trans (by simp only [List.getElem?_eq_getElem lt]; rfl)⟩

/-- When each gate is multiplied out, the verifier still takes polynomial time. -/
theorem inNP (h : HasSize q e P) (small : Logarithmic e) : InNP P := by
  obtain ⟨R, c, checks, sound, complete⟩ := h.exists_gates
  obtain ⟨d, le⟩ := id small
  have : InNP fun x : Σ γ : Γ, ℕ × (ℕ → Gate (logOrder γ)) => R x.1 x.2 := checks.of_polylog.mono (by checkable)
  refine Checks.congr (P := fun γ => ∃ count < (logOrder γ + 2) ^ c * (2 ^ (d * (logOrder γ + 1)) + 1) + 1,
    ∃ gates, (∀ i < count, (gates i).Correct q) ∧ R γ (count, gates)) (by checkable)
    fun γ => ⟨fun p => ?_, fun ⟨_, _, _, correct, r⟩ => sound r correct⟩
  obtain ⟨gates, correct, r⟩ := complete le_rfl p
  exact ⟨_, Nat.lt_succ_of_le (by grw [le γ]), gates, fun i _ => correct i, r gates fun _ _ => rfl⟩

end HasSize

end RigidMatrices
