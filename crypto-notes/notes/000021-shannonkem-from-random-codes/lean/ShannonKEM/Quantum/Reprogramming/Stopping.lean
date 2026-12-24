import ShannonKEM.Quantum.Reprogramming.QueryMass
/-!
# Runs that stop at a bad classical query

Two sets of oracles that differ only at some classical queries give the same run until one of these
queries is made.
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical Shared.Quantum
variable {I : QuantumInterface} {W Q In : Type} [Fintype Q] [DecidableEq Q]

/-- The instruction makes a classical query in the set `bad`. -/
def Instruction.Hits (bad : I.QuerySet) (s : State W) : Instruction I W Q → Prop
  | .classical (.ask k query _) => bad k (s.wires ∘ query)
  | _ => False

/-- The mean of `f`, if the run ends with the value `c` at its first bad query. -/
def meanUntil (O : I.Oracles) (bad : I.QuerySet) (c : ℝ) (f : State W → ℝ) :
    List (Instruction I W Q) → State W → Ket (Bits Q) → ℝ
  | [] => fun s ψ => normSq ψ * f s
  | i :: l => fun s ψ =>
    if i.Hits bad s then normSq ψ * c else stepMean O (meanUntil O bad c f l) s ψ i

section
variable (O : I.Oracles) (bad : I.QuerySet) {c a : ℝ} {f : State W → ℝ}
  (l : List (Instruction I W Q)) (s : State W) (ψ : Ket (Bits Q))

theorem meanUntil_cons (i) : meanUntil O bad c f (i :: l) s ψ =
    if i.Hits bad s then normSq ψ * c else stepMean O (meanUntil O bad c f l) s ψ i := rfl

theorem meanUntil_empty : meanUntil O (fun _ _ => False) c f l s ψ = mean O f l s ψ := by
  induction l generalizing s ψ with
  | nil => rfl
  | cons i l ih =>
    have : ¬ i.Hits (fun _ _ => False) s := by
      rcases i with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;> exact id
    rw [meanUntil_cons, ite_eq_right this, mean_cons_eq_stepMean, stepMean_congr O i s ψ ih]

theorem le_meanUntil (hc : a ≤ c) (hf : ∀ s, a ≤ f s) :
    normSq ψ * a ≤ meanUntil O bad c f l s ψ := by
  induction l generalizing s ψ with
  | nil => exact mul_le_mul_of_nonneg_left (hf s) (normSq_nonneg ψ)
  | cons i l ih =>
    rw [meanUntil_cons]
    split_ifs
    · exact mul_le_mul_of_nonneg_left hc (normSq_nonneg ψ)
    · exact (stepMean_normSq O i s ψ a).ge.trans (stepMean_mono O i s ψ ih)

theorem meanUntil_smul (z : ℂ) :
    meanUntil O bad c f l s (z • ψ) = ‖z‖ ^ 2 * meanUntil O bad c f l s ψ := by
  induction l generalizing s ψ with
  | nil => simp only [meanUntil, normSq_smul, mul_assoc]
  | cons i l ih =>
    rw [meanUntil_cons, meanUntil_cons]
    split_ifs
    · rw [normSq_smul, mul_assoc]
    · exact stepMean_smul O i s ψ z ih

/-- The probability of a bad query. -/
def hitProb : ℝ := meanUntil O bad 1 (fun _ => 0) l s ψ

theorem hitProb_cons (i) : hitProb O bad (i :: l) s ψ =
    if i.Hits bad s then normSq ψ * 1 else stepMean O (hitProb O bad l) s ψ i := rfl

theorem hitProb_nil : hitProb O bad [] s ψ = 0 := mul_zero _

theorem hitProb_nonneg : 0 ≤ hitProb O bad l s ψ :=
  (mul_zero _).ge.trans (le_meanUntil O bad l s ψ zero_le_one fun _ => le_rfl)

theorem meanUntil_const :
    meanUntil O bad c (fun _ => a) l s ψ = normSq ψ * a + (c - a) * hitProb O bad l s ψ := by
  induction l generalizing s ψ with
  | nil => rw [hitProb_nil, mul_zero, add_zero]; rfl
  | cons i l ih =>
    rw [meanUntil_cons, hitProb_cons]
    split_ifs
    · ring
    · rw [stepMean_congr O i s ψ ih, stepMean_add, stepMean_normSq, stepMean_const_mul]

/-- The union bound. -/
theorem hitProb_le_sum {α : Type} [Fintype α] (B : α → I.QuerySet)
    (cover : ∀ k x, bad k x → ∃ a, B a k x) :
    hitProb O bad l s ψ ≤ ∑ a, hitProb O (B a) l s ψ := by
  induction l generalizing s ψ with
  | nil => simp only [hitProb_nil, Finset.sum_const_zero, le_refl]
  | cons i l ih =>
    by_cases h : ∃ a, i.Hits (B a) s
    · obtain ⟨a, ha⟩ := h
      have total := le_meanUntil O bad (i :: l) s ψ (c := 0) (f := fun _ => 1) le_rfl
        fun _ => zero_le_one
      rw [meanUntil_const] at total
      refine le_trans ?_ (Finset.single_le_sum (f := fun a => hitProb O (B a) (i :: l) s ψ)
        (fun _ _ => hitProb_nonneg ..) (Finset.mem_univ a))
      rw [hitProb_cons O (B a), ite_eq_left ha]
      linarith
    · have miss : ¬ i.Hits bad s := fun hit => h <| by
        rcases i with (_ | _ | _ | _) | _ | _ | _ | _ | _
        case classical.ask => exact cover _ _ hit
        all_goals exact hit.elim
      have sum (t : Finset α) : stepMean O (fun s ψ => ∑ a ∈ t, hitProb O (B a) l s ψ) s ψ i =
          ∑ a ∈ t, hitProb O (B a) (i :: l) s ψ := by
        induction t using Finset.induction_on with
        | empty => simpa using stepMean_normSq O i s ψ 0
        | insert a t ha ih =>
          simp only [Finset.sum_insert ha]
          rw [stepMean_add, ih, hitProb_cons O (B a), ite_eq_right fun hit => h ⟨a, hit⟩]
      rw [hitProb_cons, ite_eq_right miss, ← sum]
      exact stepMean_mono O i s ψ ih

/-- Identical until bad. -/
theorem mean_le_add_hitProb {O₁ O₂ : I.Oracles} (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1)
    (hash₁ : O₁ I.hash = O I.hash) (hash₂ : O₂ I.hash = O I.hash)
    (same : ∀ k x, ¬ bad k x → O₁ k x = O k x ∧ O₂ k x = O k x) :
    mean O₁ f l s ψ ≤ mean O₂ f l s ψ + hitProb O bad l s ψ := by
  induction l generalizing s ψ with
  | nil => rw [hitProb_nil, add_zero]; exact le_rfl
  | cons i l ih =>
    rw [hitProb_cons]
    split_ifs with hit
    · exact ((mean_mono O₁ _ s ψ fun s => (hf s).2).trans_eq (mean_const ..)).trans
        (le_add_of_nonneg_left (mean_nonneg _ _ _ _ fun s => (hf s).1))
    · have eq (K : State W → Ket (Bits Q) → ℝ) : stepMean O₁ K s ψ i = stepMean O K s ψ i ∧
          stepMean O₂ K s ψ i = stepMean O K s ψ i := by
        rcases i with (_ | _ | _ | _) | _ | _ | _ | _ | _
        case classical.ask => simp only [stepMean, Step.run, same _ _ hit, and_self]
        case queries => simp only [stepMean, hash₁, hash₂, and_self]
        all_goals exact ⟨rfl, rfl⟩
      rw [mean_cons_eq_stepMean, mean_cons_eq_stepMean, (eq _).1, (eq _).2, ← stepMean_add]
      exact stepMean_mono O i s ψ ih

end

/-- The probability that `E` makes a classical query in the set `bad`. -/
def QuantumProgram.reaches (E : QuantumProgram I In Unit) (O : I.Oracles) (bad : I.QuerySet)
    (x : Bits In) : ℝ := hitProb O bad E.instructions (.start x) zeroState

theorem QuantumProgram.reaches_le_sum {α : Type} [Fintype α] (E : QuantumProgram I In Unit)
    (O : I.Oracles) {bad : I.QuerySet} (x : Bits In) (B : α → I.QuerySet)
    (cover : ∀ k q, bad k q → ∃ a, B a k q) : E.reaches O bad x ≤ ∑ a, E.reaches O (B a) x :=
  hitProb_le_sum O bad E.instructions (.start x) zeroState B cover

theorem QuantumProgram.abs_accepts_sub_le_reaches (E : QuantumProgram I In Unit) {O O' : I.Oracles}
    {bad : I.QuerySet} (x : Bits In) (hash : O' I.hash = O I.hash)
    (same : ∀ k x, ¬ bad k x → O' k x = O k x) :
    |E.accepts O' x - E.accepts O x| ≤ E.reaches O bad x :=
  abs_sub_le_iff.2
    ⟨sub_le_iff_le_add'.2 (mean_le_add_hitProb O bad _ _ _ (fun _ => by split_ifs <;> norm_num)
      hash rfl fun k x h => ⟨same k x h, rfl⟩),
    sub_le_iff_le_add'.2 (mean_le_add_hitProb O bad _ _ _ (fun _ => by split_ifs <;> norm_num)
      rfl hash fun k x h => ⟨rfl, same k x h⟩)⟩

end ShannonKEM.KEM
