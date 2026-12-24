import Foundations.Notions.Circuits
import Foundations.Circuit.Threshold
import Foundations.Prob.Family

/-! The circuit definitions of the namespace Notions, expressed in the working model. -/

noncomputable section

namespace Pke

variable {ι κ : Type} [Finite ι] [Finite κ]

omit [Finite ι] in
theorem val_gate_last {s : ℕ} (C : Notions.Circuit ι s) (op : F2 → F2 → F2) (a b : Notions.Wire ι s) (x : ι → F2) :
    Notions.Wire.val x ((C.gate op a b).gates x) (.inr (.inr (Fin.last s))) =
      op (a.val x (C.gates x)) (b.val x (C.gates x)) := by
  simp [Notions.Wire.val, Notions.Circuit.gates]

omit [Finite ι] in
theorem val_snoc {s : ℕ} (w : Notions.Wire ι s) (x : ι → F2) (g : Fin s → F2) (b : F2) :
    Notions.Wire.val x (Fin.snoc g b : Fin (s + 1) → F2) (w.map id (Sum.map id Fin.castSucc)) = w.val x g := by
  rcases w with i | c | j <;> simp [Notions.Wire.val]

/-- For a circuit of `Notions` there is a circuit of the working model that has all of its wires. -/
theorem exists_circuit_of_gates {s : ℕ} (C : Notions.Circuit ι s) :
    ∃ T, Circuit (inputs (ι → F2)) s T ∧ ∀ w : Notions.Wire ι s, (fun x => w.val x (C.gates x)) ∈ T := by
  induction C with
  | nil =>
    refine ⟨_, .start, ?_⟩
    rintro (i | c | g)
    exacts [.inl ⟨⟨i, ()⟩, rfl⟩, .inr ⟨c, rfl⟩, g.elim0]
  | gate C op a b ih =>
    obtain ⟨T, hT, h⟩ := ih
    refine ⟨_, hT.gate op (h a) (h b), ?_⟩
    rintro (i | c | g)
    · exact .inr (h (.inl i))
    · exact .inr (h (.inr (.inl c)))
    · induction g using Fin.lastCases with
      | last => exact .inl (funext (val_gate_last C op a b))
      | cast g => exact .inr (by simpa [Notions.Wire.val, Notions.Circuit.gates] using h (.inr (.inr g)))

/-- For a circuit of the working model there is a circuit of `Notions` that has all of its wires. -/
theorem Circuit.exists_gates {s : ℕ} {T : Set ((ι → F2) → F2)} (h : Circuit (inputs (ι → F2)) s T) :
    ∃ C : Notions.Circuit ι s, ∀ u ∈ T, ∃ w : Notions.Wire ι s, ∀ x, u x = w.val x (C.gates x) := by
  induction h with
  | start =>
    refine ⟨.nil, ?_⟩
    rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
    exacts [⟨.inl i.1, fun _ => rfl⟩, ⟨.inr (.inl c), fun _ => rfl⟩]
  | gate op _ ha hb ih =>
    obtain ⟨C, h⟩ := ih
    obtain ⟨wa, ea⟩ := h _ ha
    obtain ⟨wb, eb⟩ := h _ hb
    refine ⟨C.gate op wa wb, ?_⟩
    rintro u (rfl | hu)
    · exact ⟨.inr (.inr (Fin.last _)), fun x => by simp only [val_gate_last, ea, eb]⟩
    · obtain ⟨w, e⟩ := h u hu
      exact ⟨_, fun x => (e x).trans (val_snoc w ..).symm⟩

theorem hasCircuit_iff {f : (ι → F2) → κ → F2} {S : ℕ} : Notions.HasCircuit f S ↔ HasCirc f S := by
  constructor
  · rintro ⟨s, hs, C, out, e⟩
    obtain ⟨T, hT, h⟩ := exists_circuit_of_gates C
    refine ⟨s, hs, T, hT, fun j => ?_⟩
    convert h (out j.1) using 2 with x
    exact e x j.1
  · rintro ⟨s, hs, T, hT, h⟩
    obtain ⟨C, hC⟩ := hT.exists_gates
    choose out e using fun k => hC _ (h ⟨k, ()⟩)
    exact ⟨s, hs, C, out, fun x k => e k x⟩

omit [Finite ι] [Finite κ] in
theorem hasCircuit_mono {f : (ι → F2) → κ → F2} {S S' : ℕ} (h : Notions.HasCircuit f S) (le : S ≤ S') :
    Notions.HasCircuit f S' := h.imp fun _ => .imp_left (·.trans le)

/-- The case of circuits whose output is a single bit. -/
theorem hasCircuit_unit_iff {f : (ι → F2) → F2} {S : ℕ} :
    Notions.HasCircuit (fun x (_ : Unit) => f x) S ↔ HasCirc f S :=
  hasCircuit_iff.trans ⟨(IsProj.apply ()).comp_circ, fun h => (HasCirc.pi_const fun _ => h).mono (by simp)⟩

theorem prob_eq {Ω : Type} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) : (Notions.prob E : ℝ) = (unif Ω).pr E := by
  classical
  rw [pr_unif, Notions.prob, Crypto.Pr_uniform_eq_card]
  push_cast
  congr!

theorem prob_le_iff {Ω : Type} [Fintype Ω] [Nonempty Ω] {E : Ω → Prop} {s : ℕ} :
    Notions.prob E ≤ 1 / s ↔ (unif Ω).pr E ≤ 1 / s := by
  rw [← Rat.cast_le (K := ℝ), prob_eq]
  push_cast
  rfl

/-- The advantage of a test whose output is a single bit. -/
theorem abs_prob_sub_le_iff {Ω Ω' : Type} [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω'] {X : Ω → Unit → F2}
    {Y : Ω' → Unit → F2} {S : ℕ} :
    |Notions.prob (fun ω => X ω = 1) - Notions.prob fun ω => Y ω = 1| ≤ 1 / S ↔
      |((unif Ω).pr fun ω => X ω () = 1) - (unif Ω').pr fun ω => Y ω () = 1| ≤ 1 / S := by
  have one (b : Unit → F2) : b = 1 ↔ b () = 1 := ⟨fun e => congrFun e (), fun e => funext fun _ => e⟩
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  simp only [prob_eq, one]

theorem indistinguishable_iff {Ω Ω' : Type} [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω'] {X : Ω → κ → F2}
    {Y : Ω' → κ → F2} {S : ℕ} : Notions.Indistinguishable X Y S ↔ law X ≈[S, 1 / S] law Y := by
  constructor
  · intro h D hD
    exact abs_prob_sub_le_iff.1 (h (fun a _ => D a) (hasCircuit_unit_iff.2 hD))
  · intro h A hA
    exact abs_prob_sub_le_iff.2 (h (fun a => A a ()) (hasCircuit_unit_iff.1 hA))

omit [Finite κ] in
theorem indistinguishable_mono {Ω Ω' : Type} [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω'] {X : Ω → κ → F2}
    {Y : Ω' → κ → F2} {S S' : ℕ} (h : Notions.Indistinguishable X Y S) (pos : 0 < S') (le : S' ≤ S) :
    Notions.Indistinguishable X Y S' := fun A hA =>
  (h A (hasCircuit_mono hA le)).trans (one_div_le_one_div_of_le (Nat.cast_pos.2 pos) (Nat.cast_le.2 le))

/-- Every threshold formula is computed by a layered threshold circuit. -/
theorem hasThr_of_threshold {m d : ℕ} (φ : Notions.Threshold ι m d) :
    HasThr (fun x : ι → F2 => φ.val x) (d + 1) ((m + 1) ^ d) := by
  induction φ with
  | leaf i c =>
    refine ThresholdGate.hasThr (m := 0) ⟨fun _ x => i.elim 0 x, fun _ => c, 1, fun _ => ?_, fun x => ?_⟩
    · cases i with
      | none => exact const_mem_inputs 0
      | some i => exact .inl ⟨⟨i, ()⟩, rfl⟩
    · have : ∀ b : F2, b = if 1 ≤ (Finset.univ.filter fun _ : Fin 1 => b = 1).card then 1 else 0 := by decide
      exact this _
  | @gate d θ g ih =>
    have top : HasThr (fun y : Fin m → F2 => if θ.val ≤ (Finset.univ.filter fun j => y j = 1).card then (1 : F2) else 0)
        1 (m + 1) := by
      refine ThresholdGate.hasThr ⟨Fin.cons (fun _ => 0) fun j y => y j, 0, θ, fun j => ?_, fun y => ?_⟩
      · induction j using Fin.cases with
        | zero => exact const_mem_inputs 0
        | succ j => exact .inl ⟨⟨j, ()⟩, rfl⟩
      · simp [threshold, Fin.card_filter_univ_succ']
    have args := HasThr.pi (f := fun x j => (g j).val x) ih
    refine ((top.mono le_rfl (Nat.le_self_pow d.succ_ne_zero _)).comp (args.mono le_rfl ?_)).mono (by omega) le_rfl
    rw [Fintype.card_fin, pow_succ']
    exact Nat.mul_le_mul_right _ m.le_succ

/-- The layered threshold circuit for a threshold formula whose variables are split into two groups. -/
theorem hasThr_elim {m d : ℕ} (φ : Notions.Threshold (ι ⊕ κ) m d) :
    HasThr (fun p : (ι → F2) × (κ → F2) => φ.val (Sum.elim p.1 p.2)) (d + 1) ((m + 1) ^ d) :=
  (hasThr_of_threshold φ).comp_proj (by fun_prop)

open Crypto.PolyBd in
/-- Raising a polynomial bound to a fixed power gives a function that is again polynomially bounded. -/
theorem exists_pow_add_pow_le (c k d : ℕ) : ∃ c', ∀ n, (n ^ c + c + k) ^ d ≤ n ^ c' + c' := le_canon (by poly_bd)

/-- Threshold formulas with constant depth and polynomial fan-in are computed by layered threshold circuits
of polynomial size. -/
theorem exists_hasThr_of_threshold {F : Notions.Family} {c d : ℕ}
    (φ : ∀ n, Notions.Threshold (Fin (n + n)) (n ^ c + c) d) (h : ∀ n z, F n z = (φ n).val z) :
    ∃ c', ∀ n, HasThr (F n) (d + 1) (n ^ c' + c') :=
  (exists_pow_add_pow_le c 1 d).imp fun _ le n => ((hasThr_of_threshold (φ n)).mono le_rfl (le n)).congr (h n)

/-- The curried form of a family of `Notions`. -/
def curryFamily (F : Notions.Family) : Family := fun n k x => F n (Fin.append k x)

theorem expSecure_of_exponentiallySecure {F : Notions.Family} (h : Notions.ExponentiallySecure F) :
    ∃ q > 0, ExpSecure (curryFamily F) q := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q, hq, h.mono fun n hn => ?_⟩
  have := indistinguishable_iff.1 hn
  rwa [Nat.cast_pow, Nat.cast_ofNat] at this

theorem thrFamily_of_threshold {F : Notions.Family} {c d : ℕ}
    (φ : ∀ n, Notions.Threshold (Fin (n + n)) (n ^ c + c) d) (h : ∀ n z, F n z = (φ n).val z) :
    ∃ c', ThrFamily (curryFamily F) (d + 1) c' :=
  (exists_hasThr_of_threshold φ h).imp fun _ h n =>
    (h n).comp_proj (f := fun p : (Fin n → F2) × (Fin n → F2) => Fin.append p.1 p.2) (by fun_prop)

end Pke
