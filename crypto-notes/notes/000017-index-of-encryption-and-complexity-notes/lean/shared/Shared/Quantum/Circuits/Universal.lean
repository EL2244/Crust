import Shared.Quantum.Circuits.Uniform
import Shared.Quantum.Circuits.Conditions
import Shared.Complexity.PolyTime.Circuit.Netlist

/-! # Quantum polynomial time has circuits of polynomial size

A uniform algorithm writes a different circuit for each input. One circuit serves for all inputs of a length: for each step, and
each instruction that might stand there, it applies that instruction if the classical machine has written it. -/

noncomputable section
namespace Shared.Quantum
open Matrix Function Complexity Cryptography
variable {X ι : Type} [Bits X] [Fintype ι] [DecidableEq ι] {s t q B : ℕ}

/-! ## Operators that depend on the input -/

open Classical in
/-- One circuit of size `s` applies `U x` to the qubits `ι` whenever its other qubits hold the bits of `x`. -/
def AppliesByInput (U : X → Op (ι → Bool)) (s : ℕ) : Prop :=
  ∃ V, (∀ x, V (toBools x) = U x) ∧ Implementable standardGates (selectedBy V) s s s

namespace AppliesByInput
variable {U U' : X → Op (ι → Bool)}

protected theorem congr (h : AppliesByInput U s) (e : ∀ x, U x = U' x) : AppliesByInput U' s := funext e ▸ h

theorem mono (h : AppliesByInput U s) (le : s ≤ t) : AppliesByInput U t := by
  classical exact h.imp fun _ hV => ⟨hV.1, hV.2.mono le le le⟩

protected theorem one : AppliesByInput (fun _ : X => (1 : Op (ι → Bool))) s := by
  classical exact ⟨fun _ => 1, fun _ => rfl, Implementable.one.congr selectedBy_one.symm⟩

protected theorem mul (h : AppliesByInput U s) (h' : AppliesByInput U' t) : AppliesByInput (fun x => U x * U' x) (t + s) := by
  classical
  obtain ⟨V, e, hV⟩ := h
  obtain ⟨V', e', hV'⟩ := h'
  exact ⟨fun c => V c * V' c, fun x => congrArg₂ _ (e x) (e' x),
    ((hV.mul hV').congr (selectedBy_mul V V')).mono (by omega) (by omega) (by omega)⟩

theorem conditional {p : X → Bool} (hp : HasCirc p s) (c : ℕ × List ℕ) :
    AppliesByInput (fun x => if p x then gateAt B (numberedGate c.1) c.2 else 1) (16 * s + 59) := by
  classical
  obtain e | ⟨w, e⟩ := gateAt_cases B (numberedGate c.1) c.2 <;> rw [e]
  · exact AppliesByInput.one.congr fun _ => (ite_self _).symm
  obtain ⟨F, hF, eF⟩ := exists_circuit_on_bools hp
  have same : ∀ b : Bool, decide ((if b then 1 else 0 : F2) = 1) = b := by decide
  have test : HasCirc (fun c => F c ()) s := (IsProj.apply (δ := fun _ : Idx Bool => Bool) ()).comp_circ hF
  exact ⟨_, fun x => if_congr (iff_of_eq (congrArg (· = true) ((congrFun (eF x) ()).trans (same (p x))))) rfl rfl,
    (implementable_conditional_gate (numberedGate_mem c.1) w test).mono le_rfl (by omega) le_rfl⟩

/-- Trying every instruction of a finite set. -/
theorem choice (instruction : X → ℕ × List ℕ) (J : Finset (ℕ × List ℕ))
    (tests : ∀ c ∈ J, HasCirc (fun x => decide (instruction x = c)) s) :
    AppliesByInput (fun x => if instruction x ∈ J then gateAt B (numberedGate (instruction x).1) (instruction x).2 else 1)
      (J.card * (16 * s + 59)) := by
  induction J using Finset.induction_on with
  | empty => exact AppliesByInput.one.congr (by simp)
  | insert c J hc ih =>
    rw [Finset.card_insert_of_notMem hc, Nat.succ_mul]
    exact ((conditional (tests c (Finset.mem_insert_self c J)) c).mul (ih fun c h => tests c (Finset.mem_insert_of_mem h))).congr
      fun x => by by_cases e : instruction x = c <;> simp [e, hc]

/-- Starting from |0…0⟩ and measuring. -/
theorem hasQCirc (h : AppliesByInput U s) {ν : X → Law (ι → Bool)} (hν : ∀ x E, (ν x).pr E = outcomeProb (U x *ᵥ zeros) E) :
    HasQCirc standardGates .classical ν (s + Fintype.card ι + s) := by
  classical
  obtain ⟨V, e, hV⟩ := h
  let out : Idx (ι → Bool) ↪ Idx X ⊕ ι := ⟨fun j => .inr j.1, by rintro ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩ h; cases h; rfl⟩
  have state (c : Idx X → Bool) : IsState (selectedBy V *ᵥ inputState c zeros) :=
    (hV.isUnitary invertibleGates_standardGates.unitary).isState_mulVec ((isState_ket c).sideBySide isState_zeros)
  have run (c : Idx X → Bool) : selectedBy V *ᵥ inputState c zeros = sideBySide (ket c) (V c *ᵥ zeros) := by
    ext z
    rw [selectedBy_mulVec]
    by_cases h : z ∘ Sum.inl = c <;> simp [inputState, sideBySide, ket_apply, h, mulVec, dotProduct]
  have same : ∀ b : Bool, decide ((if b then 1 else 0 : F2) = 1) = b := by decide
  have read (z : ι → Bool) : toBools z = fun j => z j.1 := funext fun j => same (z j.1)
  refine hasQCirc_iff.2 ⟨fun c => (state c).law.map (· ∘ out),
    hV.hasQCircuit Advice.permits_zeros out (fun c E => (Law.pr_map ..).trans (IsState.pr_law ..)) le_rfl,
    fun x => Law.ext_pr fun v => ?_⟩
  simp only [Law.pr_map, IsState.pr_law, hν, read]
  rw [run, e]
  exact outcomeProb_sideBySide_right (isState_ket _) _ fun z => (fun j : Idx (ι → Bool) => z j.1) = v

end AppliesByInput

/-! ## The same qubits for all inputs -/

/-- The instructions that can have an effect on `q` qubits. -/
def effectiveCode (q : ℕ) (code : List ((ℕ ⊕ Empty) × List ℕ)) : List (ℕ × List ℕ) :=
  (code.filter fun c => c.2.length ≤ 3 ∧ ∀ i ∈ c.2, i < q).map fun c => (c.1.elim (fun k => k) fun _ => 0, c.2)

theorem codeOp_effectiveCode (le : q ≤ B) (code : List ((ℕ ⊕ Empty) × List ℕ)) :
    codeOp numberedGate B (effectiveCode q code) = onWires (Fin.castLEEmb le) (codeOp (Sum.elim numberedGate Empty.elim) q code) := by
  induction code with
  | nil => exact (onWires_one _).symm
  | cons c code ih =>
    obtain ⟨k | ⟨⟨⟩⟩, l⟩ := c
    have step : onWires (Fin.castLEEmb le) (gateAt q (numberedGate k) l) =
        if l.length ≤ 3 ∧ ∀ i ∈ l, i < q then gateAt B (numberedGate k) l else 1 := by
      by_cases h : ∃ w : Fin (numberedGate k).arity ↪ Fin q, l = List.ofFn fun i => (w i).val
      · obtain ⟨w, rfl⟩ := h
        rw [gateAt_ofFn, onWires_onWires, ite_eq_left (by simp [(standardGates_subset_gatesOn (numberedGate_mem k)).1])]
        exact (gateAt_ofFn _ _).symm
      · rw [show gateAt q (numberedGate k) l = 1 from dite_eq_right h, onWires_one]
        refine (ite_eq_right_iff.2 fun valid => dite_eq_right fun ⟨w, e⟩ => h ?_).symm
        exact ⟨⟨fun i => ⟨w i, valid.2 _ (e ▸ List.mem_ofFn.2 ⟨i, rfl⟩)⟩, fun _ _ h => w.injective (Fin.ext (Fin.mk.inj h))⟩, e⟩
    rw [codeOp, onWires_mul, ← ih]
    refine Eq.trans ?_ (congrArg _ step.symm)
    unfold effectiveCode
    split_ifs with valid
    · rw [List.filter_cons_of_pos (by exact decide_eq_true valid)]; rfl
    · rw [List.filter_cons_of_neg (by exact fun h => valid (of_decide_eq_true h)), Matrix.mul_one]

/-- An instruction with at most three qubits, in which all numbers are below `B`. -/
def smallInstruction (j : Fin B × Fin 4 × Fin B × Fin B × Fin B) : ℕ × List ℕ :=
  (j.1.val, [j.2.2.1.val, j.2.2.2.1.val, j.2.2.2.2.val].take j.2.1.val)

/-- Which instruction stands at which step. -/
def instructionTable (B : ℕ) (code : List (ℕ × List ℕ)) (j : Fin B × Fin B × Fin 4 × Fin B × Fin B × Fin B) : Bool :=
  decide (code.getD j.1.val (0, []) = smallInstruction j.2)

theorem appliesByInput_codeOp {code : X → List (ℕ × List ℕ)} (short : ∀ x, (code x).length ≤ B)
    (small : ∀ x, ∀ c ∈ code x, c.1 < B ∧ c.2.length ≤ 3 ∧ ∀ i ∈ c.2, i < B)
    (table : HasCirc (fun x => instructionTable B (code x)) s) :
    AppliesByInput (fun x => codeOp numberedGate B (code x)) (B * (4 * B ^ 4 * (16 * s + 59))) := by
  obtain ⟨J, card, mem⟩ : ∃ J : Finset (ℕ × List ℕ), J.card ≤ 4 * B ^ 4 ∧ ∀ c, c ∈ J ↔ ∃ j, smallInstruction (B := B) j = c :=
    ⟨Finset.univ.image (smallInstruction (B := B)), Finset.card_image_le.trans_eq (by simp; ring),
      fun c => by simp only [Finset.mem_image, Finset.mem_univ, true_and]⟩
  have listed (x : X) : ∀ c ∈ code x, c ∈ J := by
    rintro ⟨k, l⟩ hc
    obtain ⟨hk, length, wires⟩ := small x _ hc
    obtain ⟨w, rfl⟩ : ∃ w : List (Fin B), w.map Fin.val = l := ⟨l.pmap Fin.mk wires, by simp [List.map_pmap]⟩
    refine (mem _).2 ⟨(⟨k, hk⟩, ⟨w.length, by simp at length; omega⟩, w.getD 0 ⟨k, hk⟩, w.getD 1 ⟨k, hk⟩, w.getD 2 ⟨k, hk⟩), ?_⟩
    rcases w with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩
    exacts [rfl, rfl, rfl, rfl, by simp at length; omega]
  suffices all : ∀ t ≤ B, AppliesByInput (fun x => codeOp numberedGate B ((code x).take t)) (t * (4 * B ^ 4 * (16 * s + 59))) from
    (all B le_rfl).congr fun x => by rw [List.take_of_length_le (short x)]
  intro t ht
  induction t with
  | zero => exact AppliesByInput.one
  | succ t ih =>
    have step := (AppliesByInput.choice (B := B) (s := s) (fun x => (code x).getD t (0, [])) J fun c hc => by
      obtain ⟨j, rfl⟩ := (mem c).1 hc
      exact (IsProj.apply ((⟨t, ht⟩ : Fin B), j)).comp_circ table).mono (Nat.mul_le_mul_right _ card)
    rw [Nat.succ_mul]
    refine (step.mul (ih (Nat.le_of_lt ht))).congr fun x => ?_
    rw [List.take_add_one, codeOp_append, List.getD_eq_getElem?_getD]
    refine congrArg (· * _) ?_
    rcases e : (code x)[t]? with _ | c
    · exact ite_eq_right_iff.2 fun _ => dite_eq_right fun ⟨_, h⟩ =>
        Nat.zero_ne_one ((congrArg List.length h).trans List.length_ofFn)
    · exact (ite_eq_left (listed x c (List.mem_of_getElem? e))).trans (codeOp_singleton _ c).symm

/-! ## The theorem -/

/-- **An algorithm in quantum polynomial time has circuits of polynomial size,** without quantum advice. So security against
circuits over the standard gates includes security against uniform quantum attackers. -/
theorem QPT.hasQCirc {X Y : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Coded (X n)] [∀ n, Coded (Idx (X n))] [∀ n, Bits (Y n)]
    [∀ n, Coded (Y n)] [∀ n, Coded (Idx (Y n))] {f : ∀ n, X n → Law (Y n)} (h : QPT f) (bounded : Bounded enc X := by ptime)
    (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime) :
    ∃ c, ∀ n, HasQCirc standardGates .classical (f n) (poly c n) := by
  obtain ⟨⟨qubits, written, output⟩, ⟨hq : PolyTime qubits, hw : PolyTime written,
    ho : PolyTime fun p : (Σ n, X n) × List Bool => output p.1 p.2⟩, correct⟩ := h
  obtain ⟨code, hcode, eq⟩ : ∃ code : (Σ n, X n) → List (ℕ × List ℕ), PolyTime code ∧
      ∀ p, code p = effectiveCode (qubits p) (written p) := ⟨fun p => effectiveCode (qubits p) (written p), by polytime, fun _ => rfl⟩
  -- One polynomial bounds the number of qubits, the number of gates and their names.
  have weight : PolyTime fun p => qubits p + (code p).length + ((code p).map fun c => c.1).sum + 1 := by polytime
  obtain ⟨B, hB, large⟩ : ∃ B : ℕ → ℕ, PolyTime B ∧ ∀ p, qubits p + (code p).length + ((code p).map fun c => c.1).sum + 1 ≤ B p.1 := by
    obtain ⟨b, hb, le⟩ := PBound.exists_forall_le (e := enc) weight.ptime.pbound bounded
    obtain ⟨c, -, hc⟩ := hb.exists_le_poly (t := fun n => n) 0
    exact ⟨fun n => poly c n, by polytime, fun p => (le p).trans (hc _)⟩
  have time := hB.ptime
  obtain ⟨c₁, table⟩ := PolyTime.hasCirc (f := fun n (x : X n) => instructionTable (B n) (code ⟨n, x⟩)) (by polytime) hX
  obtain ⟨c₂, finish⟩ := PolyTime.hasCirc (Y := Y)
    (f := fun n (p : X n × (Fin (B n) → Bool)) => output ⟨n, p.1⟩ ((List.ofFn p.2).take (qubits ⟨n, p.1⟩))) (by polytime)
    (by ptime) hY
  have bound₁ : PBound enc fun n => poly c₁ n := PTime.pbound (by ptime)
  have bound₂ : PBound enc fun n => poly c₂ n := PTime.pbound (by ptime)
  have gates := time.pbound.mul (((PBound.const 4).mul (time.pbound.pow 4)).mul (((PBound.const 16).mul bound₁).add (.const 59)))
  obtain ⟨c, -, hc⟩ := (((((gates.add time.pbound).add gates).add (((PBound.const 9).mul bound₂).add
    ((PBound.const 2).mul hY.idx.pbound_card))).add ((PBound.const 4).mul hX.idx.pbound_card)).add
    ((PBound.const 2).mul time.pbound)).exists_le_poly (t := fun n => n) 0
  refine ⟨c, fun n => ?_⟩
  have fits (x : X n) : qubits ⟨n, x⟩ + (code ⟨n, x⟩).length + ((code ⟨n, x⟩).map fun c => c.1).sum + 1 ≤ B n := large ⟨n, x⟩
  have state (x : X n) : IsState (codeOp numberedGate (B n) (code ⟨n, x⟩) *ᵥ zeros) :=
    (isUnitary_codeOp (fun k => invertibleGates_standardGates.unitary _ (numberedGate_mem k)) _).isState_mulVec isState_zeros
  have small (x : X n) (c) (hc : c ∈ code ⟨n, x⟩) : c.1 < B n ∧ c.2.length ≤ 3 ∧ ∀ i ∈ c.2, i < B n := by
    have name : c.1 ≤ ((code ⟨n, x⟩).map fun c => c.1).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hc)
    have := fits x
    obtain ⟨c', kept, e⟩ := List.mem_map.1 (eq _ ▸ hc : c ∈ effectiveCode _ _)
    have valid : c.2.length ≤ 3 ∧ ∀ i ∈ c.2, i < qubits ⟨n, x⟩ := e ▸ of_decide_eq_true (List.mem_filter.1 kept).2
    exact ⟨by omega, valid.1, fun i hi => by have := valid.2 i hi; omega⟩
  have run := (appliesByInput_codeOp (fun x => by have := fits x; omega) small (table n)).hasQCirc fun x => (state x).pr_law
  refine ((run.bind_withInput toffoliHadamard_subset_standardGates ((finish n).hasQCirc
    toffoliHadamard_subset_standardGates)).mono (le_of_eq_of_le ?_ (hc n))).congr fun x => Law.ext_pr fun y => ?_
  · simp only [len_fun, len_bool, Fintype.card_fin, Nat.mul_one]; rfl
  have le : qubits ⟨n, x⟩ ≤ B n := by have := fits x; omega
  have start : (zeros : Ket (Fin (B n) → Bool)) = embedKet (Fin.castLEEmb le) (fun _ => false) zeros := funext fun z => by
    rw [embedKet, zeros_eq_one_apply, zeros_eq_one_apply, ← onWires_one (Fin.castLEEmb le)]; rfl
  have front (z : Fin (B n) → Bool) : (List.ofFn z).take (qubits ⟨n, x⟩) = List.ofFn (z ∘ Fin.castLEEmb le) :=
    List.ext_getElem (by simpa using le) fun _ _ _ => by rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]; rfl
  refine (correct ⟨n, x⟩ _).trans (Eq.trans ?_
    ((state x).pr_law fun z => output ⟨n, x⟩ ((List.ofFn z).take (qubits ⟨n, x⟩)) = y).symm)
  rw [eq, codeOp_effectiveCode le, start, onWires_mulVec_embedKet]
  simp only [front]
  exact (outcomeProb_embedKet _ _ _ fun z => output ⟨n, x⟩ (List.ofFn z) = y).symm

end Shared.Quantum
