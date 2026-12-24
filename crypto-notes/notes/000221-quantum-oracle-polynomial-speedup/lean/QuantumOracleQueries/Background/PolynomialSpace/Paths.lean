import QuantumOracleQueries.Background.PolynomialSpace.RootsOfUnity
import Shared.Quantum.Circuits.Phases
import Shared.Quantum.Circuits.Uniform

/-!
# A quantum circuit as a sum over paths

Each standard gate sends a basis state to a sum of two basis states, each multiplied by an eighth root of unity and divided by
`√2`. For the Hadamard gate this is the definition. For the others, write `1 = (ω 1 + ω (-1)) / √2`. So the state after `L`
gates is a sum of `2 ^ L` terms, one for each sequence of coin tosses.
-/

noncomputable section
namespace QuantumOracleQueries.Paths
open Matrix Function Complexity Shared.Quantum

variable {n : ℕ}

/-! ## One gate -/

/-- A basis state of `n` qubits, with a phase. -/
abbrev Summand (n : ℕ) : Type := (Fin n → Bool) × ZMod 8

def Summand.ket (s : Summand n) : Ket (Fin n → Bool) := ω s.2 • Shared.Quantum.ket s.1

/-- Standard gate number `g` can be placed on the qubits `l`. -/
def Fits (n g : ℕ) (l : List ℕ) : Prop := l.length = (if g < 3 then g + 1 else 1) ∧ l.Nodup ∧ ∀ i ∈ l, i < n

theorem fits_iff {g : ℕ} {l : List ℕ} :
    Fits n g l ↔ ∃ w : Fin (numberedGate g).arity ↪ Fin n, l = List.ofFn fun i => (w i).val := by
  have arity : (if g < 3 then g + 1 else 1) = (numberedGate g).arity := by rcases g with _ | _ | _ | _ | g <;> rfl
  rw [Fits, arity]
  generalize (numberedGate g).arity = k
  constructor
  · rintro ⟨rfl, distinct, small⟩
    exact ⟨⟨fun i => ⟨l.get i, small _ (l.get_mem i)⟩, fun i j h => distinct.get_inj_iff.1 (congrArg Fin.val h)⟩,
      (List.ofFn_get l).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨List.length_ofFn, List.nodup_ofFn.2 (Fin.val_injective.comp w.injective), by simp⟩

open Classical in
/-- The two terms into which standard gate number `g`, on the qubits `l`, splits the basis state `x`. -/
def branch (g : ℕ) (l : List ℕ) (x : Fin n → Bool) (coin : Bool) : Summand n :=
  let bit (j : ℕ) := (List.ofFn x).getD (l.getD j 0) false
  let set (j : ℕ) (v : Bool) (i : Fin n) := if i.val = l.getD j 0 then v else x i
  let turn : ZMod 8 := if coin then 1 else -1
  if ¬Fits n g l then (x, turn) else
    match g with
    | 0 => (set 0 (!bit 0), turn)
    | 1 => (set 1 (xor (bit 1) (bit 0)), turn)
    | 2 => (set 2 (xor (bit 2) (bit 0 && bit 1)), turn)
    | 3 => (set 0 coin, if bit 0 && coin then 4 else 0)
    | k + 4 => (x, turn + if bit 0 then (k : ZMod 8) else 0)

theorem hadamard_mulVec_ket (w : Fin 1 ↪ Fin n) (x : Fin n → Bool) : onWires w QGate.hadamard.matrix *ᵥ ket x =
    (((√2)⁻¹ : ℝ) : ℂ) • ∑ coin, ω (if x (w 0) && coin then 4 else 0) • ket (update x (w 0) coin) := by
  have half : ω 4 = -1 := by simp [ω_eq, show (4 : ZMod 8).val = 4 from rfl]
  have wire : onWires w QGate.hadamard.matrix = hadamardOn (w 0) :=
    congrArg (onWires · _) (Embedding.ext fun i => congrArg w (Subsingleton.elim i 0))
  ext y
  rw [wire, hadamardOn_mulVec]
  cases hx : x (w 0) <;> cases hy : y (w 0) <;> simp [ket_def, half, update_eq_iff, eq_update_iff, hx, hy]
  split_ifs <;> simp

theorem phase_mulVec_ket (k : ℕ) (w : Fin 1 ↪ Fin n) (x : Fin n → Bool) :
    onWires w (QGate.phase (k * Real.pi / 4)).matrix *ᵥ ket x = ω (if x (w 0) then k else 0) • ket x := by
  ext y
  rw [QGate.phase_matrix, onWires_diagonal, mulVec_diagonal]
  by_cases same : y = x <;> cases bit : x (w 0) <;> simp [ket_def, same, bit, ω_natCast]

/-- A gate sends a basis state to the sum of its two branches. -/
theorem gateAt_mulVec_ket (g : ℕ) (l : List ℕ) (x : Fin n → Bool) :
    gateAt n (numberedGate g) l *ᵥ ket x = (((√2)⁻¹ : ℝ) : ℂ) • ∑ coin, (branch g l x coin).ket := by
  have split (ψ : Ket (Fin n → Bool)) : ψ = (((√2)⁻¹ : ℝ) : ℂ) • (ω 1 • ψ + ω (-1) • ψ) := by
    rw [← add_smul, smul_smul, AddChar.map_neg_eq_conj, Complex.add_conj, ω_one, ← Complex.ofReal_mul]
    rw [show (√2)⁻¹ * (2 * (√2 / 2)) = 1 by field_simp, Complex.ofReal_one, one_smul]
  have permutes {U : Op (Fin n → Bool)} {f} (h : U = basisMap f) := (h ▸ basisMap_mulVec_ket f x).trans (split _)
  have set (j : Fin n) (v : Bool) : (fun i : Fin n => if i.val = j.val then v else x i) = update x j v := by
    simp [funext_iff, update_apply, Fin.val_inj]
  by_cases fits : Fits n g l
  swap
  · rw [gateAt, dite_eq_right (mt fits_iff.2 fits), one_mulVec]
    simpa [branch, fits, Summand.ket] using split (ket x)
  simp only [branch, ite_eq_right (not_not_intro fits)]
  obtain ⟨w, rfl⟩ := fits_iff.1 fits
  rw [gateAt_ofFn]
  clear fits
  match g with
  | 0 => exact (permutes (onWires_not w)).trans (by simp [numberedGate, Summand.ket, set]; rfl)
  | 1 => exact (permutes (onWires_cnot w)).trans (by simp [numberedGate, Summand.ket, set]; rfl)
  | 2 => exact (permutes (onWires_toffoli w)).trans (by simp [numberedGate, Summand.ket, set]; rfl)
  | 3 => exact (hadamard_mulVec_ket w x).trans (by simp [numberedGate, Summand.ket, set]; rfl)
  | k + 4 =>
    exact ((phase_mulVec_ket k w x).trans (split _)).trans
      (by simp [numberedGate, Summand.ket, AddChar.map_add_eq_mul, mul_smul]; rfl)

/-! ## A whole circuit -/

/-- The term that a sequence of coins picks out, one coin for each gate. -/
def follow (code : List ((ℕ ⊕ Empty) × List ℕ)) (start : Summand n) (coins : List Bool) : Summand n :=
  (code.zip coins).foldl (init := start) fun s ((g, l), coin) =>
    let next := branch (g.elim id fun _ => 0) l s.1 coin
    (next.1, s.2 + next.2)

/-- One path can be followed in polynomial time. -/
@[ptime] theorem ptime_follow {α : Type} {e : α → Tree} {n : α → ℕ} {code : α → List ((ℕ ⊕ Empty) × List ℕ)}
    {start : ∀ a, Summand (n a)} {coins : α → List Bool} (hn : PTime e n) (hcode : PTime e code) (hstart : PTime e start)
    (hcoins : PTime e coins) : PTime e fun a => follow (code a) (start a) (coins a) := by
  polytime

/-- **The sum over paths.** -/
theorem codeOp_mulVec_ket (code : List ((ℕ ⊕ Empty) × List ℕ)) (start : Summand n) :
    codeOp (Sum.elim numberedGate Empty.elim) n code *ᵥ start.ket =
      (((√2)⁻¹ : ℝ) : ℂ) ^ code.length • ∑ coins : Fin code.length → Bool, (follow code start (List.ofFn coins)).ket := by
  induction code generalizing start with
  | nil => simp [codeOp, follow]
  | cons c code ih =>
    obtain ⟨g | ⟨⟨⟩⟩, l⟩ := c
    have first : gateAt n (numberedGate g) l *ᵥ start.ket = (((√2)⁻¹ : ℝ) : ℂ) •
        ∑ coin, Summand.ket ((branch g l start.1 coin).1, start.2 + (branch g l start.1 coin).2) := by
      simp only [Summand.ket, mulVec_smul, gateAt_mulVec_ket, smul_comm (ω start.2) (((√2)⁻¹ : ℝ) : ℂ),
        AddChar.map_add_eq_mul, mul_smul, ← Finset.smul_sum]
    rw [codeOp, ← mulVec_mulVec, Sum.elim_inl, first, mulVec_smul, mulVec_sum]
    simp only [ih, ← Finset.smul_sum, smul_smul, ← pow_succ']
    rw [← Fintype.sum_prod_type']
    exact congrArg _ (Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) _ _ fun coins => by simp [follow, List.ofFn_succ])

open Classical in
/-- Two paths interfere if they end in the same basis state. Other pairs get the phase `ω 2 = i`, which has no real part. -/
def interference (E : (Fin n → Bool) → Prop) (s t : Summand n) : ZMod 8 := if s.1 = t.1 ∧ E s.1 then s.2 - t.2 else 2

/-- Born's rule for a sum of terms. -/
theorem outcomeProb_sum_ket {ι : Type} [Fintype ι] (s : ι → Summand n) (E : (Fin n → Bool) → Prop) :
    outcomeProb (∑ i, (s i).ket) E = ∑ i, ∑ j, (ω (interference E (s i) (s j))).re := by
  classical
  have pair (s t : Summand n) : (ω (interference E s t)).re = ∑ z, if E z then (s.ket z * star (t.ket z)).re else 0 := by
    rw [Finset.sum_eq_single s.1 (fun z _ hz => by simp [Summand.ket, ket_def, hz]) (by simp), interference]
    have imaginary : (ω 2).re = 0 := by simp [re_ω, rationalPart, irrationalPart, show (2 : ZMod 8).val = 2 from rfl]
    by_cases same : s.1 = t.1 <;> by_cases accept : E t.1 <;>
      simp [same, accept, imaginary, Summand.ket, ket_def, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  simp only [pair, outcomeProb_eq, Finset.sum_comm (γ := ι) (α := Fin n → Bool)]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs
  · simp only [← Complex.re_sum, ← Finset.sum_mul_sum, ← star_sum, Finset.sum_apply]
    rw [Complex.sq_norm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  · simp

end QuantumOracleQueries.Paths
