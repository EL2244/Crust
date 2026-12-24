import QuantumEvenMansour.Basic.Computable
import QuantumEvenMansour.Reductions.Fourier
import QuantumEvenMansour.Reductions.Lookups

/-! # Complex states that can be prepared with few queries

The main rule is `Prepared.shift_twoLookups`: a query to a composition of two rounds costs three queries, which compute the
intermediate value, add the answer and uncompute the intermediate value. -/

noncomputable section
namespace QuantumEvenMansour.Reduction
open Equiv Matrix Shared.Quantum
variable {n s t : ℕ} {ρ ι κ : Type} [Fintype ι] [Fintype κ]

theorem computable_mono {X : Type} {ψ : (ρ → Perm X) → ι → ℝ} (h : Computable s ψ) (le : s ≤ t) : Computable t ψ := by
  induction h generalizing t with
  | start _ v short => exact .start t v short
  | map M hM _ ih => exact .map M hM (ih le)
  | query x φ hφ _ ih =>
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    exact .query x φ hφ (ih (by omega))

/-- The real and imaginary parts of `ψ` can be computed with `t` queries. -/
def Prepared (t : ℕ) (ψ : (ρ → Perm (Block n)) → Ket ι) : Prop := Computable t fun P => toReal (ψ P)

namespace Prepared
variable {ψ ψ' : (ρ → Perm (Block n)) → Ket ι} {χ : (ρ → Perm (Block n)) → Ket (ι × Block n)}
  {a : (ρ → Perm (Block n)) → ι → Block n}

theorem start {v : Ket ι} (h : IsState v) : Prepared t fun _ : ρ → Perm (Block n) => v :=
  Computable.start t _ ((sqLen_toReal v).trans h).le

theorem mono (h : Prepared s ψ) (le : s ≤ t) : Prepared t ψ := computable_mono h le

theorem congr (h : Prepared t ψ) (eq : ∀ P i, ψ P i = ψ' P i) : Prepared t ψ' :=
  (funext fun P => funext (eq P) : ψ = ψ') ▸ h

theorem map (h : Prepared t ψ) {L : Ket ι → Ket κ} (hL : Contracts L) : Prepared t fun P => L (ψ P) := by
  obtain ⟨M, hM, eq⟩ := hL.exists_matrix
  simp only [Prepared, eq]
  exact Computable.map M hM h

theorem comp (h : Prepared t ψ) (f : κ → ι) (g : ι → κ) (inverse : ∀ k, g (f k) = k) : Prepared t fun P k => ψ P (f k) :=
  (h.map (contracts_select (fun _ => True) f fun k k' _ _ e => by rw [← inverse k, e, inverse])).congr
    fun _ _ => ite_eq_left trivial

/-- A fresh register that holds zero. -/
theorem pad (h : Prepared t ψ) : Prepared t fun P (p : ι × Block n) => if p.2 = 0 then ψ P p.1 else 0 :=
  h.map (contracts_select (fun p : ι × Block n => p.2 = 0) Prod.fst fun _ _ e e' same => Prod.ext same (e.trans e'.symm))

theorem phase (h : Prepared t ψ) (x : ι → Point ρ (Block n)) (φ : ι → Block n → ℝ) (hφ : ∀ i y, |φ i y| ≤ 1) :
    Prepared (t + 1) fun P i => φ i (answer P (x i)) * ψ P i := by
  have eq : (fun P => toReal fun i => φ i (answer P (x i)) * ψ P i) =
      query (fun p => x p.1) (fun p => φ p.1) fun P => toReal (ψ P) :=
    funext fun _ => funext fun _ => part_ofReal_mul _ _ _
  rw [Prepared, eq]
  exact Computable.query _ _ (fun p => hφ p.1) h

theorem shift_oneLookup (h : Prepared t χ) (ha : ∀ i, OneLookup (a · i)) : Prepared (t + 1) fun P => shift (a P) (χ P) := by
  choose x g eq using ha
  obtain rfl : a = fun P i => g i (answer P (x i)) := funext fun P => funext fun i => eq i P
  simp only [shift_eq_fourier]
  exact ((h.map contracts_fourier).phase (fun p => x p.1) (fun p y => walsh p.2 (g p.1 y))
    fun _ _ => abs_walsh_le _ _).map contracts_fourier

theorem reorder {μ : Type} [Fintype μ] {χ : (ρ → Perm (Block n)) → Ket ((ι × κ) × μ)} (h : Prepared t χ) :
    Prepared t fun P (z : (ι × μ) × κ) => χ P ((z.1.1, z.2), z.1.2) :=
  h.comp _ (fun z => ((z.1.1, z.2), z.1.2)) fun _ => rfl

/-- Exchanges the last two registers where `p` holds of the first. -/
theorem exchange {χ : (ρ → Perm (Block n)) → Ket ((ι × κ) × κ)} (h : Prepared t χ) (p : ι → Prop) [DecidablePred p] :
    Prepared t fun P (z : (ι × κ) × κ) => χ P (if p z.1.1 then ((z.1.1, z.2), z.1.2) else z) :=
  h.comp _ (fun z => if p z.1.1 then ((z.1.1, z.2), z.1.2) else z) fun z => by by_cases hp : p z.1.1 <;> simp [hp]

theorem shift_twoLookups (h : Prepared t χ) (ha : ∀ i, TwoLookups (a · i)) :
    Prepared (t + 3) fun P => shift (a P) (χ P) := by
  choose first second one two eq using ha
  obtain rfl : a = fun P i => second i (first i P) P := funext fun P => funext fun i => eq i P
  have computed := h.pad.shift_oneLookup (a := fun P p => first p.1 P) fun p => one p.1
  have added := (computed.exchange fun _ => True).shift_oneLookup (a := fun P p => second p.1 p.2 P) fun p => two p.1 p.2
  have uncomputed := (added.exchange fun _ => True).shift_oneLookup (a := fun P p => -first p.1 P)
    fun p => (one p.1).map Neg.neg
  exact (uncomputed.comp (fun p => (p, 0)) Prod.fst fun _ => rfl).congr fun P p => by simp [shift]

/-- The same three queries can instead write the answer into a fresh register, where `p` fails. -/
theorem shift_or_record (h : Prepared t χ) (ha : ∀ i, TwoLookups (a · i)) (p : ι → Prop) [DecidablePred p] :
    Prepared (t + 3) fun P (z : (ι × Block n) × Block n) =>
      if z.2 = (if p z.1.1 then 0 else a P z.1.1) then shift (fun i => if p i then a P i else 0) (χ P) z.1 else 0 :=
  (((h.pad.exchange p).shift_twoLookups (a := fun P z => a P z.1) fun z => ha z.1).exchange p).congr fun P z => by
    by_cases hp : p z.1.1 <;> simp [shift, hp, sub_eq_zero]

end Prepared
end QuantumEvenMansour.Reduction
