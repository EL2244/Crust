import FlatFrontEndSteps
import FlatBackEnd

/-! Formats of the flat proof, their relation, and completeness of the front end in the back end's terms. -/
open Polynomial Finset
namespace SampledLists.FlatSoundness
open Pt Module PinProtocolCounts Fold MaskedFront
open UniformProbability (Pr)
variable {F0 F ι R J K Ω X Qs U W Row Z : Type} [Field F0] [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]
  [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J] [Field K] [Algebra F K] [Fintype K]
  [Fintype Ω] [Fintype Qs] [Algebra F0 K] [Fintype U] [DecidableEq U] [AddCommGroup W] [Module K W]
  [Fintype Row] [DecidableEq Row] [Fintype Z] [DecidableEq Z] {b n lf l hc : ℕ}

/-- A format of the flat proof.  cl places bit z of a cell in a symbol (none: no cell, read as 0); all wires are
functions of the statement and the array of symbols. -/
structure Fmt (D : FD F0 F R J K Ω X (Out K Row Z (R × Fin b × Fin n) hc) Qs U b n lf) (W : Type)
    [AddCommGroup W] [Module K W] (l : ℕ) where
  P : X → Fr K W Row Z (R × Fin b × Fin n) l hc
  ok : ∀ st, (P st).OK
  cl : Cube hc × Row → Z → Option ((R × Fin b × Fin n) × U)
  x : X → (R × Fin b × Fin n → K) → K → ℕ → Cube l → W
  E : ∀ st, (R × Fin b × Fin n → K) → Cube l → Cube (P st).f → K
  Gl : ∀ st, (R × Fin b × Fin n → K) → Cube l → Cube (P st).f → K[X]
  Chk : X → (R × Fin b × Fin n → K) → Prop
  bit : (R × Fin b × Fin n → K) → Cube hc × Row → Z → K
  hbit : ∀ om c z, bit om c z = (cl c z).elim 0 fun a => algebraMap F0 K (D.B.e.repr (om a.1) a.2)
  wires : ∀ st om, (P st).Wires (bit om) om (x st om) (E st om) (Gl st om)
  chk : ∀ st om η, Chk st om ↔ ∀ i < (P st).N, ((P st).Ls η i).Good ((P st).om (bit om) om) (x st om η i)
  mid : ∀ st ω y, D.P0.mid st ω y = (P st).run
  ck : ∀ st s, D.P0.ck st s () → s.ok
  vl : ∀ s, D.val s = s.v
  pw : ∀ s, D.pw s = s.pw
  wt : ∀ s p u, D.W s p u = ∑ c, ∑ z, if cl c z = some (p, u) then s.Wt c z else 0

variable {D : FD F0 F R J K Ω X (Out K Row Z (R × Fin b × Fin n) hc) Qs U b n lf} (Φ : Fmt D W l)
/-- T_3 = 0, glue rows hold in K[Y]/(m), check rows and public forms hold -/
def Fmt.Rel (st : X) (om : R × Fin b × Fin n → K) : Prop :=
  (Φ.E st om = 0 ∧ ∀ I j, (Φ.P st).m ∣ Φ.Gl st om I j) ∧ Φ.Chk st om

lemma Fmt.tv (s w) : D.tv s w = s.tv (Φ.bit (D.sym w)) (D.sym w) (D.del w) := by
  unfold FD.tv Out.tv
  rw [Φ.pw]
  congr 2
  simp only [Φ.wt, sum_mul, Φ.hbit]
  rw [← Fintype.sum_prod_type', sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  cases Φ.cl c z <;> simp

/-- completeness of the front end in the back end's terms, on coins that V does not refuse -/
theorem front_complete (st ω y w) (h : Φ.Rel st (D.sym w)) (hd : D.del w = 0) :
    Wins (fun s => s.ok → D.val s = D.tv s w) (D.P0.mid st ω y) := by
  simp only [Φ.mid, Φ.vl, Φ.tv]
  exact (front_steps_sound _ (Φ.ok st) (Φ.wires st _) (Φ.chk st _)).2 h hd
end SampledLists.FlatSoundness
#print axioms SampledLists.FlatSoundness.front_complete
