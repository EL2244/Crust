import OneWayToHiding.Segments.Sends
import OneWayToHiding.Circuits.Ancillas
import OneWayToHiding.Measured.Run

/-! # A pass that records its tests

This is the unitary V of Section 13. Each query of the segment has a flag, which is flipped if the query is crucial. -/

noncomputable section
namespace OneWayToHiding.Segments
open Matrix Shared.Quantum Function

/-- The ancillas. `seen (some k)` is used to compute whether flag `k` or an earlier one is raised, `seen none` is always 0, and
`stop` is the qubit that is measured. -/
inductive Wire (K : Type)
  | flag (k : K)
  | seen (k : Option K)
  | stop
  deriving DecidableEq, Fintype

variable {a b : ℕ} {A : Attacker a b} {K : Type}

/-- A segment in which every operation has a name for its ancillas. -/
abbrev Flagged (A : Attacker a b) (K : Type) : Type := List (Operation a b A.Qubit × K)

def Flagged.inv (F : Flagged A K) : Flagged A K := (F.map fun x => (x.1.inv, x.2)).reverse

theorem Flagged.inv_cons (x) (F : Flagged A K) : Flagged.inv (x :: F) = F.inv ++ [(x.1.inv, x.2)] := by simp [inv]

theorem Flagged.map_fst_inv (F : Flagged A K) : F.inv.map Prod.fst = Circuit.inv (F.map Prod.fst) := by
  simp [inv, Circuit.inv]

theorem Flagged.map_snd_inv (F : Flagged A K) : F.inv.map Prod.snd = (F.map Prod.snd).reverse := by simp [inv]

def step : Operation a b A.Qubit × K → Program a b (A.Qubit ⊕ Wire K)
  | (.query w, k) => [.test (testWires w (.flag k)), .hers (.query w)]
  | (o, _) => [.hers o]

def pass (F : Flagged A K) : Program a b (A.Qubit ⊕ Wire K) := F.flatMap step

theorem pass_cons (x) (F : Flagged A K) : pass (x :: F) = step x ++ pass F := List.flatMap_cons ..

theorem pass_inv_cons (x) (F : Flagged A K) : pass (Flagged.inv (x :: F)) = pass F.inv ++ step (x.1.inv, x.2) := by
  simp [pass, Flagged.inv_cons]

variable (e : Environment A)

/-- The two branches of an operation: the one that is not crucial, and the one that is. -/
def quiet (o : Operation a b A.Qubit) (u : Ket (A.Qubit → Bool)) := o.op e.O e.side *ᵥ (1 - proj (o.Crucial e.S)) *ᵥ u
def loud (o : Operation a b A.Qubit) (u : Ket (A.Qubit → Bool)) := o.op e.O e.side *ᵥ proj (o.Crucial e.S) *ᵥ u

variable [Fintype K] [DecidableEq K]
variable (o : Operation a b A.Qubit) (k : K) (F : Flagged A K) (u : Ket (A.Qubit → Bool)) (c : Wire K → Bool)

theorem step_sends (Ψ) : Sends e (step (o, k)) Ψ ((step (o, k)).op e.O e.side e.S *ᵥ Ψ) := by
  cases o <;> exact ⟨rfl, rfl, by simp [step]⟩

theorem step_withAncilla : (step (o, k)).op e.O e.side e.S *ᵥ withAncilla u c =
    withAncilla (quiet e o u) c + withAncilla (loud e o u) (update c (.flag k) (!c (.flag k))) := by
  cases o with
  | query w =>
    simp only [step, Program.op_cons, Program.op_nil, one_mul, ← mulVec_mulVec, test_withAncilla, mulVec_add, hers_withAncilla,
      quiet, loud, one_sub_proj, Operation.Crucial]
  | _ => simp [step, Program.op_cons, hers_withAncilla, quiet, loud, Operation.Crucial, proj]

/-- The inverse step joins the two branches again. -/
theorem step_inv_sends : Sends e (step (o.inv, k))
    (withAncilla (quiet e o u) c + withAncilla (loud e o u) (update c (.flag k) (!c (.flag k)))) (withAncilla u c) := by
  refine (step_sends ..).congr rfl ?_
  have comm (v) : proj (o.Crucial e.S) *ᵥ o.op e.O e.side *ᵥ v = o.op e.O e.side *ᵥ proj (o.Crucial e.S) *ᵥ v := by
    simp only [mulVec_mulVec, o.op_mul_proj]
  have undo (v) : (o.op e.O e.side)ᴴ *ᵥ o.op e.O e.side *ᵥ v = v := by
    rw [mulVec_mulVec, IsIsometry.conjTranspose_mul (o.isUnitary_op ..), one_mulVec]
  have twice (v) : proj (o.Crucial e.S) *ᵥ proj (o.Crucial e.S) *ᵥ v = proj (o.Crucial e.S) *ᵥ v := by
    rw [mulVec_mulVec, (isProjection_proj _).mul_self]
  simp only [mulVec_add, step_withAncilla, quiet, loud, Operation.op_inv, Operation.crucial_inv, sub_mulVec, one_mulVec, mulVec_sub,
    comm, undo, twice, sub_self, withAncilla_zero, mulVec_zero, update_self, update_idem, Bool.not_not, update_eq_self]
  simp [withAncilla_sub]

/-- The state after a pass. -/
def passed : Ket (A.Qubit ⊕ Wire K → Bool) := (pass F).op e.O e.side e.S *ᵥ withAncilla u c

@[simp] theorem passed_nil : passed e [] u c = withAncilla u c := one_mulVec _

theorem passed_cons : passed e ((o, k) :: F) u c =
    passed e F (quiet e o u) c + passed e F (loud e o u) (update c (.flag k) (!c (.flag k))) := by
  rw [passed, pass_cons, Program.op_append, ← mulVec_mulVec, step_withAncilla, mulVec_add]; rfl

theorem passed_inv_cons : passed e (Flagged.inv ((o, k) :: F)) u c = (step (o.inv, k)).op e.O e.side e.S *ᵥ passed e F.inv u c := by
  rw [passed, pass_inv_cons, Program.op_append, ← mulVec_mulVec]; rfl

theorem pass_sends : Sends e (pass F) (withAncilla u c) (passed e F u c) := by
  induction F generalizing u c with
  | nil => exact Sends.nil.congr rfl (passed_nil ..)
  | cons x F ih =>
    rw [pass_cons, passed_cons]
    exact ((step_sends ..).congr rfl (step_withAncilla ..).symm).append ((ih ..).add (ih ..))

theorem pass_inv_sends : Sends e (pass F.inv) (passed e F u c) (withAncilla u c) := by
  induction F generalizing u c with
  | nil => exact Sends.nil.congr (passed_nil ..) rfl
  | cons x F ih =>
    rw [pass_inv_cons, passed_cons]
    exact ((ih ..).add (ih ..)).append (step_inv_sends ..)

/-! ## Computing with one flag while the others are in superposition -/

/-- Add to `t` a function of the qubits `seen p` and `flag k`. -/
abbrev logic (t : Wire K) (p : Option K) (k : K) (g : Bool → Bool → Bool) : Instruction a b (A.Qubit ⊕ Wire K) :=
  .gate (basisMap (flipIf (.inr t) fun z => g (z (.inr (.seen p))) (z (.inr (.flag k)))))

/-- In the state `Ψ c`, the flag `k` and the ancillas that are not flags have the definite values `c`. -/
structure Definite (k : K) (Ψ : (Wire K → Bool) → Ket (A.Qubit ⊕ Wire K → Bool)) : Prop where
  gate : ∀ t p g c, (∀ j, t ≠ .flag j) → t ≠ .seen p →
    (logic t p k g).op e.O e.side e.S *ᵥ Ψ c = Ψ (update c t (xor (c t) (g (c (.seen p)) (c (.flag k)))))
  measure : ∀ c, proj (fun z => z (.inr .stop) = false) *ᵥ Ψ c = if c .stop then 0 else Ψ c

theorem definite_withAncilla : Definite e k (withAncilla u) where
  measure c := measure_withAncilla ..
  gate t p g c notFlag notSeen := by
    rw [(isGate_flipIf [.inr (.seen p), .inr (.flag k)] (by simp) (by simp [notFlag, notSeen]) (by simp +contextual)).op_gate,
      flipIf_withAncilla u c t fun z v => by simp [update_apply, notSeen.symm, (notFlag k).symm]]
    cases h : g (c (.seen p)) (c (.flag k)) <;> simp [h, proj]

variable {e k} {Ψ Φ : (Wire K → Bool) → Ket (A.Qubit ⊕ Wire K → Bool)}

theorem Definite.add (h : Definite e k Ψ) (h' : Definite e k Φ) : Definite e k fun c => Ψ c + Φ c where
  gate t p g c ht ht' := by rw [mulVec_add, h.gate t p g c ht ht', h'.gate t p g c ht ht']
  measure c := by rw [mulVec_add, h.measure, h'.measure]; split_ifs <;> simp

theorem Definite.flip (h : Definite e k Ψ) {j : K} (hj : k ≠ j) : Definite e k fun c => Ψ (update c (.flag j) (!c (.flag j))) where
  gate t p g c ht ht' := by
    rw [h.gate t p g _ ht ht', update_comm (ht j).symm]
    simp [update_of_ne, ht j, (ht j).symm, hj]
  measure c := by rw [h.measure]; simp

theorem definite_passed {F : Flagged A K} (h : k ∉ F.map Prod.snd) (u) : Definite e k (passed e F u) := by
  induction F generalizing u with
  | nil => rw [funext (passed_nil e u)]; exact definite_withAncilla ..
  | cons x F ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [funext (passed_cons e x.1 x.2 F u)]
    exact (ih h.2 _).add ((ih h.2 _).flip h.1)

end OneWayToHiding.Segments
