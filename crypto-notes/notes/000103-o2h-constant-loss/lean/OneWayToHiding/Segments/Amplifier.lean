import OneWayToHiding.Segments.Flags
import OneWayToHiding.Segments.Amplification

/-! # The program that amplifies a segment

It passes back and forth, and between passes it changes the sign of the states with a raised flag.

To find the input, Remark 13.4 copies it at every test. We use another way, which needs no copies. After any number of passes,
the part of the state with a raised flag is what a *single* pass makes of some vector. So if we undo the last pass as far as
the first raised flag, then the input of that query is in S. -/

noncomputable section
namespace OneWayToHiding.Segments
open Matrix Shared.Quantum Function
variable {a b : ℕ} {A : Attacker a b} {K : Type} [Fintype K] [DecidableEq K]

/-- Run `P` with `seen (some k)` set to "`seen p` or `flag k`". -/
def marking (p : Option K) (k : K) (P : Program a b (A.Qubit ⊕ Wire K)) : Program a b (A.Qubit ⊕ Wire K) :=
  [logic (.seen (some k)) p k or] ++ P ++ [logic (.seen (some k)) p k or]

/-- The reflection R₀. -/
def reflect : Flagged A K → Option K → Program a b (A.Qubit ⊕ Wire K)
  | [], p => [.gate (signFlip (.inr (.seen p)))]
  | (.query _, k) :: F, p => marking p k (reflect F (some k))
  | _ :: F, p => reflect F p

/-- Output the input of the query `w` if its flag is the first that is raised. -/
def report (w : Fin a ⊕ Fin b ↪ A.Qubit) (p : Option K) (k : K) : Program a b (A.Qubit ⊕ Wire K) :=
  [logic .stop p k fun seen flag => flag && !seen] ++ [.outputIf (.inr .stop) (inputRegister w)]

/-- Undo a pass, and stop at the first raised flag. -/
def finish : Flagged A K → Option K → Program a b (A.Qubit ⊕ Wire K)
  | [], _ => []
  | (.query w, k) :: F, p => marking p k (finish F (some k)) ++ report w p k ++ step (.query w, k)
  | (o, k) :: F, p => finish F p ++ step (o.inv, k)

/-- After a pass through `F`, make `j` more passes, and finish. -/
def amplify : ℕ → Flagged A K → Program a b (A.Qubit ⊕ Wire K)
  | 0, F => finish F none
  | j + 1, F => reflect F none ++ pass F.inv ++ amplify j F.inv

/-! ## Clean ancillas -/

/-- The operations of `F` have ancillas of their own, which are 0 in `c`. -/
structure Ready (F : Flagged A K) (p : Option K) (c : Wire K → Bool) : Prop where
  nodup : (F.map Prod.snd).Nodup
  clear : ∀ k ∈ F.map Prod.snd, p ≠ some k ∧ c (.flag k) = false ∧ c (.seen (some k)) = false
  stop : c .stop = false

/-- The same, just after the query `k`, whose flag may be raised. -/
structure ReadyAfter (k : K) (F : Flagged A K) (p : Option K) (c : Wire K → Bool) : Prop extends Ready F p c where
  fresh : k ∉ F.map Prod.snd
  ne : p ≠ some k
  unseen : c (.seen (some k)) = false

variable {e : Environment A} {o : Operation a b A.Qubit} {k : K} {F : Flagged A K} {p : Option K} {c : Wire K → Bool}

omit [Fintype K] in
theorem Ready.branches (h : Ready ((o, k) :: F) p c) :
    c (.flag k) = false ∧ ReadyAfter k F p c ∧ ReadyAfter k F p (update c (.flag k) true) := by
  obtain ⟨fresh, nodup⟩ := List.nodup_cons.1 h.nodup
  obtain ⟨ne, down, unseen⟩ := h.clear k (.head _)
  refine ⟨down, ⟨⟨nodup, fun j hj => h.clear j (.tail _ hj), h.stop⟩, fresh, ne, unseen⟩,
    ⟨nodup, fun j hj => ?_, by simp [h.stop]⟩, fresh, ne, by simp [unseen]⟩
  have : j ≠ k := fun eq => fresh (eq ▸ hj)
  simpa [this] using h.clear j (.tail _ hj)

omit [Fintype K] in
theorem ReadyAfter.next (h : ReadyAfter k F p c) (v : Bool) : Ready F (some k) (update c (.seen (some k)) v) :=
  ⟨h.nodup, fun j hj => by
    have : j ≠ k := fun eq => h.fresh (eq ▸ hj)
    simp [this, this.symm, h.clear j hj], by simp [h.stop]⟩

variable {Ψ Φ : (Wire K → Bool) → Ket (A.Qubit ⊕ Wire K → Bool)}

theorem marking_sends {P : Program a b (A.Qubit ⊕ Wire K)} (h : ReadyAfter k F p c) (hΨ : Definite e k Ψ) (hΦ : Definite e k Φ)
    (inner : ∀ c', Ready F (some k) c' → c' (.seen (some k)) = (c (.seen p) || c (.flag k)) → Sends e P (Ψ c') (Φ c')) :
    Sends e (marking p k P) (Ψ c) (Φ c) := by
  have ne : Wire.seen (some k) ≠ .seen p := by simpa using h.ne.symm
  refine ((Sends.operation (hΨ.gate _ p or c (by simp) ne)).append (inner _ (h.next _) (by simp [h.unseen]))).append
    (Sends.operation ((hΦ.gate _ p or _ (by simp) ne).trans (congrArg Φ ?_)))
  simp [update_of_ne ne.symm]

/-- The measurement in `report` does not stop a state in which the flag is not the first. -/
theorem report_sends (w : Fin a ⊕ Fin b ↪ A.Qubit) (hΨ : Definite e k Ψ) (stop : c .stop = false)
    (notFirst : (c (.flag k) && !c (.seen p)) = false) : Sends e (report w p k) (Ψ c) (Ψ c) := by
  have same : proj (fun z => z (.inr .stop) = false) *ᵥ Ψ c = Ψ c := by rw [hΨ.measure, stop]; rfl
  have gate := hΨ.gate .stop p (fun seen flag => flag && !seen) c (by simp) (by simp)
  rw [notFirst, Bool.xor_false, update_eq_self] at gate
  rw [report]
  refine Sends.append (Sends.operation gate) ⟨?_, ?_, by simp⟩
  · rw [Program.op_cons, Program.op_nil, one_mul, Instruction.op, same]
  rw [Program.outputs_cons, Program.outputs_nil, Instruction.outputs, outcomeProb_eq_normSq, ← same, mulVec_mulVec, proj_mul_proj,
    ← outcomeProb_eq_normSq, outcomeProb_congr _ (F := fun _ => False) (by simp +contextual)]
  simp

theorem report_stops (w : Fin a ⊕ Fin b ↪ A.Qubit) (u) (stop : c .stop = false) (first : (c (.flag k) && !c (.seen p)) = true) :
    Sends e (report w p k) (withAncilla (loud e (.query w) u) c) 0 := by
  have gate := (definite_withAncilla e k (loud e (.query w) u)).gate .stop p (fun seen flag => flag && !seen) c (by simp) (by simp)
  rw [report]
  refine Sends.append (Sends.operation gate) ⟨?_, ?_, by simp⟩
  · rw [Program.op_cons, Program.op_nil, one_mul, Instruction.op, measure_withAncilla]
    simp only [update_self, stop, first]; rfl
  · rw [Program.outputs_cons, Program.outputs_nil, Instruction.outputs, outcomeProb_withAncilla, loud, mulVec_mulVec,
      Operation.op_mul_proj, ← mulVec_mulVec, outcomeProb_eq_normSq, mulVec_mulVec,
      proj_mul_proj, ← outcomeProb_eq_normSq, add_zero]
    exact (outcomeProb_congr _ fun z _ => iff_false_intro fun h => h.1.2 h.2).trans (outcomeProb_false _)

/-! ## The part with a raised flag -/

/-- The part of the state after a pass in which a flag is raised. If an earlier flag has been `seen`, it is the whole state. -/
def raised (e : Environment A) (seen : Bool) (F : Flagged A K) (u : Ket (A.Qubit → Bool)) (c : Wire K → Bool) :=
  passed e F u c + withAncilla (if seen then 0 else -(Circuit.watched e.O e.side e.S (F.map Prod.fst) *ᵥ u)) c

theorem raised_nil (seen : Bool) (u) : raised e seen [] u c = withAncilla (if seen then u else 0) c := by
  cases seen <;> simp [raised, Circuit.watched, ← withAncilla_add]

theorem raised_cons (down : c (.flag k) = false) (seen : Bool) (u) : raised e seen ((o, k) :: F) u c =
    raised e seen F (quiet e o u) c + raised e true F (loud e o u) (update c (.flag k) true) := by
  simp only [raised, passed_cons, down, List.map_cons, Circuit.watched, ← mulVec_mulVec, quiet, ite_true, withAncilla_zero, add_zero]
  exact add_right_comm ..

theorem raised_zero (seen : Bool) : raised e seen F 0 c = 0 := by simp [raised, passed]

theorem definite_raised (h : k ∉ F.map Prod.snd) (seen : Bool) (u) : Definite e k (raised e seen F u) :=
  (definite_passed h u).add (definite_withAncilla ..)

theorem reflect_raised (h : Ready F p c) {seen : Bool} (hs : c (.seen p) = seen) (u) :
    Sends e (reflect F p) (raised e seen F u c) (raised e seen F (-u) c) := by
  induction F generalizing p c seen u with
  | nil =>
    refine Sends.operation (ext_elim fun z c' => ?_)
    rw [(isGate_signFlip _).op_gate, signFlip, mulVec_diagonal]
    by_cases eq : c' = c <;> cases seen <;> simp [raised_nil, withAncilla_elim, eq, hs]
  | cons x F ih =>
    obtain ⟨o, k⟩ := x
    obtain ⟨down, low, high⟩ := h.branches
    have neg : quiet e o (-u) = -quiet e o u ∧ loud e o (-u) = -loud e o u := by simp only [quiet, loud, mulVec_neg, and_self]
    rw [raised_cons down, raised_cons down, neg.1, neg.2]
    cases o with
    | query w =>
      exact (marking_sends low (definite_raised low.fresh ..) (definite_raised low.fresh ..)
          fun c' h' e => ih h' (by simp [e, hs, down]) _).add
        (marking_sends high (definite_raised low.fresh ..) (definite_raised low.fresh ..) fun c' h' e => ih h' (by simp [e]) _)
    | _ => simpa [reflect, loud, Operation.Crucial, proj, raised_zero] using ih low.toReady hs _

theorem reflect_unflagged (h : Ready F p c) (hs : c (.seen p) = false) (v) :
    Sends e (reflect F p) (withAncilla v c) (withAncilla v c) := by
  induction F generalizing p c with
  | nil =>
    refine Sends.operation (ext_elim fun z c' => ?_)
    rw [(isGate_signFlip _).op_gate, signFlip, mulVec_diagonal]
    by_cases eq : c' = c <;> simp [withAncilla_elim, eq, hs]
  | cons x F ih =>
    obtain ⟨o, k⟩ := x
    obtain ⟨down, low, -⟩ := h.branches
    cases o with
    | query w =>
      exact marking_sends low (definite_withAncilla ..) (definite_withAncilla ..) fun c' h' e => ih h' (by simp [e, hs, down])
    | _ => exact ih low.toReady hs

/-- Finishing finds all of the part with a raised flag. If an earlier flag has been seen, it only undoes the pass. -/
theorem finish_raised (h : Ready F p c) {seen : Bool} (hs : c (.seen p) = seen) (u) :
    Sends e (finish F p) (raised e seen F u c) (withAncilla (if seen then u else 0) c) := by
  induction F generalizing p c seen u with
  | nil => exact Sends.nil.congr (raised_nil ..) rfl
  | cons x F ih =>
    obtain ⟨o, k⟩ := x
    obtain ⟨down, low, high⟩ := h.branches
    have undo : Sends e (step (o.inv, k)) (withAncilla (if seen then quiet e o u else 0) c +
        withAncilla (if seen then loud e o u else 0) (update c (.flag k) true)) (withAncilla (if seen then u else 0) c) :=
      (step_inv_sends e o k _ c).congr (by cases seen <;> simp [down, quiet, loud]) rfl
    rw [raised_cons down]
    cases o with
    | query w =>
      refine Sends.append (.add (.append ?_ (report_sends w (definite_withAncilla ..) low.stop (by simp [down])))
        (.append (Φ := withAncilla (loud e (.query w) u) (update c (.flag k) true)) ?_ ?_)) undo
      · exact marking_sends low (definite_raised low.fresh ..) (definite_withAncilla ..)
          fun c' h' e => ih h' (by simp [e, hs, down]) _
      · exact marking_sends high (definite_raised low.fresh ..) (definite_withAncilla ..)
          fun c' h' e => ih (seen := true) h' (by simp [e]) _
      · cases seen
        · exact (report_stops w u high.stop (by simp [hs])).congr rfl (by simp)
        · exact report_sends w (definite_withAncilla ..) high.stop (by simp [hs])
    | _ =>
      refine Sends.append ?_ undo
      simpa [loud, Operation.Crucial, proj, raised_zero] using ih low.toReady hs _

theorem finish_unflagged (h : Ready F p c) (v) : Sends e (finish F p) (withAncilla v c) (passed e F.inv v c) := by
  induction F generalizing p c with
  | nil => exact Sends.nil.congr rfl (passed_nil ..)
  | cons x F ih =>
    obtain ⟨o, k⟩ := x
    obtain ⟨down, low, -⟩ := h.branches
    have definite : Definite e k (passed e (Flagged.inv F) v) :=
      definite_passed (by rw [Flagged.map_snd_inv, List.mem_reverse]; exact low.fresh) v
    rw [passed_inv_cons]
    cases o with
    | query w =>
      exact ((marking_sends low (definite_withAncilla ..) definite fun c' h' _ => ih h').append
        (report_sends w definite low.stop (by simp [down]))).append (step_sends ..)
    | _ => exact (ih low.toReady).append (step_sends ..)

/-! ## All the passes -/

/-- The amplifier finds everything but the part without a raised flag, which obeys the Chebyshev recurrence. -/
theorem amplify_sends (j : ℕ) (nodup : (F.map Prod.snd).Nodup) (u now : Ket (A.Qubit → Bool)) :
    let Y := Circuit.watched e.O e.side e.S (F.map Prod.fst)
    ∃ Ψ, Sends e (amplify j F) (raised e false F u (fun _ => false) + withAncilla now fun _ => false) Ψ ∧
      normSq Ψ = normSq (unflagged Yᴴ j now (u + Yᴴ *ᵥ (now - Y *ᵥ u))) := by
  have ready {F : Flagged A K} (nodup : (F.map Prod.snd).Nodup) : Ready F none fun _ => false := ⟨nodup, by simp, rfl⟩
  induction j generalizing F u now with
  | zero =>
    refine ⟨_, (finish_raised (ready nodup) rfl u).add (finish_unflagged (ready nodup) now), ?_⟩
    have there := (pass_sends e F.inv now fun _ => false).outputs_eq subset_rfl ▸ Program.outputs_nonneg ..
    have back := (pass_inv_sends e F.inv now fun _ => false).outputs_eq subset_rfl ▸ Program.outputs_nonneg ..
    rw [normSq_withAncilla] at there back
    simp only [Bool.false_eq_true, ite_false, withAncilla_zero, zero_add, unflagged]; linarith
  | succ j ih =>
    intro Y
    obtain ⟨Ψ, sends, length⟩ := ih (F := F.inv) (by rwa [Flagged.map_snd_inv, List.nodup_reverse]) (now + Y *ᵥ u)
      (Yᴴ *ᵥ (now + Y *ᵥ u) - u)
    have adjoint : Circuit.watched e.O e.side e.S (F.inv.map Prod.fst) = Yᴴ := by rw [Flagged.map_fst_inv, Circuit.watched_inv]
    refine ⟨Ψ, (((reflect_raised (ready nodup) rfl u).add (reflect_unflagged (ready nodup) rfl now)).append
      (((pass_inv_sends e F (-u) fun _ => false).add
        (pass_sends e F.inv (now + Y *ᵥ u) fun _ => false)).congr ?_ ?_)).append sends, ?_⟩
    · simp only [raised, Bool.false_eq_true, ite_false, mulVec_neg, neg_neg, add_assoc, ← withAncilla_add, add_comm now, Y]
    · simp only [raised, Bool.false_eq_true, ite_false, adjoint, add_assoc, ← withAncilla_add, sub_eq_add_neg, neg_add_cancel_left]
      exact add_comm ..
    · simp only [length, adjoint, unflagged, conjTranspose_conjTranspose]
      congr 2 <;> simp only [mulVec_add, mulVec_sub] <;> ring

theorem outputs_amplify (j : ℕ) (nodup : (F.map Prod.snd).Nodup) (Φ : Ket (A.Qubit → Bool)) {goal : Set (Bits a)} (sub : e.S ⊆ goal)
    {C : Circuit a b A.Qubit} (hC : F.map Prod.fst = C.inv) :
    (amplify j F).outputs e.O e.side e.S goal (withAncilla Φ fun _ => false) =
      normSq Φ - normSq (unflagged (C.watched e.O e.side e.S) j Φ (C.watched e.O e.side e.S *ᵥ Φ)) := by
  obtain ⟨Ψ, sends, length⟩ := amplify_sends (e := e) j nodup 0 Φ
  rw [raised_zero, zero_add] at sends
  rw [sends.outputs_eq sub, length, normSq_withAncilla, hC, Circuit.watched_inv, conjTranspose_conjTranspose, mulVec_zero, sub_zero,
    zero_add]

end OneWayToHiding.Segments
