import MALowerBound.OracleSpace.Dialogues
import MALowerBound.OracleSpace.Rounds
import MALowerBound.OracleSpace.Asking
import Shared.Complexity.Machines.PSPACE

/-!
# What oracle machines can do in polynomial space

They can do whatever ordinary machines can, and they decide the polynomial hierarchy with their oracle. For the second
fact, a language of the hierarchy is decided by a dialogue (`Dialogues`), a stack machine computes the rounds of the
dialogue (`Rounds`), and an oracle machine puts its questions (`Asking`).
-/

noncomputable section

namespace MALowerBound

open Complexity

variable {A L : Lang}

/-- An ordinary machine is an oracle machine without query states. -/
theorem DSPACE_subset_DSPACEWith (A : Lang) (S : ℕ → ℕ) : DSPACE S ⊆ DSPACEWith A S := by
  rintro L ⟨M, c, h⟩
  let M' : OracleMachine := ⟨M, fun _ => none⟩
  have same (x t) : M'.runWith A x t = M.run x t := by
    have step : M'.stepWith A x = M.step x := funext fun ⟨q, _, _, _, _⟩ => by cases q <;> rfl
    rw [OracleMachine.runWith, step]
    simpa using (M.run_add x 0 t).symm
  refine ⟨M', c + 1, fun x => ?_⟩
  obtain ⟨⟨t, out⟩, space⟩ := h x
  simp only [same]
  refine ⟨⟨t, out⟩, fun u => ⟨?_, fun k => (space u k).trans (by gcongr <;> omega)⟩⟩
  refine (M.output_prefix x (Nat.le_add_right u t)).length_le.trans ?_
  rw [(out.mono (Nat.le_add_left t u)).2, List.length_singleton]
  omega

theorem PSPACE_subset_PSPACEWith (A : Lang) : PSPACE ⊆ PSPACEWith A :=
  fun _ h => h.imp fun _ h => DSPACE_subset_DSPACEWith A _ h

/-- The exponent of the space bound may be taken to be positive. -/
theorem exists_exponent_of_mem_PSPACEWith (h : L ∈ PSPACEWith A) : ∃ a, 1 ≤ a ∧ L ∈ DSPACEWith A fun n => n ^ a := by
  obtain ⟨_ | a, h⟩ := h
  · obtain ⟨M, c, h⟩ := h
    have le (n : ℕ) : c * n ^ 0 + c ≤ 2 * c * n ^ 1 + 2 * c := by rw [pow_zero]; omega
    exact ⟨1, le_rfl, M, 2 * c, fun x => (h x).imp_right fun within t =>
      ⟨(within t).1.trans (le _), fun k => ((within t).2 k).trans (le _)⟩⟩
  · exact ⟨a + 1, Nat.succ_pos a, h⟩

/-- What the machine prints and what it keeps at the end of a round: a question and the state, or the verdict. -/
def Dialogue.message {σ : Type} [Coded σ] (D : Dialogue σ) (r : σ ⊕ Bool) : List Bool × Option σ :=
  r.elim (fun s => (D.question s, some s)) fun v => ([v], none)

/-- An oracle machine conducts a dialogue in polynomial space. -/
theorem ByDialogue_subset_PSPACEWith : ByDialogue A ⊆ PSPACEWith A := by
  rintro L ⟨σ, _, D, b, hb, ends⟩
  -- The terms for the first round and for the later ones, and the machines for these terms.
  obtain ⟨first, cost, hcost, eval⟩ : PTime enc fun x => D.message (.inl (D.start x)) := by
    unfold Dialogue.message; polytime [D.fast_start, D.fast_question]
  have later (a : Bool) : PTime enc fun o : Option σ => D.message (o.elim (.inr a) fun s => D.next s a) := by
    unfold Dialogue.message; polytime [D.fast_next, D.fast_question]
  choose reply cost' hcost' eval' using later
  obtain ⟨Q, _, S, resume, prints⟩ := exists_stackMachine first reply
  obtain ⟨M, finishes⟩ := exists_oracleMachine S Stacks.M resume
  -- One polynomial bounds the cost of all the rounds.
  obtain ⟨B, hB, le⟩ := PBound.uniform (m := fun (_ : List Bool) o => cost' true o + cost' false o)
    (((hcost' true).add (hcost' false)).pull _ PTime.var) (hb.add (.const 2))
  let N (x : List Bool) := (enc x).size + cost x + (b x + 2 + B x)
  have hN : PBound enc N := (PBound.size.add hcost).add ((hb.add (.const 2)).add hB)
  obtain ⟨c, hc⟩ := PBound.exists_le_length_pow (n := fun x => roundSpace (N x))
    ((hN.mul ((PBound.const 60).mul hN)).add ((PBound.const 50).mul hN))
  have talk {x v r} (ends : D.Ends A (b x) v r) :
      ∀ d, Prints S x (roundSpace (N x)) d (D.message r).1 (enc (D.message r).2) →
      Converses S Stacks.M resume A x [v] (roundSpace (N x)) d := by
    induction ends with
    | verdict => exact fun d h => .last h.1 h.2 rfl
    | @ask s small _ ih =>
      have size : (enc (some s)).size ≤ b x + 2 := Nat.add_le_add_right small 2
      have cheap (a) : (enc (some s)).size + cost' a (some s) ≤ N x := by
        have := le x _ size
        dsimp only [N]
        cases a <;> omega
      exact fun d h => .ask h.1 h.2 rfl (ih _ (prints.2 _ (eval' _ (some s)) (cheap _)))
  refine ⟨c, M, 3 ^ c, fun x => ?_⟩
  have enough := (hc x).trans (add_two_pow_le ..)
  exact (finishes (talk (ends x) _ (prints.1 (eval x) (Nat.le_add_right ..)))).imp_right fun within t =>
    ⟨(within t).1.trans enough, fun k => ((within t).2 k).trans enough⟩

/-- **The polynomial hierarchy with an oracle lies in polynomial space with that oracle.** -/
theorem alternating_subset_PSPACEWith (A : Lang) (k : ℕ) : alternating (PWith {A}) k ⊆ PSPACEWith A :=
  (alternating_subset_ByDialogue k).trans ByDialogue_subset_PSPACEWith

theorem NPWith_subset_PSPACEWith (A : Lang) : NPWith A ⊆ PSPACEWith A :=
  (withWitness_mono co_PWith.symm.subset).trans (alternating_subset_PSPACEWith A 1)

end MALowerBound
