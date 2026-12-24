import OTCombiners.Converse.Protocol
/-!
# An execution of the combined protocol consists of independent runs

Uniform inputs and tapes for the combined protocol amount to uniform inputs and tapes for each run, the true inputs, and
one unused bit for each run (`inputs_bijective`). A party's view is put together from its views of the runs, the request
and the reply (`view_inputs`).
-/
noncomputable section
namespace OTCombiners.Converse

variable {m K κ : ℕ} {X Y : Type} {s : Shape}

/-- The three input bits. -/
def transfer {n : ℕ} (e : Inputs n) : Transfer := (e.bit, e.choice)

theorem hiddenFrom_eq {n : ℕ} (e : Inputs n) (p : Party) : e.hiddenFrom p = (transfer e).hiddenFrom p := by
  cases p <;> rfl

theorem known_view {candidates : Fin m → OT s} {j : Fin m} (correct : (candidates j).IsCorrect) (p : Party)
    (e : Inputs (s.tape κ)) : known (call candidates) j ((candidates j).view κ p e) = (transfer e).knownTo p := by
  cases p
  · rfl
  · exact Prod.ext rfl (not_not.1 (Law.pr_eq_zero_iff.1 (correct κ) e (mem_support_unif e)))

def nthMessage (P : OT s) (e : Inputs (s.tape κ)) (i : ℕ) : Bitstring :=
  List.ofFn (P.next (e.view κ (speaker i) (P.transcript κ e i)))

@[simp] theorem length_nthMessage (P : OT s) (e : Inputs (s.tape κ)) (i : ℕ) :
    (nthMessage P e i).length = s.length κ := by
  rw [nthMessage, List.length_ofFn, Inputs.view_κ]

theorem transcript_eq_map (P : OT s) (e : Inputs (s.tape κ)) (k : ℕ) :
    P.transcript κ e k = (List.range k).map (nthMessage P e) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.map_append, ← ih]; rfl

/-- A party's tape, from its views of the runs. The sender of a run has two input bits, and its spare bit is cut off. -/
def joinTapes (n : ℕ) (spare : Fin K → Bool) (views : Fin K → View) : Bitstring :=
  join (n + 2) fun r => (views r).tape ++ ((views r).input ++ [spare r])

theorem pad_tape_append {n : ℕ} (x : Tape n) (l : Bitstring) :
    pad (n + 2) (List.ofFn x ++ l) = List.ofFn x ++ l.takeD 2 false := by
  rw [← pad, pad_eq_take, pad_eq_take]
  simp [List.take_append, List.take_of_length_le, Nat.add_sub_add_left]

namespace Scheme
variable (S : Scheme m K X Y) (candidates : Fin m → OT s)

theorem role_speaker (r : Fin K) (i : ℕ) : role (S.reversed r) (speaker (S.start r + i)) = speaker i := by
  unfold start
  cases S.reversed r <;> rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
    simp [role, speaker, Party.other, Nat.add_mod, h]

theorem start_le (r : Fin K) : S.start r ≤ 1 := Bool.toNat_le _

/-- The views of `p`, if the runs have the inputs and tapes `e`. -/
def views (p : Party) (e : Fin K → Inputs (s.tape κ)) (r : Fin K) : View :=
  (candidates (S.candidate r)).view κ (role (S.reversed r) p) (e r)

/-- The inputs and tapes of the combined protocol, from the true inputs, the spare bits and the runs. -/
def inputs (κ : ℕ) : Transfer × (Fin K → Bool) × (Fin K → Inputs (s.tape κ)) → Inputs (K * (s.tape κ + 2))
  | (x, spare, e) => ((x.1, fit (joinTapes (s.tape κ) spare (S.views candidates .alice e))),
      (x.2, fit (joinTapes (s.tape κ) spare (S.views candidates .bob e))))

theorem inputs_view (x : Transfer) (spare : Fin K → Bool) (e : Fin K → Inputs (s.tape κ)) (p : Party) (l) :
    (S.inputs candidates κ (x, spare, e)).view κ p l =
      ⟨κ, x.input p, joinTapes (s.tape κ) spare (S.views candidates p e), l⟩ := by
  cases p <;> exact congrArg (View.mk _ _ · _) (ofFn_fit.trans (pad_of_eq (length_join _)))

theorem inputs_bijective : Function.Bijective (S.inputs candidates κ) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨x, spare, e⟩ ⟨x', spare', e'⟩ same
    have run (r : Fin K) : spare r = spare' r ∧ e r = e' r := by
      have tape (p : Party) :=
        congrArg (fun E => piece (s.tape κ + 2) r (E.view κ (role (S.reversed r) p) []).tape) same
      simp only [inputs_view, joinTapes, piece_join, views, role_role] at tape
      have sender := tape .alice
      have receiver := tape .bob
      simp only [OT.view, Inputs.view, pad_tape_append] at sender receiver
      have sender := List.append_inj sender (by simp)
      have receiver := List.append_inj receiver (by simp)
      simp only [List.ofFn_inj, List.cons_append, List.nil_append, List.takeD, List.headD_cons, List.tail_cons,
        List.cons.injEq] at sender receiver
      exact ⟨receiver.2.2.1, Prod.ext (Prod.ext (funext (Bool.rec sender.2.1 sender.2.2.1)) sender.1)
        (Prod.ext receiver.2.1 receiver.1)⟩
    exact Prod.ext (congrArg transfer same) (Prod.ext (funext fun r => (run r).1) (funext fun r => (run r).2))
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_pow, ← pow_mul]
    ring

variable [Fintype X] [Fintype Y]

/-- Message number `k`, from the transcripts of the runs, the request and the reply. -/
def sent (s : Shape) (κ : ℕ) (transcripts : Fin K → List Bitstring) (last : X × Y) (k : ℕ) : Bitstring :=
  pad (K * s.length κ + Fintype.card X + Fintype.card Y) <|
    if k < rounds s κ then
      join (s.length κ) fun r => if S.start r ≤ k then (transcripts r).getD (k - S.start r) [] else []
    else if k = rounds s κ then write last.1 else write last.2

/-- A view of the first `k` messages of the combined protocol, put together from views of the runs. -/
def assemble (s : Shape) (κ : ℕ) (input : Bitstring) (spare : Fin K → Bool) (last : X × Y) (views : Fin K → View)
    (k : ℕ) : View :=
  ⟨κ, input, joinTapes (s.tape κ) spare views, (List.range k).map (S.sent s κ (fun r => (views r).messages) last)⟩

variable (x : Transfer) (input : Bitstring) (spare : Fin K → Bool) (last : X × Y) (e : Fin K → Inputs (s.tape κ))

theorem viewOfRun_assemble (p : Party) (r : Fin K) (k : ℕ) :
    S.viewOfRun s p r (S.assemble s κ input spare last (S.views candidates p e) k) =
      (e r).view κ (role (S.reversed r) p)
        ((candidates (S.candidate r)).transcript κ (e r) (min (s.messages κ) (k - S.start r))) := by
  have messages : (S.viewOfRun s p r (S.assemble s κ input spare last (S.views candidates p e) k)).messages =
      (candidates (S.candidate r)).transcript κ (e r) (min (s.messages κ) (k - S.start r)) := by
    refine List.ext_getElem (by simp [viewOfRun, assemble]) fun i _ hi => ?_
    have within : i < s.messages κ := by rw [OT.length_transcript] at hi; omega
    have early : S.start r + i < rounds s κ := by have := S.start_le r; unfold rounds; omega
    simp only [viewOfRun, assemble, List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range, sent]
    rw [ite_eq_left early, piece_pad_join (by omega)]
    simp [views, OT.view, transcript_eq_map _ _ (s.messages κ), transcript_eq_map _ _ (min _ _), within, pad_of_eq]
  rw [← messages]
  simp only [viewOfRun, assemble, joinTapes, piece_join, views]
  cases role (S.reversed r) p <;> simp [OT.view, Inputs.view, pad_tape_append, inputLength]

theorem messageOfRun_assemble (r : Fin K) (k : ℕ) :
    S.messageOfRun s (call candidates) (speaker k)
        (S.assemble s κ input spare last (S.views candidates (speaker k) e) k) r =
      if S.start r ≤ k then ((candidates (S.candidate r)).transcript κ (e r) (s.messages κ)).getD (k - S.start r) []
      else [] := by
  rw [messageOfRun, viewOfRun_assemble]
  by_cases started : S.start r ≤ k
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le started
    rw [transcript_eq_map _ _ (s.messages κ), role_speaker, Nat.add_sub_cancel_left]
    by_cases within : i < s.messages κ
    · rw [min_eq_right within.le]
      simp [assemble, within]
      rfl
    · simp [assemble, within]
  · simp [assemble, started]

variable {candidates} (correct : ∀ j, (candidates j).IsCorrect)
include correct

theorem knownOfRuns_assemble (p : Party) {k : ℕ} (late : rounds s κ ≤ k) :
    S.knownOfRuns s (call candidates) p (S.assemble s κ input spare last (S.views candidates p e) k) =
      S.knownTo p fun r => transfer (e r) := by
  funext r
  rw [knownOfRuns, viewOfRun_assemble, min_eq_left (by have := S.start_le r; unfold rounds at late; omega)]
  exact known_view (correct _) _ _

variable [Nonempty X] [Nonempty Y]

theorem view_transcript (p : Party) {k : ℕ} (hk : k ≤ rounds s κ + 2) :
    let E := S.inputs candidates κ (x, spare, e)
    E.view κ p ((S.protocol s (call candidates)).transcript κ E k) =
      S.assemble s κ (x.input p) spare (S.messages x fun r => transfer (e r)) (S.views candidates p e) k := by
  induction k generalizing p with
  | zero => exact S.inputs_view ..
  | succ k ih =>
    intro E
    have before := congrArg View.messages (ih p (by omega))
    rw [Inputs.view_messages] at before
    rw [OT.transcript, ih _ (by omega), before, inputs_view]
    refine congrArg (View.mk _ _ _) ?_
    rw [List.range_succ, List.map_append]
    refine congrArg (_ ++ [·]) (ofFn_fit.trans (congrArg (pad _) ?_))
    have length (input last views) : (S.assemble s κ input spare last views k).messages.length = k := by simp [assemble]
    rw [length, message.eq_def, length]
    refine if_ctx_congr Iff.rfl (fun _ => congrArg (join _) (funext fun r => ?_)) fun late => ?_
    · rw [messageOfRun_assemble]
      simp only [views, OT.view, Inputs.view_messages]
    · obtain rfl | rfl : k = rounds s κ ∨ k = rounds s κ + 1 := by omega
      · rw [show speaker (rounds s κ) = .bob by simp [speaker, rounds], ite_eq_left rfl]
        simp only [S.knownOfRuns_assemble _ _ _ _ correct _ le_rfl]
        rfl
      · rw [show speaker (rounds s κ + 1) = .alice by simp [speaker, rounds], ite_eq_right (by omega)]
        simp only [S.knownOfRuns_assemble _ _ _ _ correct _ (Nat.le_succ _)]
        refine congrArg (fun request => write (S.reply _ _ request)) ?_
        simpa [assemble, sent, messages] using read_pad_write (by omega) _

/-- **A party's view consists of its input, its views of the runs, the request and the reply.** -/
theorem view_inputs (p : Party) :
    (S.protocol s (call candidates)).view κ p (S.inputs candidates κ (x, spare, e)) =
      S.assemble s κ (x.input p) spare (S.messages x fun r => transfer (e r)) (S.views candidates p e)
        (rounds s κ + 2) :=
  S.view_transcript x spare e correct p le_rfl

/-- **The combined protocol never errs.** -/
theorem protocol_isCorrect (h : S.IsCorrect) : (S.protocol s (call candidates)).IsCorrect := by
  refine fun κ => Law.pr_eq_zero _ fun E => not_not.2 ?_
  obtain ⟨⟨x, spare, e⟩, rfl⟩ := (S.inputs_bijective candidates).2 E
  rw [S.view_inputs x spare e correct]
  refine (congrArg₂ (S.output x.2) (S.knownOfRuns_assemble _ _ _ _ correct _ (by omega)) ?_).trans (h x _)
  simpa [assemble, sent] using read_pad_write (by omega) _

end Scheme
end OTCombiners.Converse
