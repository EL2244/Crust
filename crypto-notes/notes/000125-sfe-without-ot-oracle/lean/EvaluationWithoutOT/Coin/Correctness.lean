import EvaluationWithoutOT.Coin.Protocol
import EvaluationWithoutOT.Coin.Draws
import EvaluationWithoutOT.OneOracle.Fixing.Avoid

/-!
# Two honest parties toss a perfect coin

They exchange all the tags, so both reach the last phase, whose backup bits are the dealer's outcome. Alice's mask makes
the result exactly uniform, even though the oracle is fixed.
-/

noncomputable section
namespace EvaluationWithoutOT.Coin
open Classical Dealer

variable {d : Dealer} {κ n k : ℕ} {mask : Party → Bool} {pk : Role → ℕ} {x : Session}

/-- The first `k` messages of an honest execution in the session `x`. -/
def honestMessages (n : ℕ) (mask : Party → Bool) (pk : Role → ℕ) (x : Session) (k : ℕ) : List BitString :=
  (List.range k).map fun i => message n (mask (turn i)) (pk !turn i) (if i = 0 then 0 else x (.tag (i - 1)))

theorem length_honestMessages : (honestMessages n mask pk x k).length = k := by simp [honestMessages]

theorem keyIn_honestMessages {j : Role} (fits : pk j < 2 ^ n) (sent : (if j then 0 else 1) < k) :
    keyIn n (honestMessages n mask pk x k) j = pk j := by
  rw [keyIn, honestMessages, List.getElem?_map, List.getElem?_range sent]
  cases j <;> simp [message, turn, readNumber_writeNumber_append fits]

theorem wordIn_honestMessages (fits : ∀ i < k, x (.tag i) < 2 ^ n) :
    wordIn n (honestMessages n mask pk x (k + 1)) = tags x k := by
  rw [wordIn, honestMessages, List.range_succ_eq_map, tags]
  simp only [List.map_cons, List.drop_succ_cons, List.drop_zero, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  simp [message, readNumber_writeNumber (fits i (List.mem_range.1 hi))]

/-- The two holders share the session `x`, and all numbers fit into the messages. -/
structure Partners (d : Dealer) (κ : ℕ) (h : Role → Holder) (x : Session) : Prop where
  session : ∀ j w, (h j).present (h !j).pk w = d.serve {j} ⟨0, w⟩ x
  pk : ∀ j, (h j).pk < 2 ^ width d κ
  tag : ∀ i < d.length, x (.tag i) < 2 ^ width d κ

variable {h : Role → Holder}

/-- Each party sends the next tag of the session. -/
theorem Partners.speak (both : Partners d κ h x) (le : k ≤ d.length) :
    honestMessages (width d κ) mask (fun j => (h j).pk) x k ++
      [speak d κ (!turn k) (h !turn k) (mask (turn k)) (honestMessages (width d κ) mask (fun j => (h j).pk) x k)] =
    honestMessages (width d κ) mask (fun j => (h j).pk) x (k + 1) := by
  conv_rhs => rw [honestMessages, List.range_succ, List.map_append]
  refine congrArg (fun tag => honestMessages (width d κ) mask (fun j => (h j).pk) x k ++
    [message (width d κ) (mask (turn k)) (h !turn k).pk tag]) ?_
  rcases k with _ | k
  · rfl
  have next : turn (k + 1) = !turn k := by
    rcases Nat.mod_two_eq_zero_or_one k with e | e <;> simp [turn, Nat.add_mod, e]
  rw [ite_eq_right (by simp [honestMessages]), wordIn_honestMessages fun i _ => both.tag i (by omega),
    keyIn_honestMessages (both.pk _) (by rcases k with _ | k; exacts [by decide, by split_ifs <;> omega]),
    both.session, serve, ite_eq_left (valid_tags (by omega))]
  simp [reply, reach, next, min_eq_left le, tags_succ]

/-- In the end each party has the mask plus the outcome. -/
theorem Partners.result (both : Partners d κ h x) (time : x .time ≤ d.W) (j : Role) :
    result d κ j (h j) (honestMessages (width d κ) mask (fun j => (h j).pk) x (d.length + 1)) =
      some (xor (mask alice) (x .outcome = 1)) := by
  have all : firstFailure (d.W + 1) (fun _ => True) = d.W + 1 := eq_of_forall_lt_iff fun v => by simp [lt_firstFailure]
  rw [Coin.result, lastBit_eq (E := fun _ => True) (z := backup x j) fun v le => ?_, all]
  · simp [backup, Nat.not_lt.2 time, maskIn, honestMessages, message, turn]
  · have lt := entry_lt (j := j) le
    have session (w : Word) : (h j).present
        (keyIn (width d κ) (honestMessages (width d κ) mask (fun j => (h j).pk) x (d.length + 1)) !j) w =
        d.serve {j} ⟨0, w⟩ x := by
      rw [keyIn_honestMessages (both.pk _) (by split_ifs <;> omega), both.session]
    rw [backupIn_eq le session, length_honestMessages, wordIn_honestMessages both.tag, take_tags lt.le,
      ite_eq_left ⟨by omega, rfl⟩, ite_eq_left trivial]

/-- The messages of two honest parties whose keys, taken from their tapes, share the session `x`. -/
theorem Partners.transcript {o : Query Request → Answer (Option Reply)} {tape : Party → BitString}
    (both : Partners d κ (fun j => holder κ j o (keyOn d (tape !j))) x) :
    let P := protocol d κ o
    P.transcript (P.honest alice [] (tape alice)) (P.honest bob [] (tape bob)) = honestMessages (width d κ)
      (fun p => maskOn d (tape p)) (fun j => (holder κ j o (keyOn d (tape !j))).pk) x (d.length + 1) := by
  intro P
  have whole (p v) : (P.say p v).take P.length = P.say p v := List.take_of_length_le (length_say ..).le
  suffices ∀ k ≤ d.length + 1, (P.extend (P.honest alice [] (tape alice)) (P.honest bob [] (tape bob)))^[k] [] =
      honestMessages (width d κ) (fun p => maskOn d (tape p)) (fun j => (holder κ j o (keyOn d (tape !j))).pk) x k from
    this _ le_rfl
  intro k le
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), ← both.speak (by omega), Protocol.extend, length_honestMessages]
    rcases Nat.mod_two_eq_zero_or_one k with e | e <;> simp only [turn, e, Protocol.honest] <;>
      exact congrArg (_ ++ [·]) (whole _ _)

/-! ## With a typical oracle -/

theorem publicKeys_le_width : d.service.publicKeys κ ≤ 2 ^ width d κ := by
  rw [width, pow_add 2 _ (κ + 4), pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by omega) _) 4)

theorem tag_lt_publicKeys (possible : x ∈ d.service.sessionLaw.support) (lt : k < d.length) :
    x (.tag k) < d.service.publicKeys κ := by
  have range : x (.tag k) ∈ (d.cellLaw (.tag k)).support :=
    d.map_cell (a := .tag k) lt ▸ Law.mem_support_map.2 ⟨_, possible, rfl⟩
  rw [cellLaw_tag, mem_support_uniformBelow (Nat.succ_pos _)] at range
  have square : d.keys ^ 2 < (d.keys + 1) ^ 4 :=
    (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)).trans_le (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  exact lt_of_lt_of_le (b := (d.keys + 1) ^ 4 * 2) (by omega) (d.service.le_publicKeys κ)

variable {Δ : ℕ → Dealer} {O : Tables Addr}

/-- There is no collision, so any two keys find their common session. -/
theorem partners_of_typical (typical : Typical (services Δ) O) {sk : Role → ℕ} (valid : ∀ j, sk j < (Δ κ).keys) :
    Partners (Δ κ) κ (fun j => holder κ j (oracle (services Δ) O) (sk j)) (session O κ sk) where
  session j w := by
    have header : pairFor j (O (.gen ⟨κ, j, sk j⟩)) (O (.gen ⟨κ, !j, sk !j⟩)) = fun i => O (.gen ⟨κ, i, sk i⟩) :=
      funext fun i => by cases i <;> cases j <;> rfl
    simp only [holder_oracle O (valid _), holderIn, surroundings, sessionOf, header,
      (typical.collisionFree κ).resolve_eq valid, Option.map_some, Option.bind_some]
  pk j := (typical.gen_lt ⟨κ, j, sk j⟩).trans_le publicKeys_le_width
  tag _ lt := (tag_lt_publicKeys (typical.session_mem valid) lt).trans_le publicKeys_le_width

/-- Both parties output Alice's mask plus the outcome of their session. -/
theorem output_honest (typical : Typical (services Δ) O) (power : (Δ κ).keys = 2 ^ keyBits (Δ κ)) (p : Party)
    (a b : BitString) :
    let P := protocol (Δ κ) κ (oracle (services Δ) O)
    P.output p ⟨[], cond p b a, P.transcript (P.honest alice [] a) (P.honest bob [] b)⟩ =
      xor (maskOn (Δ κ) a) (session O κ (cond · (keyOn (Δ κ) a) (keyOn (Δ κ) b)) .outcome = 1) := by
  intro P
  have keys : (cond · (keyOn (Δ κ) a) (keyOn (Δ κ) b)) = fun j => keyOn (Δ κ) (cond (!j) b a) :=
    funext fun j => by cases j <;> rfl
  have valid (j : Role) : keyOn (Δ κ) (cond (!j) b a) < (Δ κ).keys := (readNumber_lt ..).trans_eq power.symm
  have both := partners_of_typical typical valid
  have result := both.result (mask := fun p => maskOn (Δ κ) (cond p b a)) (time_range (typical.session_mem valid)).2
  rw [keys, show P.transcript (P.honest alice [] a) (P.honest bob [] b) = _ from both.transcript (tape := (cond · b a))]
  cases p
  exacts [congrArg (Option.getD · _) (result true), congrArg (Option.getD · _) (result false)]

/-- **The honest outputs are equal and uniform.** -/
theorem outputs_protocol (typical : Typical (services Δ) O) (power : (Δ κ).keys = 2 ^ keyBits (Δ κ)) :
    (protocol (Δ κ) κ (oracle (services Δ) O)).outputs [] [] = law fun b : Bool => (b, b) := by
  refine Law.ext' fun φ => ?_
  let payoff (mask outcome : Bool) := φ (xor mask outcome, xor mask outcome)
  have masked (outcome : Bool) :
      ((unif Bool).ex fun mask => (unif Bool).ex fun _ => payoff mask outcome) = (unif Bool).ex fun b => φ (b, b) := by
    simp only [Law.ex_const]
    cases outcome <;> simp [payoff, ex_unif_bool, add_comm]
  have ofAlice := output_honest typical power false
  have ofBob := output_honest typical power true
  simp only [Bool.cond_false, Bool.cond_true] at ofAlice ofBob
  simp only [Protocol.outputs, Protocol.views, Law.ex_map, Law.ex_prod', ofAlice, ofBob, ex_law]
  -- Fix Bob's tape and Alice's key. Her mask is still uniform.
  refine (Law.ex_congr _ fun b => ?_).trans (Law.ex_const ..)
  refine (ex_tape power fun a mask _ => payoff mask (session O κ (cond · a (keyOn (Δ κ) b)) .outcome = 1)).trans ?_
  exact (Law.ex_congr _ fun a => masked _).trans (Law.ex_const ..)

end EvaluationWithoutOT.Coin
