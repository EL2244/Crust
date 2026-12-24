import OTCombiners.Candidates.Oracle
/-!
# Exchanging the secret with a decoy

In an execution of the ideal OT, a party is shown a word whose preimage, the *secret*, contains the bit that it must not
learn. Take a *decoy*, with the opposite bit and fresh coins, and let the two preimages exchange their words. The
party's view stays the same, and so does the answer to every query that mentions neither the secret nor the decoy.
-/
noncomputable section
namespace OTCombiners

variable {n : ℕ}

namespace Inputs
variable (e : Inputs n)

/-- The paper's `x`: Bob's choice, a bit that is not used, and his coins. -/
def request : Input n := ((e.choice, false), e.2.2)

/-- The paper's `w`: Alice's bits and her coins. -/
def reply : Input n := ((e.bit false, e.bit true), e.1.2)

def secretFrom : Party → Input n
  | .alice => e.request
  | .bob => e.reply

/-- The bit that is hidden from a party is flipped, and the other party gets the tape `r`. -/
def decoy (r : Tape n) : Party → Inputs n
  | .alice => (e.1, (!e.choice, r))
  | .bob => ((fun b => if b = e.choice then e.bit b else !e.bit b, r), e.2)

variable (r : Tape n) (p : Party)

@[simp] theorem hiddenFrom_decoy : (e.decoy r p).hiddenFrom p = !e.hiddenFrom p := by
  cases p <;> simp [decoy, hiddenFrom, bit, choice]

@[simp] theorem coins_decoy : ((e.decoy r p).secretFrom p).2 = r := by cases p <;> rfl

@[simp] theorem decoy_decoy : (e.decoy r p).decoy (e.secretFrom p).2 p = e := by
  obtain ⟨⟨s, _⟩, c, _⟩ := e
  cases p <;> simp +contextual [decoy, secretFrom, request, reply, bit, choice, funext_iff]

end Inputs

/-- The view of a party in Protocol 5.2, when the ideal OT gives the answers `O`. -/
def idealView (O : Query n → Bitstring) (p : Party) (e : Inputs n) : View :=
  e.view n p [O (.msg none e.request), O (.msg (some (fit (O (.msg none e.request)))) e.reply)]

/-- The coins of the preimage that a query mentions. -/
def Query.coins : Query n → Option (Tape n)
  | .msg _ x | .out x _ => some x.2
  | .inv _ _ => none

namespace IdealOT
variable (π : IdealOT n)

/-- At the index `τ`, the inputs `a` and `b` exchange their words. -/
def swapAt (τ : Option (Word n)) (a b : Input n) : IdealOT n := fun τ' =>
  if τ' = τ then (Equiv.swap a b).toEmbedding.trans (π τ') else π τ'

theorem swapAt_apply (τ τ' : Option (Word n)) (a b x : Input n) :
    π.swapAt τ a b τ' x = π τ' (if τ' = τ then Equiv.swap a b x else x) := by
  unfold swapAt
  split_ifs <;> rfl

theorem swapAt_swapAt (τ : Option (Word n)) (a b : Input n) : (π.swapAt τ a b).swapAt τ b a = π :=
  funext fun τ' => DFunLike.ext _ _ fun x => by
    by_cases h : τ' = τ <;> simp [swapAt_apply, h, Equiv.swap_comm b a]

/-- The only query that inverts a word is `Out`, and it shows no more than the chosen bit. -/
theorem answer_swapAt {τ : Option (Word n)} {a b : Input n} {q : Query n}
    (chosen : ∀ x, some (π none x) = τ → select x a = select x b) (ha : q.coins ≠ some a.2) (hb : q.coins ≠ some b.2) :
    (π.swapAt τ a b).answer False q = π.answer False q := by
  have other {x : Input n} (h : q.coins = some x.2) (τ') : π.swapAt τ a b τ' x = π τ' x := by
    rw [swapAt_apply, Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact ha h) (by rintro rfl; exact hb h), ite_self]
  cases q with
  | msg τ' x => exact congrArg List.ofFn (other rfl τ')
  | inv => simp [answer]
  | out x y =>
    simp only [answer, other rfl]
    simp only [swapAt_apply]
    split_ifs with h
    · have same (w : Input n) : select x (Equiv.swap a b w) = select x w := by
        rw [Equiv.swap_apply_def]
        split_ifs <;> simp [*, chosen x h]
      refine congrArg theBit (funext fun c => propext ⟨?_, ?_⟩) <;>
        exact fun ⟨w, hw⟩ => ⟨Equiv.swap a b w, by simpa only [same, Equiv.swap_apply_self] using hw⟩
    · rfl

/-- The index of the word whose preimage is secret from a party. -/
def secretIndex (e : Inputs n) : Party → Option (Word n)
  | .alice => none
  | .bob => some (π none e.request)

variable (e : Inputs n) (r : Tape n) (p : Party)

/-- The secret and the decoy with the coins `r` exchange their words. -/
def exchange : IdealOT n := π.swapAt (π.secretIndex e p) (e.secretFrom p) ((e.decoy r p).secretFrom p)

@[simp] theorem exchange_exchange : (π.exchange e r p).exchange (e.decoy r p) (e.secretFrom p).2 p = π := by
  have : (π.exchange e r p).secretIndex (e.decoy r p) p = π.secretIndex e p := by cases p <;> rfl
  rw [exchange, this, Inputs.decoy_decoy, exchange, swapAt_swapAt]

/-- The party sees the same in both executions. -/
theorem view_exchange :
    idealView ((π.exchange e r p).answer False) p (e.decoy r p) = idealView (π.answer False) p e := by
  have request : (e.decoy r .bob).request = e.request := rfl
  have reply : (e.decoy r .alice).reply = e.reply := rfl
  have own : (e.decoy r p).view n p = e.view n p := by cases p <;> rfl
  rw [idealView, idealView, own]
  cases p <;> simp [answer, exchange, swapAt_apply, secretIndex, Inputs.secretFrom, request, reply, -List.ofFn_succ]

/-- It can tell them apart only by a query that mentions the secret or the decoy. -/
theorem answer_exchange {q : Query n} (secret : q.coins ≠ some (e.secretFrom p).2) (decoy : q.coins ≠ some r) :
    (π.exchange e r p).answer False q = π.answer False q := by
  refine π.answer_swapAt (fun x h => ?_) secret (by rwa [Inputs.coins_decoy])
  cases p
  · cases h
  · obtain rfl : x = e.request := (π none).injective (Option.some.inj h)
    obtain ⟨_, _ | _, _⟩ := e <;> rfl

end IdealOT
end OTCombiners
