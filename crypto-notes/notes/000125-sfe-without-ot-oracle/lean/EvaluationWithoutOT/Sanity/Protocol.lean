import EvaluationWithoutOT.Sanity.Beaver
import EvaluationWithoutOT.OneOracle.Distinguishing
import EvaluationWithoutOT.Sessions.Privacy

/-!
# An oracle that does give OT

Each session holds the pads for one run of Beaver's protocol, and each role may read its share. The parties exchange
public keys to name a session. If there are no inputs, then Alice offers a random bit and Bob takes it, which is a key
agreement.
-/

noncomputable section
namespace EvaluationWithoutOT.Sanity
open Shared
open Cryptography (QueryAlg)

/-! ## The oracle -/

def keyBits (κ : ℕ) : ℕ := 2 * κ

def publicBits (κ : ℕ) : ℕ := (keyBits κ + 1) * 4 + (κ + 4)

/-- A session has one cell, whose three bits are the index and the pads. -/
def Pads.code (z : Pads) : ℕ := z.1.toNat + 2 * z.2.1.toNat + 4 * z.2.2.toNat

def pads (x : Unit → ℕ) : Pads := (x () % 2 = 1, x () / 2 % 2 = 1, x () / 4 = 1)

open Classical in
def service (κ : ℕ) : Service Unit Role (Bool × Bool) where
  keys := 2 ^ keyBits κ
  cells := {()}
  cellLaw _ := law Pads.code
  serve shown p x := if p ∈ shown then share p (pads x) else default
  price _ := 0

theorem pads_uniform (κ : ℕ) : (service κ).sessionLaw.map pads = unif Pads := by
  refine (congrArg (Law.map · fun v => pads fun _ => v)
    (randomCells_map_of_mem (fun _ => law Pads.code) (Finset.mem_singleton_self ()))).trans ?_
  exact (law_congr (X := fun z : Pads => pads fun _ => z.code) (by decide)).trans law_id

theorem publicKeys_le (κ : ℕ) : (service κ).publicKeys κ ≤ 2 ^ publicBits κ := by
  rw [publicBits, pow_add 2 _ (κ + 4), pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)) 4)

theorem polySize : PolySize service := by
  refine ⟨fun κ => 2 * κ + 3, by fun_prop, fun κ =>
    ⟨Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right ..), Nat.two_pow_pos _, fun _ _ v hv => ?_, fun _ =>
      ⟨{()}, by simp, fun _ x y e => congrArg _ (funext fun a => e a (Finset.mem_singleton_self ()))⟩⟩⟩
  obtain ⟨z, rfl⟩ := mem_support_law.1 hv
  exact ((by decide : ∀ z : Pads, z.code ≤ 2 ^ 3) z).trans (Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_left ..))

/-! ## The protocol -/

/-- A tape has a secret key, and then enough spare bits to be as long as any message. -/
def tapeLength (κ : ℕ) : ℕ := publicBits κ + 1 + keyBits κ

/-- Alice's two bits, from her input or else from the spare part of her tape. -/
def offer (input spare : BitString) : Bool × Bool := (input.headD (spare.headD false), input.tail.headD false)

/-- Where `p` finds the other party's public key. -/
def otherKey (p : Party) (l : List BitString) : BitString := if p = bob then l.headD [] else (l.tail.headD []).tail

/-- A party finds its public key and its share. -/
def lookUp (κ : ℕ) (p : Party) (v : View) : QueryAlg (Query Role) (Answer (Bool × Bool)) (ℕ × Option (Bool × Bool)) :=
  let sk := readNumber (keyBits κ) v.tape
  let other := readNumber (publicBits κ) (otherKey p v.messages)
  .ask (.gen ⟨κ, p, sk⟩) fun
    | .number own =>
      .ask (.ask ⟨κ, fun j => if j = p then own else other⟩ (fun j => if j = p then some sk else none) p) fun a =>
        .ret (own, match a with | .reply mine => mine | _ => none)
    | _ => .ret default

/-- Alice sends her public key, Bob sends his together with his shift, and Alice sends her masked bits. -/
def message (κ : ℕ) (v : View) (pk : ℕ) (mine : Option (Bool × Bool)) : BitString :=
  match v.messages with
  | [] => writeNumber (publicBits κ) pk
  | [_] => shift (v.input.headD false) mine :: writeNumber (publicBits κ) pk
  | _ :: m :: _ => masked (offer v.input (v.tape.drop (keyBits κ))) (m.headD false) mine

def protocol (κ : ℕ) : QueryProtocol (Query Role) (Answer (Bool × Bool)) Bool where
  rounds := 3
  length := tapeLength κ
  say p v := (lookUp κ p v).map fun z => message κ v z.1 z.2
  output p v := (lookUp κ p v).map fun z =>
    if p = bob then unmask (v.input.headD false) (v.messages.getD 2 []) z.2
    else (offer v.input (v.tape.drop (keyBits κ))).1

theorem le_tapeLength (κ : ℕ) : κ + 3 ≤ tapeLength κ := by unfold tapeLength publicBits; omega

theorem length_message (κ : ℕ) (v : View) (pk : ℕ) (mine : Option (Bool × Bool)) :
    (message κ v pk mine).length ≤ tapeLength κ := by
  have long := le_tapeLength κ
  unfold message tapeLength at *
  split <;> simp [masked] <;> omega

theorem runs : (sessionsOracle service).Runs Set.univ protocol := by
  refine ⟨tapeLength, by unfold tapeLength publicBits keyBits; fun_prop, fun κ => ?_⟩
  have long := le_tapeLength κ
  have twoQueries (p : Party) (v : View) : (lookUp κ p v).AsksWithin (cheap service κ) 2 :=
    ⟨Nat.le_refl κ, fun a => by cases a <;> simp [cheap, price, service]⟩
  have few (p : Party) (v : View) :
      (lookUp κ p v).AsksWithin (Set.univ ∩ (sessionsOracle service).cheap (tapeLength κ)) (tapeLength κ) :=
    (twoQueries p v).mono (fun _ h => ⟨trivial, Nat.le_trans h (by omega)⟩) (by omega)
  exact ⟨⟨show 3 ≤ _ by omega, le_rfl, fun p v => (few p v).map _, fun p v => (few p v).map _⟩, fun o p v =>
    ⟨by simpa only [protocol, QueryAlg.run_map] using length_message κ v _ _, (codeLength_bit _).trans (by omega)⟩⟩

/-! ## An honest execution -/

/-- The three messages, from the public keys, the inputs and the pads. -/
def talk (κ : ℕ) (pk : Role → ℕ) (i : Inputs) (z : Option Pads) : List BitString :=
  [writeNumber (publicBits κ) (pk alice), shift i.choice (z.map (share bob)) :: writeNumber (publicBits κ) (pk bob),
    masked i.bits (shift i.choice (z.map (share bob))) (z.map (share alice))]

variable (O : Tables Unit) (κ : ℕ)

/-- The pads in the session of two secret keys, or `none` after a collision. -/
def padsOf (sk : Role → ℕ) : Option Pads := (sessionOf service O ⟨κ, fun j => O (.gen ⟨κ, j, sk j⟩)⟩).map pads

/-- The three messages, from the secret keys and the inputs. -/
def heard (sk : Role → ℕ) (i : Inputs) : List BitString := talk κ (fun j => O (.gen ⟨κ, j, sk j⟩)) i (padsOf O κ sk)

/-- The protocol, run on the tables `O`. -/
abbrev real : Protocol Bool := (protocol κ).run (oracle service O)

abbrev randomKey : Law ℕ := uniformBelow (2 ^ keyBits κ)

abbrev spareTape : Law BitString := randomString (publicBits κ + 1)

variable {O κ}

section
variable (range : ∀ k, O (.gen k) < (service k.κ).publicKeys k.κ)
include range

theorem run_lookUp (sk : Role → ℕ) (p : Party) (v : View) (own : readNumber (keyBits κ) v.tape = sk p)
    (other : otherKey p v.messages = writeNumber (publicBits κ) (O (.gen ⟨κ, !p, sk !p⟩))) :
    (lookUp κ p v).run (oracle service O) = (O (.gen ⟨κ, p, sk p⟩), (padsOf O κ sk).map (share p)) := by
  have fits : O (.gen ⟨κ, !p, sk !p⟩) < 2 ^ publicBits κ := (range _).trans_le (publicKeys_le κ)
  have header : (fun j => if j = p then O (.gen ⟨κ, p, sk p⟩) else O (.gen ⟨κ, !p, sk !p⟩)) =
      fun j => O (.gen ⟨κ, j, sk j⟩) :=
    funext fun j => by cases j <;> cases p <;> rfl
  simp only [lookUp, own, other, readNumber_writeNumber fits, QueryAlg.run_ask, QueryAlg.run_ret, oracle, header,
    padsOf, sessionOf]
  cases found : resolve service O ⟨κ, fun j => O (.gen ⟨κ, j, sk j⟩)⟩ with
  | none => rfl
  | some sk' =>
    have same : sk' p = sk p := eq_of_resolve found ⟨own.ge.trans_lt (readNumber_lt ..), rfl⟩
    simp [service, same]

theorem history_eq (r : Secret × Secret) (sk : Role → ℕ) (own : ∀ p, readNumber (keyBits κ) (side r p).2 = sk p) :
    (real O κ).history r 3 = heard O κ sk (offer r.1.1 (r.1.2.drop (keyBits κ)), r.2.1.headD false) := by
  have next (p : Party) (v : View) : (real O κ).next p v =
      message κ v ((lookUp κ p v).run (oracle service O)).1 ((lookUp κ p v).run (oracle service O)).2 :=
    (congrArg _ (QueryAlg.run_map ..)).trans (List.take_of_length_le (length_message ..))
  have first : (real O κ).history r 1 = [writeNumber (publicBits κ) (O (.gen ⟨κ, alice, sk alice⟩))] := by
    rw [Protocol.history, next, ← own]; rfl
  have second : (real O κ).history r 2 = (heard O κ sk (default, r.2.1.headD false)).take 2 := by
    rw [Protocol.history, first, next, run_lookUp range sk _ _ (own _) rfl]; rfl
  rw [Protocol.history, second, next, run_lookUp range sk _ _ (own _) rfl]; rfl

/-- An execution, in terms of the spare parts of the two tapes and the two secret keys. -/
theorem ex_views (x y : BitString) (φ : View × View → ℝ) : ((real O κ).views x y).ex φ =
    (spareTape κ).ex fun ρ => (spareTape κ).ex fun ρ' => (randomKey κ).ex fun a => (randomKey κ).ex fun b =>
      φ (⟨x, writeNumber (keyBits κ) a ++ ρ, heard O κ (side (a, b)) (offer x ρ, y.headD false)⟩,
        ⟨y, writeNumber (keyBits κ) b ++ ρ', heard O κ (side (a, b)) (offer x ρ, y.headD false)⟩) := by
  rw [Protocol.views_eq, show (real O κ).length = publicBits κ + 1 + keyBits κ from rfl,
    show (real O κ).rounds = 3 from rfl]
  simp only [secret, Law.ex_map, Law.ex_prod, ex_randomString_split (keyBits κ)]
  refine Law.ex_congr _ fun ρ => (Law.ex_comm ..).trans (Law.ex_congr _ fun ρ' =>
    Law.ex_congr_support _ fun a ha => Law.ex_congr_support _ fun b hb => ?_)
  rw [mem_support_uniformBelow (Nat.two_pow_pos _)] at ha hb
  have messages := history_eq range ((x, writeNumber (keyBits κ) a ++ ρ), (y, writeNumber (keyBits κ) b ++ ρ'))
    (side (a, b)) (Bool.forall_bool.2 ⟨readNumber_writeNumber_append ha _, readNumber_writeNumber_append hb _⟩)
  simp only [List.drop_left' (length_writeNumber ..)] at messages
  simp only [Protocol.view, messages]
  rfl

end

/-- Alice outputs her first bit. -/
theorem output_alice (a : ℕ) (x ρ : BitString) (l : List BitString) :
    (real O κ).output alice ⟨x, writeNumber (keyBits κ) a ++ ρ, l⟩ = (offer x ρ).1 :=
  (QueryAlg.run_map ..).trans (by simp [List.drop_left' (length_writeNumber ..)])

/-- Without collisions, Bob outputs the bit that he chose. -/
theorem output_bob (typical : Typical service O) {a b : ℕ} (ha : a ∈ (randomKey κ).support)
    (hb : b ∈ (randomKey κ).support) (y ρ : BitString) (s : Bool × Bool) :
    (real O κ).output bob ⟨y, writeNumber (keyBits κ) b ++ ρ, heard O κ (side (a, b)) (s, y.headD false)⟩ =
      side s (y.headD false) := by
  rw [mem_support_uniformBelow (Nat.two_pow_pos _)] at ha hb
  obtain ⟨z, found⟩ : ∃ z, padsOf O κ (side (a, b)) = some z := by
    rw [padsOf, sessionOf, (typical.collisionFree κ).resolve_eq (sk := side (a, b)) (Bool.forall_bool.2 ⟨ha, hb⟩)]
    exact ⟨_, rfl⟩
  refine (QueryAlg.run_map ..).trans ?_
  rw [run_lookUp typical.gen_lt (side (a, b)) true _ (readNumber_writeNumber_append hb _) rfl, heard, found]
  exact beaver_correct z s _

end EvaluationWithoutOT.Sanity
