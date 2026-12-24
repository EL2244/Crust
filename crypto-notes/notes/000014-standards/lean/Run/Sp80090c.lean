import Run.Sp80090b
import Standards.Sp80090c

/-!
The entropy sources are a queue of answers, where -1 and -2 stand for ERROR_FLAG and CATASTROPHIC_ERROR_FLAG. An
operation shows the arguments of its calls to the sources and then its result.

The operation `RBG` takes two designs, a conditioning function, the kinds of sources, the choices of sections 5 and 6,
the answers and a sequence of commands. The first DRBG is that of an RBG2 or RBG3 construction, and the second is its
child or an RBG1 construction. A command whose precondition does not hold gives `fail`.
-/
namespace Run.Sp80090c
open Standards Standards.Sp80090a Standards.Sp80090b Standards.Sp80090c Run.Sp80090a Run.Sp80090b
open Modes (bits)

def method (m : Int) : Method := if m = 1 then .Method_1 else .Method_2

def optional : Int → Option Nat
  | .ofNat n => n
  | _ => none

def sources (takes : Nat → Prop) [DecidablePred takes] : EntropySources takes Queue := fun n m id (queue, log) =>
  let answer := match queue.head? with
    | some (.int (-2)) => .error .CATASTROPHIC_ERROR_FLAG
    | x => match x.bind bits with
      | some X => if h : _ then .ok ⟨X, h⟩ else .error .ERROR_FLAG
      | none => .error .ERROR_FLAG
  (answer, queue.tail, log ++ [.int n, .int (if m = .Method_1 then 1 else 2), .int (id.elim (-1) (·))])

/-- A mechanism that outputs zeros and never requires a reseed. -/
def idle (P : Limits) : Design :=
  ⟨⟨P, 1, id, Unit, fun _ _ _ _ => (), fun _ _ _ => (), fun _ n _ => some (zeros n, ()), by simp⟩, none⟩

/-- The kind, the primitive, the limits and the number of internal states. -/
def design (f : (M : Design) → Option (PLift M.Highest) → Nat → List Value → Option (List Value)) :
    List Value → Option (List Value)
  | .int kind :: .int (.ofNat p) :: rest => do
    let (P, .int (.ofNat k) :: rest) ← limits rest | none
    let f (M : Design) (entry : Option Nat) (top : entry = some P.highest_supported_security_strength → M.Highest) :=
      f M (if e : _ then some ⟨top e⟩ else none) k rest
    match kind with
    | 0 => if h : _ then f (.Hash_DRBG (← hashes[p]?).2 P h) _ .Hash_DRBG else none
    | 1 => if h : _ then f (.HMAC_DRBG (← hashes[p]?).2 P h) _ .HMAC_DRBG else none
    | 4 => f (idle P) none nofun
    | _ =>
      let ⟨E, a⟩ ← aes (.int p)
      let c ← counter E 128
      let entry := some (Table3.cipher E a)
      if kind = 2 then if h : _ then f (.CTR_DRBG E c P h) entry (.CTR_DRBG <| Option.some.inj ·) else none
      else if h : _ then f (.CTR_DRBG_df E c P h) entry (.CTR_DRBG_df <| Option.some.inj ·) else none
  | _ => none

def input (M : Design) (x : Value) : Option {X : Bits // M.unit ∣ X.length} := do
  let X ← bits x
  if h : _ then some ⟨X, h⟩ else none

section
variable {M M' : Design} {k k' : Nat} (top : Option (PLift M.Highest)) (S : Sources Queue) (m : Method) (B : Bool)

abbrev World (M M' : Design) (k k' : Nat) := DRBG M'.toMechanism k' (RS M.limited k Queue)

partial def script (D : World M M' k k') (G : Option (RBG1 M' k')) (commands : List Value) : Option (List Value) :=
  let how : Option (Reseeding Queue) := if h : _ then some (S.reseeding M (if B then some (sources _) else none) h) else none
  let next {α : Type} (f : α → Value) (call : Call (World M M' k k') α) (rest : List Value) (G := G) := do
    let (r, D) := call D
    let q := D.source.source
    some (q.2 ++ status f r :: (← script {D with source := {D.source with source := (q.1, [])}} G rest))
  let given {α β : Type} (x : Option β) (f : α → Value) (call : β → Call (World M M' k k') α) (rest : List Value) :=
    match x with
    | some x => next f (call x) rest
    | none => (.fail :: ·) <$> script D G rest
  let first {α : Type} (call : Call (RBG2 M k Queue) α) := atSource (RS.atDRBG (M := M.limited) call)
  let handle {n : Nat} (i : Fin n) : Value := .int i.val
  let done (_ : Unit) : Value := .int 0
  -- Where the second DRBG obtains its seed material.
  let above (way : Int) (i : Nat) (a : Value) : Option (Request (RS M.limited k Queue)) := do
    let a ← input M a
    let lift (r : Request _) : Option (Request (RS M.limited k Queue)) := some fun n s => RS.atDRBG (r n s)
    match way with
    | 0 | 1 => lift (fromDRBG (M.limited.reseeding (S.request M m)) (way = 1) i a a.2)
    | 2 => lift (fromRBG3 (XOR.RBG3_Generate_request S M i · a a.2))
    | 3 => some (fromRBG3 (RS.RBG3_Generate_request (← how) i · a a.2))
    | 4 => lift (S.request M' m).beyond
    | _ => lift ((S.asFullEntropy m).request M' m).beyond
  let alone {α : Type} (f : α → Value) (call : Call (RBG1 M' k') α) (rest : List Value) := do
    let (r, G) := call (← G)
    some (status f r :: (← script D G rest))
  match commands with
  | [] => some []
  | .int 1 :: .int (.ofNat s) :: x :: rest => do
    let x ← input M x
    next handle (first (RBG2.Instantiate_request S M m s x x.2)) rest
  | .int 2 :: .int (.ofNat i) :: x :: rest => do
    let x ← input M x
    next done (first (RBG2.Reseed_request S M m i x x.2)) rest
  | .int 3 :: .int (.ofNat i) :: .int (.ofNat n) :: .int (.ofNat s) :: x :: rest => do
    let x ← input M x
    next (if n < 9999 then string · else .int n) (first (RBG2.Generate_request S M m i n s x x.2)) rest
  | .int 4 :: .int s :: x :: rest => do
    let x ← input M x
    given top handle (fun top => first (XOR.Instantiate_request S M (optional s) x x.2 top.down)) rest
  | .int 5 :: .int (.ofNat i) :: .int (.ofNat n) :: x :: rest => do
    let x ← input M x
    next (string ·) (first (XOR.RBG3_Generate_request S M i n x x.2)) rest
  | .int 6 :: .int s :: x :: rest => do
    let x ← input M x
    given top handle (fun top => atSource (RS.Instantiate_request S M (optional s) x x.2 top.down)) rest
  | .int 7 :: .int (.ofNat i) :: .int (.ofNat n) :: x :: rest => do
    let x ← input M x
    given how (string <| Vector.toList ·) (fun how => atSource (RS.RBG3_Generate_request (M := M.limited) how i n x x.2)) rest
  | .int 8 :: .int (.ofNat i) :: .int (.ofNat n) :: .int (.ofNat s) :: x :: rest => do
    let x ← input M x
    given how (string <| Vector.toList ·) (fun how => atSource (RS.DRBG_Generate_request (M := M.limited) how i n s x x.2)) rest
  | .int 9 :: .int way :: .int (.ofNat i) :: a :: .int (.ofNat s) :: x :: rest => do
    let x ← input M' x
    next handle (DRBG_Instantiate (M'.seeding (← above way i a)) s x x.2) rest
  | .int 10 :: .int way :: .int (.ofNat i) :: a :: .int (.ofNat j) :: x :: rest => do
    let x ← input M' x
    next done (DRBG_Reseed (M'.reseeding (← above way i a)) j x x.2) rest
  | .int 11 :: .int way :: .int (.ofNat i) :: a :: .int (.ofNat j) :: .int (.ofNat n) :: .int (.ofNat s) :: x :: rest => do
    let x ← input M' x
    next (string ·) (DRBG_Generate (M'.reseeding (← above way i a)) j n s x x.2) rest
  | .int 12 :: .int way :: .int (.ofNat i) :: a :: .int (.ofNat s) :: x :: rest => do
    let x ← input M' x
    let call := atSource (RBG1.Instantiate M' k' (← above way i a) s x x.2)
    next (handle ·.RBG1_DRBG1_state_handle) call rest ((call D).1.toOption <|> G)
  | .int 13 :: .int (.ofNat j) :: .int (.ofNat n) :: .int (.ofNat s) :: x :: rest => do
    let x ← input M' x
    alone (string ·) (RBG1.Generate j n s x x.2) rest
  | .int 14 :: .int (.ofNat s) :: x :: rest => do
    let x ← input M' x
    alone handle (Instantiate_sub_DRBG s x x.2) rest
  | .int 15 :: .int (.ofNat j) :: rest => alone done (RBG1.terminate j) rest
  | .int 16 :: .bits [c] :: .int way :: .int (.ofNat i) :: a :: .int (.ofNat j) :: x :: rest => do
    let x ← input M' x
    next done (RBGC.Reseed_request (M'.reseeding (← above way i a)) c j x x.2) rest
  | _ => none

end

def shown {α : Type} (f : α → Value) (r : Except Flag α × Queue) : List Value := r.2.2 ++ [status f r.1]

def outputs : List Value → List (Output Rat)
  | .int p :: .int a :: .int b :: .bits x :: rest => ⟨p = 1, a / b, x⟩ :: outputs rest
  | _ => []

def node : Value → Option Node
  | .bytes x => some (x.map (·.toNat))
  | _ => none

instance (m x) : Decidable (Method.PermittedSources m x) := by cases m <;> exact inferInstanceAs (Decidable (_ ∈ _))
instance (x) : Decidable (PermittedOutput x) := inferInstanceAs (Decidable (_ ≤ _))
instance (M) : Decidable (RecommendedInputs M) := inferInstanceAs (Decidable (_ ∧ _))
instance (p x) : Decidable (PermittedWithCBC_MAC p x) := by unfold PermittedWithCBC_MAC; infer_instance
instance (E s h) : Decidable (PermittedStrength E s h) := inferInstanceAs (Decidable (_ ≤ _))
instance (P) : Decidable (RecommendedStrength P) := inferInstanceAs (Decidable (_ = _))
instance (a r t) : Decidable (PermittedReseed a r t) := by unfold PermittedReseed; infer_instance
instance (i x) : Decidable (RecommendedSharing i x) := inferInstanceAs (Decidable (_ ≤ _))
instance (m id i v p h r) : Decidable (PermittedAccess m id i v p h r) := by unfold PermittedAccess; infer_instance
instance (m x) : Decidable (PermittedResumption m x) := by unfold PermittedResumption; split <;> infer_instance
instance (x i) : Decidable (RBG3.PermittedResumption x i) := by unfold RBG3.PermittedResumption; infer_instance
instance (r s t x) : Decidable (PermittedFromRBG r s t x) := by unfold PermittedFromRBG; infer_instance
instance (r s) (h : Rat) : Decidable (PermittedFromEntropySource r s h) := inferInstanceAs (Decidable (_ ≤ _))
instance (s x) (h : Rat) : Decidable (PredictionResistant s x h) := by unfold PredictionResistant; infer_instance
instance (n) (h : Rat) : Decidable (Extractable n h) := inferInstanceAs (Decidable (_ ≤ _))
instance (u v) : Decidable (Use.Permitted u v) := by unfold Use.Permitted; infer_instance
instance (c P) : Decidable (RecommendedCapability c P) := by unfold RecommendedCapability; infer_instance
instance (x y) : Decidable (PermittedPlaces x y) := by unfold PermittedPlaces; infer_instance
instance (x y z) : Decidable (PermittedReseedSources x y z) := by unfold PermittedReseedSources; infer_instance
instance (x y) : Decidable (PermittedAdditionalInput x y) := by unfold PermittedAdditionalInput; infer_instance
instance (x i s) : Decidable (Initial.PermittedStrength x i s) := by unfold Initial.PermittedStrength; infer_instance
instance (r a x y) : Decidable (PermittedRequest r a x y) := by unfold PermittedRequest; infer_instance
instance (x t) : Decidable (PermittedInitial x t) := by unfold PermittedInitial; infer_instance
instance (x y) : Decidable (PermittedTesting x y) := by unfold PermittedTesting; infer_instance
instance (t x) : Decidable (Node.Compliant t x) := by unfold Node.Compliant; infer_instance
instance (x) : Decidable (PermittedFork x) := inferInstanceAs (Decidable (_ ≤ _))
instance (i j m) : Decidable (PermittedMethod i j m) := by unfold PermittedMethod; infer_instance

/-- The rows of Table 1, and then the entropy sources: physical or not, and with full entropy or not. -/
def kinds : List Construction := [.RBG1, .RBG2_P, .RBG2_NP, .RBG3, .root, .nonRoot]

def origins : List Sp80090c.RandomnessSource :=
  kinds.map .construction ++ [(true, true), (true, false), (false, true), (false, false)].map fun (p, f) => .entropySource p f

def numbers (x : Bytes) : List Nat := x.map (·.toNat)

/-- RBG2(P), RBG2(NP), RBG3, and a full-entropy source that is physical or not. -/
def initial : Int → Initial
  | 1 => .RBG2 .Method_1 | 2 => .RBG2 .Method_2 | 3 => .RBG3 | i => .fullEntropy (i = 4)

def ops : List Op := [
  ("sources", fun | [.int m, .bits physical] => some [.bits [(method m).PermittedSources physical]] | _ => none),
  ("output", fun x => do some [.bits [PermittedOutput (← x.mapM fun | .int (.ofNat n) => some n | _ => none)]]),
  ("inputs", design fun M _ _ _ => some [.bits [RecommendedInputs M.toMechanism]]),
  ("with-CBC-MAC", fun | p :: x => do some [.bits [PermittedWithCBC_MAC (← bits p) (← x.mapM bits)]] | _ => none),
  -- The verdicts on all providers, without and with a reseed.
  ("RBG1-source", fun
    | [.bits [r]] => some [.bits (([Provider.RBG1, .RBG2 .Method_1 r, .RBG2 .Method_2 r, .RBG3, .nonRoot] ++
      [1, 2, 3, 4, 5].map fun i => Provider.root (initial i) r).map RBG1.PermittedSource)]
    | _ => none),
  numeric "full-entropy" 1 fun
    | [n], [h] => some (.bits [@decide (FullEntropy n h) (by unfold FullEntropy; infer_instance)])
    | _, _ => none,
  ("provided", fun
    | .int (.ofNat n) :: .int m :: rest =>
      some [real (entropy (method m) (outputs rest)), (provided n (method m) (outputs rest)).elim .fail .bits]
    | _ => none),
  ("continue", fun
    | [.int m, .bits physical, .bits healthy] => some [.bits [mayContinue (method m) (physical.zip healthy)]]
    | _ => none),
  ("accept", fun
    | [.int (.ofNat u), .int (.ofNat lo), .int (.ofNat hi), .bits x] => some [status (.bits ·) (accept u lo hi x ()).1]
    | _ => none),
  ("bits", design fun M top s _ =>
    let how (B) : Reseeding Queue := ⟨fun _ _ => pure [], B⟩
    some (.bits [top.isSome] :: [M.seed_bits s, M.reseed_bits s, (how none).bits M s, (how (some (sources _))).bits M s].map
      fun n : Nat => .int n)),
  ("HMAC", fun
    | [.int (.ofNat p), key, x] => do
      let H := (← hashes[p]?).2
      if h : _ then @condition (Sp80090c.HMAC H bitsMsb (← vec _ key) h) (fun _ => Nat.decLt ..) x else some [.fail]
    | _ => none),
  ("Block_cipher_df", fun
    | [E, x] => do
      let ⟨E, h⟩ ← aes E
      @condition (Block_cipher_df E h) (fun _ => instDecidableAnd) x
    | _ => none),
  ("conditioned", fun
    | c :: p :: key :: .int full :: .int (.ofNat n) :: .int m :: .int id :: queue => vetted (fun C _ =>
      if h : C.n_out ≠ 0 then
        have : NeZero C.n_out := ⟨h⟩
        if full = 1 then
          shown (string ·.toList) (Get_conditioned_full_entropy_input C (sources _) n (method m) (optional id) (queue, []))
        else if full = 2 then
          shown string (fromEntropySources C (sources _) (idle ⟨128, false, 0, 0, 0, 0, 0, 1, by decide, by decide⟩)
            false .conditioned_input (method m) n 0 (queue, []))
        else if h : _ then shown (string <| Vector.toList ·) (Get_conditioned_input C (sources _) n (method m) (optional id) h (queue, []))
        else some [.fail]
      else none) c p key
    | _ => none),
  ("Table3", fun
    | [.int (.ofNat p)] => do some [(Table3.hash (← hashes[p]?).2).elim .fail (.int ·)]
    | [.int _, E] => do let ⟨E, h⟩ ← aes E; some [.int (Table3.cipher E h)]
    | _ => none),
  ("strength", fun | [E, .int (.ofNat s)] => do let ⟨E, h⟩ ← aes E; some [.bits [PermittedStrength E s h]] | _ => none),
  ("recommended-strength", fun args => do some [.bits [RecommendedStrength (← limits args).1]]),
  ("RBG", design fun M top k => design fun M' _ k' rest => do
    let c :: p :: key :: .bits physical :: .bits full :: .int access :: .int m :: .int B :: .int (.ofNat n) :: rest := rest | none
    let access : Access := match access with
      | 0 => .conditioned_full_entropy_input | 1 => .entropy_bitstring | _ => .conditioned_input
    vetted (fun C _ =>
      if h : C.n_out ≠ 0 then
        have : NeZero C.n_out := ⟨h⟩
        script (M' := M') top {kinds := physical.zip full, C, Get_entropy_bitstring := sources _, access} (method m) (B = 1)
          ⟨.replicate k' none, ⟨⟨.replicate k none, rest.take n, []⟩, []⟩⟩ none (rest.drop n)
      else none) c p key),
  -- The initial randomness source is -1.
  ("tree", fun
    | [r, t] => do
      let t ← node t
      some [t.parent.elim (.int (-1)) (.bytes <| ·.map (.ofNat 8)), .bits [mayReseed (node r) t]]
    | _ => none),
  ("reseed", fun | [.bits [a], r, t] => do some [.bits [PermittedReseed a (node r) (← node t)]] | _ => none),
  -- The verdicts on all initial sources.
  ("initial", fun | [.bits [r]] => some [.bits ([1, 2, 3, 4, 5].map fun i => (initial i).RecommendedReseed r)] | _ => none),
  ("sharing", fun
    | .int (.ofNat i) :: x => do some [.bits [RecommendedSharing i (← x.mapM fun | .int (.ofNat n) => some n | _ => none)]]
    | _ => none),
  ("siblings", fun | [r, t] => do some [.bits [(← node r).siblings (← node t)]] | _ => none)] ++ [
  ("access", fun
    | [.int m, .int id, .int (.ofNat i), .bits [v, p, h, r]] =>
      some [.bits [PermittedAccess (method m) (optional id) i v p h r]]
    | _ => none),
  ("resume", fun
    | [.int m, .bits p, .bits c] => some [.bits [PermittedResumption (method m) (p.zip c)]]
    | [.bits p, .bits c, .bits [i]] => some [.bits [RBG3.PermittedResumption (p.zip c) i]]
    | _ => none),
  ("Table1", fun
    | [.int (.ofNat i)] => do
      let kind ← kinds[i]?
      let c := Table1 kind
      let entry := match c.prediction_resistance with | .No => 0 | .Optional => 1 | .Yes => 2
      some [.bits [c.internal_entropy_source, c.source_for_reseeding], .int entry, .bits [c.full_entropy],
        .bits (origins.map (Table1.PermittedSource kind))]
    | _ => none),
  ("output-strength", fun
    | [.int (.ofNat n), .int (.ofNat s)] => some (kinds.map fun kind => .int (kind.strength n s))
    | _ => none),
  ("from-RBG", fun
    | [.bits [r], .int (.ofNat s), .int (.ofNat t), x] => do some [.bits [PermittedFromRBG r s t (← bits x)]]
    | _ => none),
  numeric "from-entropy-source" 2 fun
    | [r, s], [h] => some (.bits [PermittedFromEntropySource (r = 1) s h])
    | _, _ => none,
  -- The verdicts on all sources.
  numeric "prediction-resistant" 1 fun
    | [s], [h] => some (.bits (origins.map (PredictionResistant s · h)))
    | _, _ => none,
  numeric "extractable" 1 fun
    | [n], [h] => some (.bits [Extractable n h])
    | _, _ => none,
  ("use", fun
    | [.bits [v]] => some [.bits ([Use.seed_material, .RBG3_entropy, .personalization_string, .additional_input].map
      (·.Permitted v))]
    | _ => none),
  ("capability", fun args => do let P := (← limits args).1; some [.bits (kinds.map (RecommendedCapability · P))]),
  ("places", fun | [.bytes x, .bytes y] => some [.bits [PermittedPlaces (numbers x) (numbers y)]] | _ => none),
  ("RBG1-strength", fun | [.int (.ofNat a), .int (.ofNat b)] => some [.int (RBG1.strength a b)] | _ => none),
  ("reseed-sources", fun
    | [.bytes x, .bytes y, .bytes z] => some [.bits [PermittedReseedSources (numbers x) (numbers y) (numbers z)]]
    | _ => none),
  ("additional-input", fun | [x, y] => do some [.bits [PermittedAdditionalInput (← bits x) (← bits y)]] | _ => none),
  ("root-strength", fun
    | [.int (.ofNat t), .int (.ofNat s)] => some [.bits ([1, 2, 3, 4, 5].map fun i => (initial i).PermittedStrength t s)]
    | _ => none),
  ("request", fun | [.bits [r, a], x, y] => do some [.bits [PermittedRequest r a (← node x) (← node y)]] | _ => none),
  ("initial-instead", fun | t :: x => do some [.bits [PermittedInitial (← x.mapM node) (← node t)]] | _ => none),
  ("testing", fun | [.bytes x, .bytes y] => some [.bits [PermittedTesting (numbers x) (numbers y)]] | _ => none),
  ("compliant", fun | t :: x => do some [.bits [(← node t).Compliant (← x.mapM node)]] | _ => none),
  ("fork", fun | [.bits x] => some [.bits [PermittedFork x]] | _ => none),
  ("direct", fun
    | [.int (.ofNat i), .int (.ofNat j), .int m] => some [.bits [PermittedMethod i j (method m)]]
    | _ => none)]

end Run.Sp80090c
