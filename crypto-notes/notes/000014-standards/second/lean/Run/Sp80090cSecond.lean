import Run.Value
import Standards.Sp80090cSecond

/-!
The operation `rbg` takes the answers of the entropy sources, then layers, each a construction over the devices
before it, and then calls `device code a b c x`. Device 0 is the entropy sources. It gives the output of each call
(-1 for ERROR_FLAG, -2 for CATASTROPHIC_ERROR_FLAG) and then the arguments of all requests for entropy.
-/
namespace Run.Sp80090cSecond
open Standards Standards.Sp80090cSecond
open Sp80090a (Flag DRBG BlockCipher)

abbrev Parser := StateT (List Value) Option

def value : Parser Value := fun | v :: rest => some (v, rest) | [] => none
def integer : Parser Int := do match ← value with | .int i => pure i | _ => failure
def nat : Parser Nat := do match ← integer with | .ofNat n => pure n | _ => failure
def optional : Parser (Option Nat) := do match ← integer with | .ofNat n => pure (some n) | _ => pure none
def bits? : Value → Option Bits
  | .bits x => some x
  | .bytes x => some (bitsOfBytesMsb x)
  | _ => none
def string : Parser Bits := do bits? (← value)
def many {α : Type} (p : Parser α) : Parser (List α) := do (List.range (← nat)).mapM fun _ => p
def method : Parser Method := do if (← nat) = 1 then pure .Method_1 else pure .Method_2

def out (x : Bits) : Value :=
  if h : x.length = 8 * (x.length / 8) then .bytes (bytesOfBitsMsb (first (8 * (x.length / 8)) x)) else .bits x

def status {α : Type} (ok : α → Value) : Except Flag α → Value
  | .ok a => ok a
  | .error .ERROR_FLAG => .int (-1)
  | .error .CATASTROPHIC_ERROR_FLAG => .int (-2)

def hashes : List HashName := [.SHA_256, .SHA_512_256, .SHA3_256, .SHA_384, .SHA3_384, .SHA_512, .SHA3_512]
def cipher : Nat → Option {E : BlockCipher // E.blocklen = 128}
  | 0 => some ⟨Sp80090a.AES_128, rfl⟩
  | 1 => some ⟨Sp80090a.AES_192, rfl⟩
  | 2 => some ⟨Sp80090a.AES_256, rfl⟩
  | _ => none

/-- Kind, primitive and key. Kind 0 is no function. BCC of SP 800-90A stands for CBC-MAC. -/
def conditioning : Parser (Option Conditioning) := do
  let (kind, i, key) := (← nat, ← nat, ← string)
  match kind with
  | 0 => pure none
  | 1 => pure (some (.Hash (← hashes[i]?).hash))
  | 2 => let H := (← hashes[i]?).hash; pure (some (.HMAC H (← vector? _ key)))
  | 3 => pure (some (.Hash_df (← hashes[i]?).hash))
  | 4 => let ⟨E, h⟩ ← cipher i; pure (some (.CMAC E (← vector? _ key) h))
  | 5 => let ⟨E, h⟩ ← cipher i; let key ← vector? _ key; pure (some (.CBC_MAC E (@Sp80090a.BCC E key) h))
  | _ => let ⟨E, h⟩ ← cipher i; pure (some (.Block_cipher_df E h))

/-- A source and the number of the device that it calls. -/
def source : Parser (RandomnessSource × Nat) := do
  let (kind, device) := (← nat, ← nat)
  let source ← match kind with
    | 0 => pure RandomnessSource.absent
    | 1 => .direct <$> method
    | 2 => do .conditioned (← (← conditioning)) <$> method
    | 3 => .fullEntropy <$> conditioning <*> method
    | 4 => .reseededDRBG <$> nat <*> string <*> string
    | 5 => .DRBG <$> nat <*> string
    | _ => .RBG3 <$> nat <*> string
  pure (source, device)

instance (P) : Decidable (Sp80090a.Table2 P) := by unfold Sp80090a.Table2; infer_instance
instance (E c b P) : Decidable (Sp80090a.Table3 E c b P) := by unfold Sp80090a.Table3; infer_instance

/-- Kind, primitive and limits. -/
def design : List Nat → Option Design
  | [kind, i, s, length, p, a, n, interval] =>
    if h : s ∈ Sp80090a.strengths ∧ 1 ≤ interval then
      let P : Sp80090a.Limits := ⟨s, false, length, 0, p, a, n, interval, h.1, h.2⟩
      match kind, hashes[i]?, cipher i with
      | 1, some H, _ => if h : _ then some (.other (Sp80090a.Hash_DRBG H.hash P h)) else none
      | 2, some H, _ => if h : _ then some (.other (Sp80090a.HMAC_DRBG H.hash P h)) else none
      | 3, _, some ⟨E, e⟩ => let c := ⟨128, by omega⟩; if h : _ then some (.CTR_DRBG E c P h) else none
      | 4, _, some ⟨E, e⟩ => let c := ⟨128, by omega⟩; if h : _ then some (.other (Sp80090a.CTR_DRBG_df E c P h)) else none
      | _, _, _ => none
    else none
  | _ => none

structure Node where
  design : List Nat
  parent : Nat
  reseeder : Int
  input : Bits

structure Layer where
  kind : Nat
  design : List Nat := []
  k : Nat := 0
  seed : RandomnessSource × Nat := (.absent, 0)
  reseed : RandomnessSource × Nat := (.absent, 0)
  C : Option Conditioning := none
  method : Method := .Method_1
  nodes : List Node := []

/-- 1 RBG1, 2 RBG2, 3 RBG3(XOR), 4 and 5 RBG3(RS) with Method A and B, 6 RBGC, 7 termination of a device, 8 the
conditions on CBC-MAC, 9 a tree. -/
def layer : Parser Layer := do
  let kind ← nat
  if kind = 7 ∨ kind = 8 then return {kind, k := ← nat}
  if kind = 9 then return {kind, seed := ← source, nodes := ← many do pure ⟨← many nat, ← nat, ← integer, ← string⟩}
  return {kind, design := ← many nat, k := ← nat, seed := ← source, reseed := ← source, C := ← conditioning, method := ← method}

structure Queue where
  answers : List Value
  log : List Value := []

def sources : Device Queue
  | .Get_entropy_bitstring n m id, q =>
    (match q.answers.head? with
      | some (.int 2) => .error .CATASTROPHIC_ERROR_FLAG
      | some v => (bits? v).elim (.error .ERROR_FLAG) .ok
      | none => .error .ERROR_FLAG,
     ⟨q.answers.tail, q.log ++ [.int n, .int (if m = .Method_1 then 1 else 2), .int (id.elim (-1) (·))]⟩)
  | _, q => (.error .ERROR_FLAG, q)

/-- `admin 0` reports a failure, `admin 1` resumes and `admin 2` empties the internal states of the last DRBG. -/
structure System (σ : Type) where
  devices : List (Device σ)
  state : σ
  queue : σ → Queue
  admin : Nat → σ → σ := fun _ => id

def System.add {σ τ : Type} (S : System σ) (new : List (Device τ)) (state : τ) (get : τ → σ) (set : τ → σ → τ)
    (admin : Nat → τ → τ) : System τ :=
  ⟨S.devices.map (·.inside get set) ++ new, state, S.queue ∘ get, admin⟩

def System.drbg {σ : Type} {M k} (S : System σ) (new : Device (DRBG M k σ)) : System (DRBG M k σ) :=
  S.add [new] ⟨.replicate k none, S.state⟩ (·.source) (fun D source => {D with source}) fun _ => uninstantiated

def System.drbg' {σ τ : Type} {M k} (S : System σ) (new : Device (DRBG M k σ × τ)) (y : τ) : System (DRBG M k σ × τ) :=
  S.add [new] (⟨.replicate k none, S.state⟩, y) (·.1.source) (fun (D, y) source => ({D with source}, y))
    fun _ (D, y) => (uninstantiated D, y)

def base {σ : Type} : {n : Nat} → (t : Tree n) → t.State σ → σ
  | _, .root _, D => D.source
  | _, .child t .., D => base t D.source

def empty {σ : Type} (x : σ) : {n : Nat} → (t : Tree n) → t.State σ
  | _, .root _ => ⟨.replicate 1 none, x⟩
  | _, .child t .. => ⟨.replicate 1 none, empty x t⟩

def grow {n : Nat} (t : Tree n) (nodes : List Node) (next : {n : Nat} → Tree n → Option (List Value)) :
    Option (List Value) :=
  match nodes with
  | [] => next t
  | node :: nodes =>
    match design node.design with
    | some d => if h : node.parent < n then grow (t.child d ⟨_, h⟩) nodes next else none
    | none => none

def tree (nodes : List Node) (next : {n : Nat} → Tree n → Option (List Value)) : Option (List Value) :=
  match nodes with
  | [] => none
  | node :: nodes => match design node.design with
    | some d => grow (.root d) nodes next
    | none => none

/-- A construction whose conditions on the sources do not hold is `fail`. -/
def build {σ : Type} (S : System σ) (layers : List Layer) (next : {σ : Type} → System σ → Option (List Value)) :
    Option (List Value) :=
  match layers with
  | [] => next S
  | L :: layers => do
    let (R, R') := (← S.devices[L.seed.2]?, ← S.devices[L.reseed.2]?)
    let (seed, reseed) := (L.seed.1, L.reseed.1)
    match L.kind, design L.design with
    | 1, some d => if h : _ then build (S.drbg' (RBG1 (k := L.k) d seed R h) none) layers next else some [.fail]
    | 2, some d =>
      if h : _ then build (S.drbg (RBG2 (k := L.k) d L.method seed reseed R .reseed h)) layers next else some [.fail]
    | 3, some d => if h : _ then build (S.drbg (RBG3_XOR (k := L.k) d L.C seed reseed R h)) layers next else some [.fail]
    | 4, some d => if h : _ then build (S.drbg' (RBG3_RS (k := L.k) d .A seed reseed R h) []) layers next else some [.fail]
    | 5, some d => if h : _ then build (S.drbg' (RBG3_RS (k := L.k) d .B seed reseed R h) []) layers next else some [.fail]
    | 6, some d => build (S.drbg (RBGC (k := L.k) d seed R reseed R')) layers next
    | 7, _ =>
      build (S.add [(← S.devices[L.k]?).terminating] (S.state, false) (·.1) (fun y x => (x, y.2))
        fun | 0 => failureDetected | 1 => resumed | i => Prod.map (S.admin i) id) layers next
    | 8, _ => build {S with devices := S.devices ++ [(← S.devices[L.k]?).only withCBC_MAC]} layers next
    | 9, _ =>
      let reseeder (i : Nat) : Reseeder := match L.nodes[i]?.map Node.reseeder with
        | some (.ofNat j) => .construction j
        | some (-1) => .initial
        | _ => .absent
      let input (i : Nat) := (L.nodes[i]?.map Node.input).getD []
      if h : seed.Initial then
        tree L.nodes fun {n} t => build (System.mk (S.devices.map (t.behind ·) ++ (List.range n).map (t.construction seed R reseeder input h))
          (empty S.state t) (S.queue ∘ base t) fun _ => id) layers next
      else some [.fail]
    | _, _ => none

def perform {σ : Type} (S : System σ) (x : σ) : Nat × Nat × Int × Nat × Int × Bits → Option (Value × σ)
  | (device, code, a, b, c, X) => do
    let R ← S.devices[device]?
    let opt (i : Int) := if i < 0 then none else some i.toNat
    let shown {α : Type} (ok : α → Value) (r : Except Flag α × σ) := some (status ok r.1, r.2)
    match code with
    | 1 => shown (fun i : Nat => .int i) (R (.DRBG_Instantiate a.toNat X) x)
    | 2 => shown (out ·.toList) (R (.DRBG_Generate a.toNat b c.toNat X) x)
    | 3 => shown (fun _ => .int 0) (R (.DRBG_Reseed a.toNat X) x)
    | 4 => shown out (R (.Get_entropy_bitstring a.toNat (if b = 1 then .Method_1 else .Method_2) (opt c)) x)
    | 5 => shown (fun i : Nat => .int i) (R (.RBG3_Instantiate (opt a) X) x)
    | 6 => shown (out ·.toList) (R (.RBG3_Generate a.toNat b X) x)
    | 7 => shown (fun i : Nat => .int i) (R (.Instantiate_sub_DRBG a.toNat X) x)
    | 9 => shown (fun _ => .int 0) (R (.DRBG_Generate a.toNat b c.toNat X) x)
    | _ => some (.int 0, S.admin a.toNat x)

/-- An operation whose arguments are all read by `p`. -/
def op (name : String) (p : Parser (List Value)) : Op := (name, fun args => do
  let (result, []) ← p args | none
  some result)

def rational : Parser Rat := do pure ((← nat) / (← nat))

def event {m : Nat} (S : Fin m → EntropySource) : Parser (Event S) := do
  let i ← nat
  if h : i < m then
    match ← value with
    | .int 1 => pure ⟨⟨i, h⟩, .unavailable⟩
    | .int 2 => pure ⟨⟨i, h⟩, .failure⟩
    | v => pure ⟨⟨i, h⟩, .output (← vector? _ (← bits? v))⟩
  else failure

instance {m S method target failed T} : Decidable (@Permitted m S method target failed T) := by
  unfold Permitted; infer_instance

instance {n e} : Decidable (FullEntropy n e) := by unfold FullEntropy; infer_instance

def plan {n : Nat} (answers : List Value) (P : Plan (Vector Bool n)) : List Value :=
  let (r, q) := P.run sources ⟨answers, []⟩
  status (out ·.toList) r :: q.log

def ops : List Op := [
  op "rbg" do
    let (answers, layers) := (← many value, ← many layer)
    let calls ← many do pure (← nat, ← nat, ← integer, ← nat, ← integer, ← string)
    build ⟨[sources], ⟨answers, []⟩, id, fun _ => id⟩ layers fun S => do
      let (results, x) ← calls.foldlM (init := ([], S.state)) fun (results, x) c =>
        (perform S x c).map (Prod.map (results ++ [·]) id)
      some (results ++ (S.queue x).log),
  -- The sources, and then requests, each with the responses that it receives and a source repaired after it.
  op "entropySources" do
    let sources ← many do pure (EntropySource.mk ((← nat) = 1) (← nat) (← rational))
    let S (i : Fin sources.length) := sources[i]
    let requests ← many do pure (← nat, ← method, ← optional, ← many (event S), ← nat)
    let collect : Collector S (List (Event S) × Bool) := fun _ method target failed (T, _) =>
      if h : Permitted method target failed T then (⟨T, h⟩, [], true) else (⟨[], by simp [Permitted]⟩, [], false)
    let (results, _) := requests.foldl (init := ([], [])) fun (results, failed) (n, method, target, T, i) =>
      let (r, failed', _, permitted) := entropySources collect (.Get_entropy_bitstring n method target) (failed, T, true)
      if permitted then
        (results ++ [status out r, .bits ((List.finRange _).map (· ∈ failed'))],
          if h : i < _ then repaired ⟨i, h⟩ failed' else failed')
      else (results ++ [.fail], failed)
    pure results,
  op "condition" do
    let (some C, X) := (← conditioning, ← string) | failure
    pure [(C.apply X).elim .fail (out ·.toList)],
  op "Get_conditioned_input" do
    let (some C, n, m, id) := (← conditioning, ← nat, ← method, ← optional) | failure
    pure (plan (← many value) (Get_conditioned_input C n m id)),
  op "Get_conditioned_full_entropy_input" do
    let (some C, n, m, id) := (← conditioning, ← nat, ← method, ← optional) | failure
    pure (plan (← many value) (Get_conditioned_full_entropy_input C n m id)),
  op "FullEntropy" do
    let (n, e) := (← nat, ← rational)
    pure [.bits [FullEntropy n e]],
  op "strengths" do
    let (a, b) := (← nat, ← nat)
    pure [.int (ss_key a b), .int (RBG1.security_strength a b), .bits [a ∈ strengths]],
  op "tables" do
    pure ((hashes.map fun H => .int H.hash.outlen) ++
      ((List.finRange 3).map Primitive.AES ++ hashes.map Primitive.hash).map fun P : Primitive => .int P.highest),
  op "amount" do
    let (spec, s) := (← many nat, ← nat)
    match design spec with
    | some d => pure ([.instantiate, .reseed, .reseedForFullEntropy].map fun p => .int (d.amount p s))
    | none => failure,
  op "MayReseed" do
    let (spec, parents) := (← many nat, ← many nat)
    tree (parents.map (⟨spec, ·, 0, []⟩)) fun {n} t =>
      some ((List.range n).map fun i => .bits ((List.range n).map (t.MayReseed i ·))),
  -- An instantiation, and then direct requests with the value of last_call before each.
  op "B.6.3" do
    let (answers, spec, p) := (← many value, ← many nat, ← string)
    let calls ← many do pure (← nat, ← nat, ← nat)
    match design spec with
    | none => failure
    | some d =>
      let seeding := (RandomnessSource.direct .Method_1).seeding
      let reseed := d.source .reseedForFullEntropy seeding sources
      let (_, D) := d.drbg (k := 1) (d.source .instantiate seeding sources) reseed (.DRBG_Instantiate 256 p)
        ⟨#v[none], ⟨answers, []⟩⟩
      let (results, D) := calls.foldl (init := ([], D)) fun (results, D) (last, handle, n) =>
        let (r, D, last) := B6.DRBG_Generate reseed D (last = 1) handle n
        (results ++ [status (out ·.toList) r, .int last.toNat], D)
      pure (results ++ D.source.log)]

end Run.Sp80090cSecond
