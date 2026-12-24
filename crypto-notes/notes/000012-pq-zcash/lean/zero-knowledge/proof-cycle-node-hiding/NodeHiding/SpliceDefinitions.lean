import NodeHiding.ByteGameTerms
import Ledger.FixedHashStatements
/-! Splices on 𝒢₂. -/
open Classical
noncomputable section
namespace NodeHiding
open PrunedLedger
variable {U : ℕ} (P : Params)

/-- Side s of A as in side2, with output o b at ends and stops.  If hl holds, it also halts
with output z at the first pair that agrees and names a chain with a splice. -/
def sideHalting (hl : Prop) (o : Bool → Bool) (z s : Bool) : Adv2 U → Rec U → PrunedLedger.Adv U
  | .out b, _ => .out (o b)
  | .ask c k, R => .ask c fun v => sideHalting hl o z s (k v) R
  | .boxV x w D k, R => .boxV x w D (sideHalting hl o z s k R)
  | .boxS x w D k, R => .boxS x w D (sideHalting hl o z s k R)
  | .look k, R => .look fun B => sideHalting hl o z s (k B) R
  | .move m k, R => .look fun B =>
      askCm ([false, true].flatMap fun t => (R.names t m).filterMap (R.plain t)) fun cm =>
      if hl ∧ Agree P R cm m ∧ ∃ ch ∈ chains m, ∃ x ∈ forms ch, R.Splice cm x.2 then .out z
      else if (∀ t, ∀ N ∈ R.names t m, (R.note t N).isSome) ∧
          R.verdict P false cm m = R.verdict P true cm m ∧ R.Fair P B cm m
      then .move (m.move s) fun r => sideHalting hl o z s (k r) (R.after m r) else .out (o false)
/-- the event "output b or a splice" -/
def orSplice (A : Adv2 U) (s b : Bool) := sideHalting P True id b s A ⟨[], [], [], [], [], []⟩
/-- the chance of a splice in game 2 of the ledger model (values uniform; runs that meet a guess, a tie with a
seen word or a preimage do not count) -/
def idealSplice (S : Scheme ℕ) (N : ℕ) (H : Hash ℕ) (Z : ℕ) (A : Adv2 U) (s : Bool) : ℚ :=
  (gameG P S H Z (sideHalting P True (fun _ => false) true s A ⟨[], [], [], [], [], []⟩)).wt N (KeyedHops.good true)
open KeyedHops Hide in
/-- the counts, PRF and preimage bounds of fixed_hash_full, for one program and one bit -/
def One (S : Scheme ℕ) (N : ℕ) (H : Hash ℕ) (A : PrunedLedger.Adv U) (b : Bool) (Q Z : ℕ) (e e' : ℚ) : Prop :=
  ∃ used : Nm Z → Bool, (keyList Z).countP used ≤ Z ∧ (gameOne H (play' P S A) .init [] []).Cap Z [] ∧
  (∀ K, (gameG P S H Z A).Count K Q Z (2 * Q * Z)) ∧
  (∀ K T, K :: T <:+ keyList Z → if used K then redAdv N H keyPos T K (vacant K.1) ((gameG P S H Z A).pg b) ≤ e
    else (((gameG P S H Z A).pg b).q H keyPos T K).NoUse) ∧
  ∀ j < Z, avg N (fun y => (gameG P S H Z A).find H N y (some j)) ≤ e'
/-- as Ledger, for the programs that compute "output b or a splice" -/
def LedgerSplice (S : Scheme ℕ) (N : ℕ) (H : Hash ℕ) (A : Adv2 U) (Q Z : ℕ) (e e' : ℚ) : Prop :=
  0 ≤ e ∧ ∀ s, A.Keeps Past.Admitted s ⟨[], [], [], false⟩ ∧ ∀ b, One P S N H (orSplice P A s b) b Q Z e e'
/-- moves only, and no chain named holds a splice -/
def Clean : Adv2 U → Rec U → Prop
  | .out _, _ => True
  | .move m k, R => (∀ cm, ¬ ∃ ch ∈ chains m, ∃ x ∈ forms ch, R.Splice cm x.2) ∧ ∀ r, Clean (k r) (R.after m r)
  | _, _ => False
end NodeHiding
