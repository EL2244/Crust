import Validator.OuterProofs
import Validator.InnerProofs
import Validator.LedgerState
import Validator.HeaderCalls
/-! The node: files are tested once; then header words, pool rules, coins and mint ids once, the counter, one seal a stamp. The clear part is not read. -/
namespace ReadStatement
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows CompiledCircuits CompiledCircuits.Cfg CompiledCircuits.DerivationTables
variable (pk : W) (c : Cfg) (κ : W) (F : Fl) (A : Adv)
def Adv.fs : Fs := ⟨F.k, F.b, A.d, A.e⟩
/-- the load test -/
def ldB : Bool := let d := dial c; (LedgerRules.BackendDecider.par (·.get) #[Thunk.mk fun _ => recWide (S := shpR) d (A.fs F) A.ct (toW κ), svOk (S := shpR) d (A.fs F) A.sv, okN F A, okI pk, okE c A,
  (d.Sb.id = toD (setId c) ∧ c.net = 1 ∧ c.lgE = 12 ∧ c.chid = pk ∧ d.chid = toW pk ∧ toD F.ka = FrameRows.kA ∧ F.ka = dk "pq shielded testagg" ∧ FrameRows.kT = toD (dk "pq shielded testtd") ∧ d.room ≤ wideQuad d.P false 13) && start d.P d.Hs]).all id
def root (q : Stamp) : Item := let o := opsR c; let a := anc o q.2.1; let w := opens o (dial c).P q.2.1
  Item.head 0 65 3 (ofD (digest o (gyR κ) true a w q.2.2.tail)) 2000 0 (ofW (o.H DomainTagNumber.it [tree1 o w, a]))
def rootH (q : Stamp) : List Call := let o := opsR c; hdC 175 (hdr o (gyR κ) true (anc o q.2.1) (opens o (dial c).P q.2.1) q.2.2.tail)
/-- a block: header, clear part, body, proofs; each slot holds the digest of its proof -/
def block (s : Led c) (b : List Str) : Option (Led c) := let d := dial c; let o := opsR c; let h := limbs (b.getD 0 []); let x := b.getD 2 []; let u := schC (fun _ => d) s.st.1.n
  (checkBlock (d.P.re u.1) o ((hsR c).re u.2) {} (lane0 d.P) (fun _ _ => true) s.st (toW (w4 h 0), toW (w4 h 4)) x).toOption.bind fun r => let e := b.drop 3
    if e.length = r.2.1.length ∧ e.length ≤ 32 ∧ e.map (fun y => (LedgerRules.BackendDecider.bytes (LedgerRules.BackendDecider.hsh ⟨y.toArray⟩)).toList) = evs d.P x ∧ (r.2.1.zip e).all fun y =>
      (y.1.map (·.1.As.length)).sum ≤ 1024 && y.2.head? = some 1 && nodeR o d.P (gyR κ) true y.2.tail (fun _ _ _ _ => true) y.1
    then some ⟨r.1, r.2 :: s.ch, s.Q ++ (r.2.1.zip e).map (s.ch.length, ·)⟩ else none
def Led.Ok (s : Led c) (bs : List (List Str)) (m : List (LedgerRules.Safe.Call W4)) : Prop := LedgerRules.Safe.Fresh s.ch ∧ parse bs = some (toChain s.ch) ∧ (∀ a ∈ m, (0 < a.2.length ∧ a.2.length ≤ 30) ∧ a.1 ≠ 1044) ∧
  ∀ b ∈ bodies (s.ch.map (·.1)), b.x.toNat ≤ (dial c).P.x s.ch.length + 1
instance (s : Led c) (bs m) : Decidable (s.Ok c bs m) := by unfold Led.Ok LedgerRules.Safe.Fresh OneUse; infer_instance
def chain (bs : List (List Str)) : Option (List (List U) × Used) := (bs.foldlM (block c κ) ⟨(genesis (opsR c) (dial c).P (hsR c), (lane0 (dial c).P).init), [], []⟩).bind fun s =>
  let y := s.Q.map fun q => root c κ q ++ limbs q.2.2.tail; let m := msgs c s; let u := spell c m; let C := y.flatMap (callsN F κ) ++ (s.Q.flatMap (rootH c κ) ++ u.1); let l := lanes0 pk ++ u.2
  if s.Ok c bs m ∧ (LedgerRules.BackendDecider.par (rootOk F κ) y.toArray).all id ∧ C.length + l.length ≤ 2 ^ 8 * (bs.flatten.flatten.length + 16)
  then some (s.Q.map (root c κ), C, l) else none
def cutB (fl : List ByteArray) : Bool := fl.map (min ·.size 65) = 40 :: .replicate 200 65 ++ 64 :: (List.replicate 16 [40, 65]).flatten
def runR (fl : List ByteArray) (ad : ByteArray) (bs : List (List Str)) : Option (List (List U) × Used) := let F := dec fl; let κ := keyOf fl
  if cutB fl && (adv F ad).any (ldB pk c κ F) then chain pk c κ F bs else none
end ReadStatement
