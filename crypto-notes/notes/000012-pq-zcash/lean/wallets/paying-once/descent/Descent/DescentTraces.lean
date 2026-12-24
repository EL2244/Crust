import Descent.DescentExample
/-! kid_on applied to a version that is not mined. kid_on fails without its premises, and without the check that ties a nonce to an input. -/
namespace LedgerRules.NoteDescent.CollisionStory
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Demo List
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4000
/-- r is the story's version at another fee, witnessed and never mined (every mined body with its txid has another fee); z spends a note with the nonce of one that r makes, and r's txid is mined below z -/
theorem kid_ver : ∃ v ∈ (sty kitL).ver, let r := verZ kitL (sty kitL) v
    BOk box (NS kitL) (· ∈ (sty kitL).log) D r ∧ r.b.coin = 0 ∧ (∀ y ∈ Z, y.b.m o P = r.b.m o P → y.b.fee ≠ r.b.fee) ∧
      ∃ z ∈ Z, (∃ a ∈ z.sps o P, ∃ x ∈ r.mks o P, a.p.f = x.psi) ∧ ∃ y ∈ Z, y.t < z.t ∧ y.b.m o P = r.b.m o P := by
  obtain ⟨_, _, _, _, _, v, mv, _, _, hr, _⟩ := good_oneWord.pay
  have k : ∀ v ∈ (sty kitL).ver, let r := verZ kitL (sty kitL) v; (∀ y ∈ Z, y.b.m o P = r.b.m o P → y.b.fee ≠ r.b.fee) ∧ ∃ z ∈ Z, ∃ a ∈ z.sps o P, r.b.coin = 0 ∧ ∃ x ∈ r.mks o P, a.p.f = x.psi ∧
      (∀ b ∈ r.sps o P, ∃ j ∈ [0, 1], (∀ w ∈ keyC o (key kitL 1 j), w ∈ D) ∧ (key kitL 1 j).au = (kA kitL).au ∧ (b.note o P).pk = (key kitL 1 j).pk o P) ∧
      ∀ y ∈ Z, (∃ x' ∈ y.mks o P, x'.psi = x.psi) → y.b.m o P = r.b.m o P := by decide +kernel
  obtain ⟨ne, z, mz, a, ma, nl, x, mx, e, ow, fr⟩ := k v mv
  have H := good_oneWord.chain.1
  exact ⟨v, mv, hr, nl, ne, z, mz, ⟨a, ma, x, mx, e⟩, kid_on (F := F) cx (H.fam cx) (H.body z mz).1 (H.body z mz).2 ma hr mx e nl (fun b m => let ⟨_, _, u⟩ := ow b m; ⟨_, u⟩) fun y m _ => fr y m⟩
def pk (sd j : Nat) := (key kitL sd j).pk o P
/-- prove at the tip and mine, under the checks of Q -/
def put (Q : Par) (ch : List (Blk Nat)) (sd : Nat) (p : Plan Nat) : Option (List (Blk Nat)) := do
  let Hs := hGap Q false 4; let a := arch o Q Hs ch; let an ← a.ancs[ch.length]?
  let r ← proveWith o Q Hs an (a.find o Q an.n) (Hs.build o a.views) (a.live o Q Hs) (nks kitL sd) p [] 0
  let _ ← (apply o Q Hs a.st [r.1]).toOption
  pure ([r.1] :: ch)
/-- The rival r can be proved on the chain of the deposits, and is never mined. twin r is mined, then a spend of r's first output. Result: the txids differ. -/
def orphan (Q : Par) (coin : Nat) (twin : Plan Nat → Scn Nat → Note Nat → Option (Nat × Plan Nat)) : Bool := Option.isSome do
  let (p, s) ← Scn.plan kitL {} 1 (pay kitL [] [(pk 1 1, 60), (pk 2 1, 60)] (-120) 0 (pk 1 0) 2)
  let ch ← put Q [] 1 p
  let n ← p.dr.outs[0]?
  let (r, s) ← s.plan kitL 1 (pay kitL (if coin = 0 then [(1, n)] else []) [(pk 1 2, 60)] (if coin = 0 then 0 else -60) 0 (pk 1 0) coin)
  let _ ← put Q ch 1 r
  let (sd, t) ← twin r s (← p.dr.outs[1]?)
  let (c, _) ← s.plan kitL 1 (pay kitL [(2, ← r.dr.outs[0]?)] [(pk 2 2, 60)] 0 0 (pk 1 0) 0)
  let ch ← put Q (← put Q ch sd t) 1 c
  guard ((bodies ch).all fun b => b.m o P != r.q.hd.m o P)
/-- a stranger, told the rival's randomness, makes the same note from an input of its own -/
def stranger (r : Plan Nat) (_ : Scn Nat) (n : Note Nat) : Option (Nat × Plan Nat) := do
  let d ← draft o P (fun _ => true) (fun a => key kitL 2 a.2) 0 (pay kitL [(1, n)] [(pk 1 2, 60)] 0 0 (pk 2 0) 0) 78
  let d := { d with tr := r.dr.tr, gr := r.dr.gr, rho := r.dr.rho, acts := d.acts.take 1 ++ r.dr.acts.drop 1 }
  pure (2, ← d.close o P box (fun x => .ofNat x) (range d.acts.length))
/-- Without fresh: the account signs the same groups under another memo. Without nl: the same from a transparent input, where no account key is needed. Control: the rival itself. The stranger wins only with check clr deleted. -/
theorem orphans : orphan P 0 (fun r _ _ => some (1, r.withMemo [7])) = true ∧ orphan P 3 (fun r _ _ => some (1, r.withMemo [7])) = true ∧ orphan P 0 (fun r _ _ => some (1, r)) = false ∧
    orphan P 0 stranger = false ∧ orphan { P with off := (· == .clr) } 0 stranger = true := by decide +kernel
end LedgerRules.NoteDescent.CollisionStory
#print axioms LedgerRules.NoteDescent.CollisionStory.kid_ver
#print axioms LedgerRules.NoteDescent.CollisionStory.orphans
