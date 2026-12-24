import PrunedLedger.HidingMoves
/-! Paired moves. The rule that stops the game reads only moves, replies, H and the box,
so it is part of the adversary: side s A is that adversary when side s is run. -/
namespace PrunedLedger
variable (P : Params) {U : Nat}
deriving instance DecidableEq for ZName
inductive Pair (U : Nat)
  | address (x : Bool → Fin U × Nat)
  | opn (p : Nat) (i : Option (Bool → Nat)) (fee : Nat)   -- outputs i of paired plans p, or their changes
  | list (x : Bool → Fin U × Nat × NoteName) (f : Nat)
  | credit (x : Bool → Fin U × Nat × NoteName × Chain)
  | plan (x : Bool → Fin U × Ask U × ZName)
  | release (p : Nat) (ch : Chain) (ℓ fee : Nat)
def nameOf (p : Nat) (i : Option Nat) (fee : Nat) : NoteName :=
  match i with | some i => .out p i | none => .change p fee
def Pair.move (s : Bool) : Pair U → Move U
  | .address x => .address (x s).1 (x s).2
  | .opn p i fee => .opn (nameOf p (i.map (· s)) fee)
  | .list x f => .list (x s).1 (x s).2.1 (x s).2.2 f
  | .credit x => .credit (x s).1 (x s).2.1 (x s).2.2.1 (x s).2.2.2
  | .plan x => .plan (x s).1 (x s).2.1 (x s).2.2
  | .release p ch ℓ fee => .release p ch ℓ fee
inductive AdvBox (U : Nat) | out (b : Bool) | ask (c : Call) (k : Nat → AdvBox U)
  | boxV (x : Inst) (w : Wit) (D : List Call) (k : AdvBox U)
  | boxS (x : Nat × Nat × Nat) (s : SWit Nat) (D : List Call) (k : AdvBox U)
  | look (k : Box → AdvBox U) | move (m : Pair U) (k : Reply → AdvBox U)

/-- a word, or a pk, ψ or rcm that no Address or Open has shown -/
inductive Sy (U : Nat) | w (n : Nat) | pk (a : Fin U) (k : Nat) | ψ (p : Nat) (i : Option Nat)
  | rcm (p : Nat) (i : Option Nat) deriving DecidableEq
structure Opd where (p : Nat) (i : Option (Bool → Nat)) (ψ rcm : Nat)
/-- the record of moves that were answered -/
structure Rec (U : Nat) where
  (plans : List (Bool → Fin U × Ask U × ZName)) (pks : List ((Bool → Sy U) × Nat)) (opened : List Opd)
  (rels : List (Nat × Form)) (lists : List ((Bool → Fin U × Nat × NoteName) × Nat))
  (nfs : List Nat)   -- the nullifiers that List has shown
  (tx : Eff Nat → Nat)   -- the signed digest; never changed
namespace Rec
variable (R : Rec U) (s : Bool)
def pk : Payee U → Sy U
  | .word x => .w x
  | .addr a k => match R.pks.find? (·.1 s = .pk a k) with | some x => .w x.2 | none => .pk a k
def made (p : Nat) (i : Option Nat) (pk : Payee U) (v : Nat) : Note (Sy U) :=
  match R.opened.find? fun o => o.p = p ∧ o.i.map (· s) = i with
  | some o => ⟨R.pk s pk, v, .w o.ψ, .w o.rcm⟩ | none => ⟨R.pk s pk, v, .ψ p i, .rcm p i⟩
/-- the note of a name on side s; none if there is no such plan or output -/
def note : NoteName → Option (Note (Sy U))
  | .out p i => R.plans[p]?.bind fun x => (x s).2.1.outs[i]?.map fun y => R.made s p (some i) y.1 y.2
  | .change p fee => R.plans[p]?.map fun x => R.made s p none (x s).2.1.pks ((x s).2.1.w - fee)
  | .plain N => some ⟨.w N.pk, N.v, .w N.ψ, .w N.rcm⟩
/-- the plaintext, if cm is open -/
def plain (N : NoteName) : Option (Note Nat) :=
  match R.note s N with | some ⟨.w a, v, .w b, .w c⟩ => some ⟨a, v, b, c⟩ | _ => none
/-- what fixes the nullifiers of a note -/
def key (a : Fin U) (k : Nat) (N : NoteName) := (a, k, (R.note s N).map fun n => (n.rcm, n.ψ))
def ins (p : Nat) : List (Fin U × Nat × NoteName) :=
  (R.plans[p]?.map fun x => (x s).2.1.ins.map fun y => ((x s).1, y)).getD []
/-- a request, by term -/
def req (q : Ask U) := (q.ins.map fun y => (y.1, R.note s y.2), q.outs.map fun y => (R.pk s y.1, y.2), R.pk s q.pks,
  [q.w, q.cap, q.id, q.eb], q.vb, q.ext, q.text)
def makes (p fee : Nat) : List NoteName := .change p fee ::
  (List.range ((R.plans[p]?.map fun x => (x s).2.1.outs.length).getD 0)).map (.out p)
/-- the forms (not mints) of a block, each with every released plan that has its tx -/
def visits (b : List Form) : List (Nat × Form) := (b.filter (·.pairs ≠ [])).flatMap fun Y =>
  (R.rels.filter fun r => R.tx r.2.eff = R.tx Y.eff).map fun r => (r.1, Y)
/-- verdicts by plans: a form counts as the plan first shown with its tx (rels lists the newest first) -/
def held (b : List Form) : List (Nat × Form) := (b.filter (·.pairs ≠ [])).flatMap fun Y =>
  (R.rels.filter fun r => R.tx r.2.eff = R.tx Y.eff).getLast?.toList.map fun r => (r.1, Y)
/-- the notes among the terms: no change if the fee exceeds w -/
def terms (p fee : Nat) : List NoteName :=
  if ∀ x ∈ R.plans[p]?, fee ≤ (x s).2.1.w then R.makes s p fee else (R.makes s p fee).tail
variable (cm : Note Nat → Nat)
def leaf (N : NoteName) (b : List Form) : Bool := match R.plain s N with
  | some x => cm x ∈ leaves b
  | none => ∃ r ∈ R.held b, R.note s N ∈ (R.terms s r.1 r.2.fee).map (R.note s)
def accept (ch : Chain) (x : Fin U × Nat × NoteName) : Bool :=
  (R.note s x.2.2).map (·.pk) = some (R.pk s (.addr x.1 x.2.1)) ∧ ch.any (R.leaf s cm x.2.2) ∧
  ∀ b ∈ ch, ∀ r ∈ R.held b, ∀ y ∈ R.ins s r.1, R.key s y.1 y.2.1 y.2.2 ≠ R.key s x.1 x.2.1 x.2.2
def cmOf (N : NoteName) : Nat ⊕ Option (Note (Sy U)) :=
  match R.plain s N with | some x => .inl (cm x) | none => .inr (R.note s N)
def value (N : NoteName) : Nat := ((R.note s N).map (·.v)).getD 0
def verdict : Pair U → Bool
  | .credit x => R.accept s cm (x s).2.2.2 ((x s).1, (x s).2.1, (x s).2.2.1)
  | .plan x => let q := (x s).2.1; let n := q.ins.length + q.outs.length
    1 ≤ n ∧ n ≤ P.nmax ∧ q.vb.natAbs ≤ P.M ∧ (∀ y ∈ q.ins, R.value s y.2 ≤ P.M) ∧
    (∀ y ∈ q.outs, y.2 ≤ P.M) ∧ q.cap ≤ q.w ∧ q.w ≤ P.M ∧ (q.ins.map (R.cmOf s cm ·.2)).Nodup ∧
    (∀ y ∈ q.ins, (R.note s y.2).map (·.pk) = some (R.pk s (.addr (x s).1 y.1))) ∧
    ((q.ins.map (R.value s ·.2)).sum : Int) - (q.outs.map (·.2)).sum - q.w = q.vb ∧ (q.ins.length ≠ 0 ∨ q.id ≠ 0)
  | .release p ch ℓ fee => ℓ ≤ ch.length ∧ (∃ x ∈ R.plans[p]?, ep P ℓ ≤ (x s).2.1.eb ∧ fee ≤ (x s).2.1.cap) ∧
    ∀ y ∈ R.ins s p, R.accept s cm ch y ∧ (ch.take ℓ).any (R.leaf s cm y.2.2)
  | _ => true
/-- the nullifier of x at f was shown by no List and by no plan other than p -/
abbrev Unshown (p : Option Nat) (x : Fin U × Nat × NoteName) (f : Nat) : Prop :=
  (∀ l ∈ R.lists, l.2 = f → R.key s (l.1 s).1 (l.1 s).2.1 (l.1 s).2.2 ≠ R.key s x.1 x.2.1 x.2.2) ∧
  ∀ r ∈ R.rels, some r.1 ≠ p → (f = r.2.e ∨ f = r.2.e + 1) →
    ∀ y ∈ R.ins s r.1, R.key s y.1 y.2.1 y.2.2 ≠ R.key s x.1 x.2.1 x.2.2
end Rec
/-- new on both sides, or one word -/
def Sy.Fit : Sy U → Sy U → Bool | .w x, .w y => x = y | .pk .., .pk .. => true | _, _ => false
/-- the notes that releases make -/
def Rec.outs (R : Rec U) (s : Bool) : List NoteName := R.rels.flatMap fun r => R.makes s r.1 r.2.fee
/-- shown by List, or by a release as action word or change commitment -/
abbrev Rec.Shown (R : Rec U) (v : Nat) : Prop := v ∈ R.nfs ∨ ∃ r ∈ R.rels, v ∈ r.2.shows ++ [r.2.cms]
/-- shown, and not the commitment of an opened note -/
abbrev Rec.Handle (R : Rec U) (cm : Note Nat → Nat) (v : Nat) : Prop :=
  R.Shown v ∧ ∀ t, ∀ x ∈ (R.outs t).filterMap (R.plain t), cm x ≠ v
abbrev Rec.Released (R : Rec U) (Y : Form) : Prop := ∃ r ∈ R.rels, R.tx r.2.eff = R.tx Y.eff
/-- a form with no released tx that holds a handle as action word or change -/
abbrev Rec.Foreign (R : Rec U) (cm : Note Nat → Nat) (Y : Form) : Prop :=
  Y.pairs ≠ [] ∧ ¬ R.Released Y ∧ ∃ v ∈ Y.shows ++ [Y.cms], R.Handle cm v
/-- the leaf of a mint was handed to the box with arguments that hash to it; the condition on transparent inputs -/
abbrev Rec.Admits (R : Rec U) (B : Box) (Y : Form) : Prop := (Y.pairs = [] → ∃ i ∈ B.v, i.prev = Y.cms) ∧
  ∀ x ∈ R.plans, ∀ t, (x t).2.1.id ≠ 0 → Y.eff.id = (x t).2.1.id → R.Released Y
/-- what the validator asks, proofs apart -/
abbrev Passing (R : Rec U) (B : Box) (ch : Chain) : Prop := RulesM P ch ∧ ∀ x ∈ forms ch, R.Admits B x.2
abbrev Mined (R : Rec U) (cm : Note Nat → Nat) (B : Box) (ch : Chain) : Prop :=
  RulesM P ch ∧ ∀ x ∈ forms ch, R.Admits B x.2 ∧ ¬ R.Foreign cm x.2
/-- the chains that a pair of moves names -/
def Pair.chains : Pair U → List Chain
  | .credit x => [(x false).2.2.2, (x true).2.2.2] | .release _ ch _ _ => [ch] | _ => []
/-- what the walk visits -/
def Rec.pending_form (R : Rec U) (m : Pair U) : List (Nat × Form) := m.chains.flatMap (·.flatMap R.visits)
/-- the notes whose commitments the rule and the walk may read -/
def Rec.more (R : Rec U) (s : Bool) (m : Pair U) : List NoteName :=
  R.outs s ++ (R.pending_form m).flatMap fun r => R.makes s r.1 r.2.fee
def Rec.names (R : Rec U) (s : Bool) : Pair U → List NoteName
  | .opn p i fee => [nameOf p (i.map (· s)) fee] | .list x _ => [(x s).2.2]
  | .credit x => (x s).2.2.1 :: R.more s (.credit x) | .plan x => (x s).2.1.ins.map (·.2)
  | .release p ch ℓ fee => (R.ins s p).map (·.2.2) ++ (R.makes s p fee ++ R.more s (.release p ch ℓ fee))
  | _ => []
/-- the conditions of the paired game, with ok asked of chains -/
def Rec.FairOn (R : Rec U) (ok : Chain → Prop) (cm : Note Nat → Nat) : Pair U → Prop
  | .address x => (R.pk false (.addr (x false).1 (x false).2)).Fit (R.pk true (.addr (x true).1 (x true).2))
  | .opn p i fee => (∃ a ∈ R.note false (nameOf p (i.map (· false)) fee),
      ∃ b ∈ R.note true (nameOf p (i.map (· true)) fee), a.v = b.v ∧ a.pk.Fit b.pk) ∧
      (∀ o ∈ R.opened, o.p = p → (o.i.map (· false) = i.map (· false) ↔ o.i.map (· true) = i.map (· true))) ∧
      (i.isNone → ∀ x ∈ R.plans[p]?, ∀ s, fee ≤ (x s).2.1.w)
  | .list x f => ∀ s, R.Unshown s none (x s) f
  | .credit x => ∀ s, ok (x s).2.2.2
  | .plan x => let q := (x false).2.1; let q' := (x true).2.1
      (q.ins.length + q.outs.length = q'.ins.length + q'.outs.length ∧ q.vb = q'.vb ∧ q.id = q'.id ∧
        q.ext = q'.ext ∧ q.text = q'.text) ∧
      ∀ y ∈ R.plans, ∀ s, ((y s).1, (y s).2.2, R.req s (y s).2.1) ≠ ((x s).1, (x s).2.2, R.req s (x s).2.1)
  | .release p ch ℓ fee => ok ch ∧
      (∀ s, ∀ y ∈ R.ins s p, (ch.take ℓ).any (R.leaf s cm y.2.2) →
        P.C * (ep P ℓ - (ch.take ℓ).findIdx (R.leaf s cm y.2.2) / P.E) ≤ P.K) ∧
      (R.verdict P false cm (.release p ch ℓ fee) →
        ((∃ r ∈ R.rels, r.1 = p ∧ r.2.e ≠ ep P ℓ) → (R.ins false p).length = (R.ins true p).length) ∧
        ∀ s, ((R.ins s p).map fun y => R.key s y.1 y.2.1 y.2.2).Nodup ∧
          ∀ y ∈ R.ins s p, R.Unshown s (some p) y (ep P ℓ) ∧ R.Unshown s (some p) y (ep P ℓ + 1))
set_option synthInstance.maxSize 4000 in
instance (R : Rec U) (ok) [DecidablePred ok] (cm m) : Decidable (R.FairOn P ok cm m) := by
  cases m <;> unfold Rec.FairOn <;> infer_instance
def Rec.Fair (R : Rec U) (B : Box) (cm : Note Nat → Nat) (m : Pair U) : Prop := R.FairOn P (Mined P R cm B) cm m
set_option synthInstance.maxSize 4000 in
instance (R : Rec U) (B cm m) : Decidable (R.Fair P B cm m) := by unfold Rec.Fair; infer_instance
def Rec.after (R : Rec U) : Pair U → Reply → Rec U
  | .address x, .words [v] => { R with pks := R.pks ++ [(fun s => .pk (x s).1 (x s).2, v)] }
  | .opn p i fee, .words [a, _, b, c] => { R with
      opened := R.opened ++ [⟨p, i, b, c⟩]
      pks := R.pks ++ [(fun s => ((R.note s (nameOf p (i.map (· s)) fee)).map (·.pk)).getD (.w a), a)] }
  | .list x f, .words l => { R with lists := (x, f) :: R.lists, nfs := l.tail ++ R.nfs }
  | .plan x, .words _ => { R with plans := R.plans ++ [x] }
  | .release p .., .form Y _ => { R with rels := (p, Y) :: R.rels }
  | _, _ => R
/-- ask H for the cm of written or opened notes -/
def askCm : List (Note Nat) → ((Note Nat → Nat) → Adv U) → Adv U
  | [], k => k fun _ => 0
  | N :: l, k => .ask (.own, [N.rcm, N.pk]) fun κ => .ask (.cm, [κ, N.ψ, N.v]) fun v =>
      askCm l fun cm => k fun x => if x = N then v else cm x
/-- the walk: z at the first form that lacks the values of its terms, else k -/
def walks (z k : Adv U) : List (Nat × Form) → Adv U
  | [] => k
  | r :: l => .move (.walk r.1 r.2) fun | .words [1] => walks z k l | _ => z
/-- Side s.  Outputs are flipped by o; a halt of the walk outputs s, which is never the bit counted (!s). -/
def side2 (o s : Bool) : AdvBox U → Rec U → Adv U
  | .out b, _ => .out (xor o b)
  | .ask c k, R => .ask c fun v => side2 o s (k v) R
  | .boxV x w D k, R => .boxV x w D (side2 o s k R)
  | .boxS x w D k, R => .boxS x w D (side2 o s k R)
  | .look k, R => .look fun B => side2 o s (k B) R
  | .move m k, R => .look fun B =>
      askCm ([false, true].flatMap fun t => (R.names t m).filterMap (R.plain t)) fun cm =>
      if (∀ t, ∀ N ∈ R.names t m, (R.note t N).isSome) ∧
          R.verdict P false cm m = R.verdict P true cm m ∧ R.Fair P B cm m
      then walks (.out s) (.move (m.move s) fun r => side2 o s (k r) (R.after m r)) (R.pending_form m) else .out o
def Rec.init (tx : Eff Nat → Nat) : Rec U := ⟨[], [], [], [], [], [], tx⟩
def AdvBox.side (A : AdvBox U) (tx : Eff Nat → Nat) (o s : Bool) : Adv U := side2 P o s A (.init tx)
end PrunedLedger
