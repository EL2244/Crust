import PrunedLedger.DerivedChainToy
import PrunedLedger.PairedMoves
import PrunedLedger.PlanOrderRing
/-! The box records outputs of steps; named chains must be derived from records. -/
namespace PrunedLedger.M
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 400000
variable {U : Nat} (P : Rows) (T : Table) (S' : Scheme Nat) (dc : Nat)
/-- H as far as it was asked -/
def on (H : Hash Nat) (L : List Call) : Hash Nat := fun t a => if (t, a) ∈ L then H t a else 0
/-- records by row, releases (plan, form, anchor), calls listed so far, tokens (ot, label), the ot shown -/
structure Bx where
  (outs : List (Row × Nat)) (rel : List (Nat × Form × Nat)) (L : List Call) (toks : List (Nat × Nat)) (ots : List Nat)
def Bx.init : Bx := ⟨[], [], [], [], []⟩
def Bx.G (b : Bx) : Tokens := ⟨fun _ _ _ => 0, fun ot lb _ => (ot, lb) ∈ b.toks⟩
def Bx.list (b : Bx) (D : List Call) : Bx := { b with L := D ++ b.L }
def Bx.of (b : Bx) (r : Row) : List Nat := (b.outs.filter (·.1 = r)).map (·.2)
def Bx.after (b : Bx) : Pair U → Reply → Bx
  | .release p .., .form Y an => { b with rel := (p, Y, an) :: b.rel }
  | .plan _, .words os => { b with ots := os.reverse ++ b.ots } | _, _ => b
/-- a hostile step, the root of a release (under Eo with its dr words and its ot), a hostile token, and the token that a
release gives under a shown ot for slot i of cell j -/
inductive Put | step (s : Step) | root (ρ : Nat × Form × Nat) (os : List Nat) | token (η ask lb : Nat)
  | given (ρ : Nat × Form × Nat) (j i rw ot : Nat)
variable (H : Hash Nat)
def rootCall (r : Row) (l : List Form) (an : Nat) : Call := (.it, [top H (words T H r l), an])
def rootCalls (r : Row) (l : List Form) (an : Nat) : List Call :=
  rootCall T H r l an :: chainCalls H 0 (words T H r l) ++ l.flatMap (wordCalls T H r)
/-- all calls that the box evaluates; the last call of pay is idle -/
def Put.calls (r : Row) : Put → List Call
  | .step s => s.calls T H dc r ++ match s with
    | .pay x w .. => [(.pub, [x.id]), (.an, [x.e, w.rt, w.hist])] | .cache c => c.swept | _ => []
  | .given ρ j i rw _ => let x := ρ.2.1.eff
    [(.lb, [x.s H j, x.cc j, rw, i]), (.is, [x.a j, x.tx H, j, x.prev j]), (.tx, x.args)]
  | .root ρ os => rootCalls T H r [ρ.2.1] ρ.2.2 ++ ccCalls os | .token η ask _ => [(.ot, [η, H .tk [ask]]), (.tk, [ask])]
def Put.out (r : Row) : Put → Nat
  | .step s => s.out H dc | .root ρ _ => (rootCall T H r [ρ.2.1] ρ.2.2).val H
  | .token η ask _ => H .ot [η, H .tk [ask]] | .given ρ j i rw _ => label H (ρ.2.1.eff.s H j) (ρ.2.1.eff.cc j) rw i
def Put.Ok (b : Bx) (r : Row) : Put → Prop
  | .step s => s.Ok T H S' b.G dc r (b.of r)
  | .root ρ os => ρ ∈ b.rel ∧ r.C = (P.of ρ.2.1.eff.ext).C ∧ os ⊆ b.ots ∧
      (r.file = .Eo → ∀ j < ρ.2.1.eff.c, ρ.2.1.eff.cc j ∈ (ccCalls os).map (·.val H))
  | .given ρ j _ _ ot => ρ ∈ b.rel ∧ j < ρ.2.1.eff.c ∧ ot ∈ b.ots | _ => True
instance (b r x) : Decidable (Put.Ok P T S' dc H b r x) := by cases x <;> unfold Put.Ok <;> infer_instance
def Bx.put (b : Bx) (r : Row) (x : Put) : Bx :=
  if x.calls T dc H r ⊆ b.L ∧ x.Ok P T S' dc H b r then match x with
    | .token _ _ lb => { b with toks := (x.out T dc H r, lb) :: b.toks }
    | .given _ _ _ _ ot => { b with toks := (ot, x.out T dc H r) :: b.toks }
    | _ => { b with outs := (r, x.out T dc H r) :: b.outs }
  else b
/-- stamps (ℓ, forms) and the κ of mints -/
structure Cert where (st : List (Nat × List Form)) (κs : List Nat)
abbrev Minted (b : Bx) (Y : Form) (κ : Nat) : Prop := IsMint H Y κ ∧
  [(.mint, [Y.eff.id]), (.cm, [κ, H .mint [Y.eff.id], (-Y.eff.vb).toNat])] ⊆ b.L
abbrev Stamped (b : Bx) (ch : Chain) (h : Nat) (s : Nat × List Form) : Prop := s.1 ≤ h ∧
  rootCalls T H (T.row h) s.2 (an T H ch s.1) ⊆ b.L ∧ (rootCall T H (T.row h) s.2 (an T H ch s.1)).val H ∈ b.of (T.row h)
/-- derived from the records (three of the chain checks are not asked) -/
abbrev Derived (b : Bx) (c : Cert) (ch : Chain) : Prop := Room P ch ∧ anCalls T H ch ⊆ b.L ∧ ∀ x ∈ forms ch,
  (∃ κ ∈ c.κs, Minted H b x.2 κ) ∨ Pub T x.1 x.2 ∧ ∃ s ∈ c.st, x.2 ∈ s.2 ∧ Stamped T H b ch x.1 s
def chains : Pair U → List Chain
  | .credit x => [(x false).2.2.2, (x true).2.2.2] | .release _ ch .. => [ch] | _ => []
def cellsOf (m : Pair U) : List Inst := (chains m).flatMap fun ch => (forms ch).flatMap fun x =>
  (List.range x.2.eff.c).map (x.2.inst (T.at x.1) 0)
/-- the rule of the Adv2 game with Derived for Mined (a box with all cells makes Mined idle) -/
abbrev Rule (R : Rec U) (b : Bx) (c : Cert) (m : Pair U) : Prop :=
  let cm := fun N : Note Nat => if N ∈ [false, true].flatMap fun t => (R.names t m).filterMap (R.plain t)
    then (N.tri H).cm H else 0
  (∀ ch ∈ chains m, Derived P T (on H b.L) b c ch) ∧ (∀ t, ∀ N ∈ R.names t m, (R.note t N).isSome) ∧
    R.verdict P false cm m = R.verdict P true cm m ∧ R.Fair P ⟨cellsOf T m, [], []⟩ cm m
/-- The adversary. Steps, roots and chains come with a list D; checks read H on all calls listed. -/
inductive AdvStep (U : Nat) | out (b : Bool) | ask (c : Call) (k : Nat → AdvStep U)
  | put (r : Row) (x : Put) (D : List Call) (k : Bx → AdvStep U)
  | move (m : Pair U) (c : Cert) (D : List Call) (k : Reply → AdvStep U)
variable (S : Setup)
/-- side s of the real game; μ holds the cc words of plans; fin reads the end; a stop outputs false -/
def gameStep (fin : Bool → Rec U → Bx → Bool) (E : Env U Nat) (s : Bool) : AdvStep U → Rec U → Hon U Nat → Bx → List (List Nat) → Bool
  | .out v, R, _, b, _ => fin v R b
  | .ask c k, R, h, b, μ => gameStep fin E s (k (c.val E.H)) R h b μ
  | .put r x D k, R, h, b, μ => let b := (b.list D).put P T S' dc (on E.H (D ++ b.L)) r x; gameStep fin E s (k b) R h b μ
  | .move m c D k, R, h, b, μ => if Rule P T E.H R (b.list D) c m then
      let r := moveR P S E h ⟨[], [], μ⟩ (m.move s)
      gameStep fin E s (k r.1) (R.after m r.1) r.2.1 ((b.list D).after m r.1) r.2.2.m
    else false
def realStep (fin : Hash Nat → Bool → Rec U → Bx → Bool) (A : AdvStep U) (s : Bool) (ω : Hide.K Tag Nat → Nat) : Bool :=
  gameStep P T S' dc S (fin fun t a => ω (.call t a)) (envR S ω) s A ⟨[], [], [], [], [], []⟩ ⟨[], [], []⟩ .init []
/-! The same adversary in the Adv2 game; the counters Q and Z are read from it. -/
def askL : List Call → (Hash Nat → Adv2 U) → Adv2 U
  | [], k => k fun _ _ => 0
  | c :: D, k => .ask c fun v => askL D fun H => k fun t a => if (t, a) = c then v else H t a
instance (D) : Decidable (Clean H D) := by unfold Clean; infer_instance
def Bx.descs (b : Bx) : List Nat := b.ots ++ b.rel.flatMap fun ρ => ρ.2.1.eff.A ++ ρ.2.1.shows ++ [ρ.2.1.cms]
/-- shown words that are handles: ot, descriptors, second words of pairs, first words of a plan with no output
opened, cm* of a plan whose change is not opened -/
def Hidden (R : Rec U) (w : Nat) : Prop := w ∈ R.ots ∨ ∃ r ∈ R.rels, w ∈ r.2.eff.A ∨ w ∈ r.2.pairs.map (·.2) ∨
  (w ∈ r.2.pairs.map (·.1) ∧ ∀ o ∈ R.opened, o.p = r.1 → o.i.isNone) ∨ w = r.2.cms ∧ ∀ o ∈ R.opened, o.p = r.1 → o.i.isSome
def probe (w : Nat) : Inst := ⟨0, 0, 0, w, w, [], none, none⟩
/-- it stops at a break among the listed calls; with flag it outputs whether it met one -/
def comp (flag : Bool) : AdvStep U → Bx → Adv2 U
  | .out v, b => (b.descs.map probe).foldr (.boxV · default b.L) (.out (v && !flag))
  | .ask c k, b => .ask c fun v => comp flag (k v) b
  | .put r x D k, b => askL (D ++ b.L) fun H => if Clean H (D ++ b.L) then
      let b := (b.list D).put P T S' dc H r x; comp flag (k b) b else .out flag
  | .move m c D k, b => askL (D ++ b.L) fun H => if Clean H (D ++ b.L) then
      if ∀ ch ∈ chains m, Derived P T H (b.list D) c ch then (cellsOf T m).foldr (.boxV · default (D ++ b.L))
        (.move m fun r => comp flag (k r) ((b.list D).after m r)) else .out false
    else .out flag
def playStep (flag : Bool) (A : AdvStep U) (s : Bool) : Hide.Play Tag :=
  play P S ((comp P T S' dc flag A .init).side P s)
/-- side2 with another end -/
def sideE (e : Bool → Rec U → Adv U) (s : Bool) : Adv2 U → Rec U → Adv U
  | .out b, R => e b R | .ask c k, R => .ask c fun v => sideE e s (k v) R
  | .boxV x w D k, R => .boxV x w D (sideE e s k R) | .boxS x w D k, R => .boxS x w D (sideE e s k R)
  | .look k, R => .look fun B => sideE e s (k B) R
  | .move m k, R => .look fun B =>
      askCm ([false, true].flatMap fun t => (R.names t m).filterMap (R.plain t)) fun cm =>
      if (∀ t, ∀ N ∈ R.names t m, (R.note t N).isSome) ∧ R.verdict P false cm m = R.verdict P true cm m ∧ R.Fair P B cm m
      then .move (m.move s) fun r => sideE e s (k r) (R.after m r) else .out false
open Classical in
/-- the end that tests the premises of the box result on records; only counters are read from it -/
noncomputable def playB (A : AdvStep U) (s : Bool) : Hide.Play Tag := play P S (sideE P (fun _ R => .look fun B => .out (!s && ¬ Rels P
  (R.rels.map fun r => (r.1, r.2, 0)) (Hidden R) (B.v.map ({ · with an := 0 })))) s
  (comp P T S' dc false A .init) ⟨[], [], [], [], [], []⟩)
/-- Y has e, pairs, fee, cm* and descriptors of a release and the effecting data of a release of that plan -/
def Copy (b : Bx) (Y : Form) : Prop := ∃ ρ ∈ b.rel, (∃ ρ' ∈ b.rel, ρ.1 = ρ'.1 ∧ Y.eff = ρ'.2.1.eff) ∧
  Y.eff.A = ρ.2.1.eff.A ∧ Y.e = ρ.2.1.e ∧ Y.pairs = ρ.2.1.pairs ∧ Y.fee = ρ.2.1.fee ∧ Y.cms = ρ.2.1.cms
/-- a derived chain holds a form that is no copy, with a handle or any word that is neither 0 nor a listed answer -/
def Twisted (R : Rec U) (b : Bx) : Prop := ∃ c ch, Derived P T (on H b.L) b c ch ∧ ∃ x ∈ forms ch,
  (∃ w ∈ x.2.eff.A ++ x.2.shows ++ [x.2.cms], Hidden R w ∨ w ∉ 0 :: b.L.map (·.val H)) ∧ ¬ Copy b x.2
/-- every run asks at most q new points (seeds, z, calls of honest code and of the adversary) -/
def Asks (N : Nat) : Hide.O Tag → Hide.Table Tag → Nat → Prop
  | .ask c k, t, q => match t c with
    | some v => Asks N (k v) t q
    | none => 0 < q ∧ ∀ v < N, Asks N (k v) (Function.update t c (some v)) (q - 1)
  | .ret _, _, _ => True | _, _, _ => False
/-- boxes reached by listing calls, steps, roots and releases -/
inductive Reach : Bx → Prop | init : Reach .init | list {b} (D) : Reach b → Reach (b.list D)
  | put {b} (r x) : Reach b → Reach (b.put P T S' dc (on H b.L) r x)
  | rel {b} (ρ) : Reach b → Reach { b with rel := ρ :: b.rel }
  | ots {b} (os) : Reach b → Reach { b with ots := os ++ b.ots }
/-- the adversary can enter the root of each release: under Eo its cc open on shown ot -/
def Enter (E : Env U Nat) (b : Bx) : Prop := ∀ ρ ∈ b.rel, ∃ os ⊆ b.ots,
  E.eo ρ.2.1.eff.ext → ∀ j < ρ.2.1.eff.c, ρ.2.1.eff.cc j ∈ (ccCalls os).map (·.val E.H)
def Table.pick (br : Nat) : Row := (T.rows.find? (·.br = br)).getD (T.rows.headD default)
/-- the rows of honest code, w being a row with the largest ν -/
def Table.rowsAt (w : Row) : Rows := ⟨T.par w, fun br => ((T.pick br).C, (T.pick br).nmax, (T.pick br).K)⟩
end PrunedLedger.M
