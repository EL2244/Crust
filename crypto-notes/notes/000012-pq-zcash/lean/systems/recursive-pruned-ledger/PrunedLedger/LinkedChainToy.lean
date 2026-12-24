import PrunedLedger.Derivations
import PrunedLedger.RowsMintToy
/-! Derived chains at toy sizes, and refusals: one under Eo, and one under Cy with serve, bind, update, val, a lift, a tally
at a free anchor and a merge -/
namespace PrunedLedger.M
set_option maxRecDepth 100000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 400000
section
variable (T : Table) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (dc : Nat) (r : Row)
instance dL : ∀ a l b, Decidable (Lifts T H a l b)
  | _, [], _ => Nat.decEq .. | _, l :: ls, b => have := dL (l.hi H) ls b; by unfold Lifts; infer_instance
instance dA (x m) : ∀ l n t n' t', Decidable (Adds H S x m l n t n' t')
  | [], _, _, _, _ => by unfold Adds; infer_instance
  | s :: l, n, t, n', t' => have := dA x m l (n - 1) (s.place :: t) n' t'; by unfold Adds; infer_instance
instance (e h x) : Decidable (Swept T H e h x) := by unfold Swept; split <;> infer_instance
instance (o x) : Decidable (Bound H o x) := by unfold Bound; split <;> infer_instance
instance (a b x) : Decidable (Joined a b x) := @List.decidableBEx _ _ (fun _ => @List.decidableBEx _ _
  (fun _ => by split <;> infer_instance) _) _
instance (o s) : Decidable (CStep.Ok T H dc o s) := by unfold CStep.Ok; split <;> infer_instance
instance (o s) : Decidable (Take.Ok T H S G r o s) := by unfold Take.Ok; split <;> infer_instance
instance dT (W) : ∀ l k, Decidable (Takes T H S G r W l k)
  | [], _ => by unfold Takes; infer_instance
  | t :: l, k => have := dT W l (t.adds H ++ k); by unfold Takes; infer_instance
instance (l : List Take) (k) : Decidable (∃ n m avk t t', .grow n m avk t t' ∈ l ∧ k = okW H n t m avk) :=
  decidable_of_iff (l.any fun | .grow n m avk t _ => k == okW H n t m avk | _ => false) (by
    rw [List.any_eq_true]
    refine ⟨fun ⟨x, a, b⟩ => ?_, fun ⟨_, _, _, _, _, a, b⟩ => ⟨_, a, by simpa using b⟩⟩
    cases x <;> simp at b
    exact ⟨_, _, _, _, _, a, b⟩)
instance (o s) : Decidable (Step.Ok T H S G dc r o s) := by unfold Step.Ok; split <;> infer_instance
instance dD : ∀ l, Decidable (Der T H S G dc r l)
  | [] => isTrue trivial | _ :: l => have := dD l; by unfold Der; infer_instance
instance (c s) : Decidable (Stamp.Ok T H S G dc c s) := by unfold Stamp.Ok; infer_instance
instance (d) : Decidable (DChain.Ok T H S G dc d) := by unfold DChain.Ok; infer_instance
end
namespace ToyLinkedChain
open PrunedLedger.ToySizeRuns
def r : Row := ⟨0, 1, 2, 5, 6, 4, .Eo, 16, 16, []⟩
def T : Table := ⟨P, 1, [r]⟩
theorem T_ok : T.Ok := ⟨rfl, ⟨r, .head _, rfl⟩, by decide, List.forall_mem_singleton.2 P_ok⟩
def G : Tokens := ⟨fun η a l => mix (H .ot [η, H .tk [a]]) l, fun o l t => t == mix o l⟩
def R : Roster := ⟨2, [(1, H .tk [5]), (2, H .tk [6]), (3, H .tk [7])], 9⟩
def K : Keys Nat := { A with avk := R.avk H }
def note (id : Nat) : Note Nat := ⟨addr K 0, 9, H .mint [id], id⟩
def κ (id : Nat) : Nat := ((note id).tri H).κ
def c0 : Chain := [[(mint H (κ 7) 7 9).toForm, (mint H (κ 8) 8 9).toForm], [], [], [], []]
def q : Req Nat := ⟨[(0, note 7)], [(addr B 0, 6)], addr K 1, 3, 2, 0, 0, [1], 9, []⟩
def Y : WForm := pform P H S K 0 q 7 [] c0 5 1
/-- place i is linked, place j has its token in the link; the holder of ask signs under ot; the token of dr is off by t -/
def d (i j ask t : Nat) : DChain :=
  let a := an T H c0 5; let s := Y.eff.s H 0; let ot := H .ot [40, H .tk [ask]]; let c := LinkedMode.cc H ot s 1 1
  let sl := fun i => (⟨i + 1, H .tk [5 + i], sibs (H .mem) 4 (R.leaves H) i, G.sign 40 (5 + i) s, 40⟩ : Slot)
  let k : LinkedMode.Lk := ⟨{ (default : Au) with
    pol := R.pol H, γ := (Y.s 0).γ, rest := (Y.s 0).rest, β := (Y.s 0).β, slots := [sl i, sl j], ζ := coin H K q 7 6 0 }, ot, s, 1, 0⟩
  let v := H .iv (Y.inst P 0 0).body; let l := H .dl [Y.eff.a 0, c]; let w := H .jn [v, l]
  ⟨c0 ++ [[Y.toForm]], [⟨5, 5, [Y.toForm], fun _ => ot,
    [.node a [(v, a, [])] [.dl (Y.eff.a 0) c k, .dr s ot (G.sign 40 ask s + t), .join true v l, .join false 0 w,
      .join false (H .ls [0, w]) (H .dr [s, ot])] (chain H 0 [w, H .dr [s, ot]]),
     .pay (Y.inst P a 0) (Y.v 0) (span T H (ancs T H c0 5)) none]⟩], [κ 7, κ 8]⟩
theorem good : (d 2 0 7 0).Ok T H S G 1 ∧ ¬ (d 2 2 7 0).Ok T H S G 1 ∧ ¬ (d 2 0 9 0).Ok T H S G 1 ∧
    ¬ (d 2 0 7 1).Ok T H S G 1 := by decide +kernel
theorem clean : Clean H ((d 2 0 7 0).calls T H 1 ++ R.calls H) := clean_of (by decide +kernel)
end ToyLinkedChain
namespace ToyDerivedChain
open PrunedLedger.ToySizeRuns
def r : Row := ⟨0, 1, 2, 5, 6, 4, .Cy, 1, 2, []⟩
def T : Table := ⟨P, 1, [r]⟩
theorem T_ok : T.Ok := ⟨rfl, ⟨r, .head _, rfl⟩, by decide, List.forall_mem_singleton.2 P_ok⟩
def G : Tokens := ⟨fun _ _ _ => 0, fun _ _ _ => false⟩
def R : Roster := ⟨2, [(S.pub 1, 5), (S.pub 2, 6), (S.pub 3, 7)], 9⟩
def K : Keys Nat := { A with avk := R.avk H }
def note (id : Nat) : Note Nat := ⟨addr K 0, 9, H .mint [id], id⟩
def κ (id : Nat) : Nat := ((note id).tri H).κ
def c0 : Chain := [[(mint H (κ 7) 7 9).toForm, (mint H (κ 8) 8 9).toForm], [], [], [], []]
def Y (id ℓ : Nat) : WForm := pform P H S K 0 ⟨[(0, note id)], [(addr B 0, 6)], addr K 1, 3, 2, 0, 0, [1], 9, []⟩ id [] c0 ℓ 1
def a (ℓ : Nat) : Nat := an T H c0 ℓ
def sp (ℓ : Nat) : Nat := span T H (ancs T H c0 ℓ)
/-- the lift from an_4 to an_5 -/
def up : Lift := ⟨a 4, 1, rt P H c0, hist P H c0, sibs (H .spn) 2 [a 4] 0 ++ [(true, tree (H .spn) 2 ((List.range 4).map a))]⟩
def child (x : Fact) : Child := ⟨0, a 4, tree (H .ct) 1 [x.word H], [(x, [(false, 0)])]⟩
def χ (id : Nat) : Nat := (K.full H 0 (note id)).mk' H
def sv : Fact := .sv 0 1 (trail H 3 0 [H .nf [χ 7, 0]])
/-- a service reads a word; the wallet binds it to the key χ id -/
def cache (id : Nat) : List Step := let o := { child (.un 0 1 (χ id)) with lo := a 4 }
  [.cache (.update o o (a 4) [.un 0 1 (χ id)]), .cache (.bind { child sv with lo := a 4 } [(.un 0 1 (χ id), 3)]),
   .cache (.read (a 4) 1 (rt P H (c0.take 4)) (hist P H (c0.take 4)) (sp 4) []
     [(sv, 3, (readOf P H (c0.take 4) (H .nf [χ 7, 0]) 0).toList.map (H .nf [χ 7, 0], ·))])]
/-- places i, then j, sign in two steps; the first is at the word 777, which is no anchor -/
def auth (Y : WForm) (i j : Nat) : List Step :=
  let m := msg H (Y.eff.tx H) 0 1; let p := R.pol H
  let sl := fun i => (⟨S.pub (i + 1), 5 + i, sibs (H .mem) 4 (R.leaves H) i, S.sign (i + 1) m, 0⟩ : Slot)
  let ok := okW H 1 [i] m K.avk
  [.node 0 [(ok, 777, [])] [.grow 1 m K.avk [i] [i], .ok p m (some (1, [i])) [sl j] 0 [j, i], .si (Y.eff.a 0) (Y.eff.tx H) 0 (Y.eff.a 0)
      { (default : Au) with pol := p, γ := (Y.s 0).γ, rest := (Y.s 0).rest, β := (Y.s 0).β, hi := 1 } [j, i]] (Y.eff.s H 0),
   .node 777 [] [.ok p m none [sl i] 1 [i]] ok]
def d (id i j : Nat) (l : List Lift) : DChain :=
  let X := Y id 4; let Z := Y (15 - id) 5; let v := fun Y : WForm => H .iv (Y.inst P 0 0).body
  let w := fun Y : WForm => word T H r (fun _ => 0) Y.toForm
  ⟨c0 ++ [[X.toForm, Z.toForm]], [⟨5, 5, [Z.toForm, X.toForm], fun _ => 0,
    [.node (a 5) [(w X, a 4, l), (w Z, a 5, [])] [.join false 0 (w Z), .join false (H .ls [0, w Z]) (w X)] (top H [w Z, w X]),
     .node (a 4) [(v X, a 4, []), (X.eff.s H 0, 0, [])] [.join true (v X) (X.eff.s H 0)] (w X),
     .node (a 5) [(v Z, a 5, []), (Z.eff.s H 0, 0, [])] [.join true (v Z) (Z.eff.s H 0)] (w Z),
     .pay (X.inst P (a 4) 0) { X.v 0 with ev := (X.v 0).ev.map fun e => ⟨e.π, []⟩ } (sp 4)
       (some ({ child (.un 0 1 (χ id)) with lo := a 4 }, [])),
     .pay (Z.inst P (a 5) 0) (Z.v 0) (sp 5) none] ++ auth X i j ++ auth Z 0 1 ++ cache id⟩], [κ 7, κ 8]⟩
theorem good : (d 7 2 0 [up]).Ok T H S G 1 ∧ ¬ (d 8 2 0 [up]).Ok T H S G 1 ∧ ¬ (d 7 2 2 [up]).Ok T H S G 1 ∧
    ¬ (d 7 2 0 []).Ok T H S G 1 := by decide +kernel
theorem clean : Clean H ((d 7 2 0 [up]).calls T H 1 ++ calls T H ((d 7 2 0 [up]).wit T H)) := clean_of (by decide +kernel)
end ToyDerivedChain
end PrunedLedger.M
