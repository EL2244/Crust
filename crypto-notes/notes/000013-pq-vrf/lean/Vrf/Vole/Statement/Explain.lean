import Common.Tools.Same
import Vrf.Vole.Statement.Claims
/-! # The step behind Theorem 3

Fix the tables, the challenge c and the witness w. The hidden entries are in one-to-one correspondence
with the simulator's draws and some left-over coins, and on tables with these entries the honest prover sends the simulated
proof. The first part holds for all hashes (Ops), the second is about the trees. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Finset
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type}

/-- The simulator's draws: corrections, garbled bits, hidden commitments, α, a and the pads. -/
abbrev Shape.Draws (S : Shape) :=
  S.Fix × (S.E → Bits S.Mask) × (Fin S.τ → S.Com) × (Fin S.ln → S.K) × (Fin S.dm → S.K) × (S.Pad → S.K)
/-- Left over: the tails of the hidden leaves in the groups that carry no witness. -/
abbrev Shape.Left (S : Shape) := {i // ¬ S.lead i} → Bits S.Tail
/-- The hidden leaves' tapes, the spare coins, and the hashes of the labels that the verifier lacks. -/
abbrev Shape.Unseen (S : Shape) := ((i : Fin S.τ) → S.Tape i) × (S.Mask → Bits S.Spare) × (S.E → Bits S.Mask)
instance : Fintype S.Fix := inferInstance
instance : Fintype S.Draws := by unfold Shape.Draws; exact @instFintypeProd _ _ _ (@instFintypeProd _ _ _ inferInstance)
instance (i) : Fintype (S.Tape i) := inferInstance
instance : Fintype S.Unseen := by unfold Shape.Unseen; exact @instFintypeProd _ _ Pi.instFintype inferInstance

namespace Ops
variable (O : Ops R Z V)
/-- What the simulator sees: tapes, labels and their hashes, tags, challenges, and the last digest. -/
structure Seen where
  (t : S.Tapes) (lab : S.E → Bits S.Label) (z : S.E → Bits S.Mask) (q : S.Tags) (M : R.Mat) (l : List (R.Ch × R.Msg))
  (χ : R.NH → S.K) (h : O.C.D) (later : Fin O.C.counters → O.C.Later)
/-- The simulator from the opened seeds s to the last digest. -/
def look (x : R.St × R.Say) (σ : O.Salt) (c : S.Chal) (s : S.Leaves S.Seed) (d : S.Draws) : Prog Z V O.Seen := do
  let (fix, garbled, hidden, α, a, pads) := d
  let say := x.2.2 pads
  let t : S.Tapes := (fun t i j => t ⟨i, j⟩) <| ← allD fun y : Σ i, Idx (S.n i) =>
    if y.2 = part c y.1 then pure (hidden y.1, 0, 0) else O.leaf σ y.1 y.2 (s y.1 y.2)
  let r := corrected (rows s t c) fix c
  let z ← all fun e => O.hash σ (fun i j => (t i j).1) e (label r e)
  let q := tags r fun e => z e + form e c • garbled e
  let h ← O.C.first x.1 σ (fun i j => (t i j).1, fix, garbled) x.2.1
  let (M, c₁) ← O.C.one h
  let h ← O.C.second h α (R.beta x.1 x.2.1 M α q (S.lift c)) (say [c₁])
  let (h, l) ← O.C.rounds R.more (fun _ => say) h [(c₁, say [c₁])]
  let χ ← O.C.chi h
  let h ← O.C.third h a (Rel.const (R.batch x.1 x.2.1 l χ) a q (S.lift c))
  pure ⟨t, label r, z, q, M, l, χ, h, fun i =>
    ⟨x.2.1, α, say [c₁], fun r => say ((l.map Prod.fst).drop (R.more - 1 - r)), a, c, i⟩⟩
/-- The proof that the simulator sends. -/
def shown (d : S.Draws) (v : O.Seen) (sent : O.Sent) (i : Fin O.C.counters) (o : O.T.Open) : Proof O :=
  ⟨sent, d.1, d.2.1, o, d.2.2.1, v.later i⟩
/-- The prover from its seeds and spare coins to the last digest, with its proof for each counter, challenge and opening. -/
def upto (x : R.St × R.Say) (w : Bits S.Wit) (σ : O.Salt) (seeds : S.Leaves S.Seed) (spare : S.Mask → Bits S.Spare) :
    Prog Z V (O.C.D × (S.Chal → O.Sent → Fin O.C.counters → O.T.Open → Proof O)) := do
  let (s, m0, tell) := x
  let t : S.Tapes := (fun t i j => t ⟨i, j⟩) <| ← allD fun x : Σ i, Idx (S.n i) => O.leaf σ x.1 x.2 (seeds x.1 x.2)
  let total := fun i => ∑ j, share seeds t i j
  let y := fun m => mask (fun p => (total p.1.1).2 m p.1.2) (spare m)
  let fix : S.Fix := (fun i k => w (.inr k) + (total i).1 (.inr k), fun m p => S.res (y m) p + (total p.1.1).2 m p.1.2)
  let u : S.Tags := (up w fun a => y (.inr a), fun m => y (.inl m))
  let say := tell fun a => y (.inr a)
  let r := rows seeds t 0
  let coms := fun i j => (t i j).1
  let z ← all fun e => O.hash σ coms e (label r e)
  let z' ← all fun e => O.hash σ coms e (label r e + S.cut w)
  let garbled := fun e m => z e m + z' e m + S.f e (y m)
  let v := tags r z
  let h ← O.C.first s σ (coms, fix, garbled) m0
  let (M, c) ← O.C.one h
  let α := R.lines M u fun k => along (R.quad s m0 k) u.1 v.1 1
  let h ← O.C.second h α (R.lines M v fun k => along (R.quad s m0 k) u.1 v.1 2) (say [c])
  let (h, l) ← O.C.rounds R.more (fun _ => say) h [(c, say [c])]
  let χ ← O.C.chi h
  let A := Rel.coeffA (R.batch s m0 l χ) u v
  let h ← O.C.third h (fun k => A (k + 1)) (A 0)
  pure (h, fun c' sent i o => ⟨sent, fix, garbled, o, fun i => coms i (part c' i),
    m0, α, say [c], fun r => say ((l.map Prod.fst).drop (R.more - 1 - r)), fun k => A (k + 1), c', i⟩)
/-- The prover and the simulator in these parts. -/
def Parts : Prop := (∀ x w, O.prove x w = do
    let sent ← O.nonce; let σ ← O.salt x.1 sent; let k ← O.coins x.1 σ w
    let r ← O.upto x w σ (← O.T.grow σ k.1 (w ∘ .inl)) k.2
    Option.map (fun y => r.2 y.2.1 sent y.1 y.2.2) <$> O.search r.1 (O.T.reveal σ k.1 (w ∘ .inl)) (List.finRange _)) ∧
  ∀ (F : Faker O) x, (O.fake F x).Same do
    let sent ← O.nonce; let σ ← O.salt x.1 sent; let plan ← sample F.plan
    let some (i, c) := F.found plan | pure none
    let o ← sample (F.opening c); let d ← sample (unif S.Draws)
    let some s ← O.T.regrow σ c o | pure none
    let v ← O.look x σ c s d
    pure (some ⟨σ, O.shown d v sent i o, ← F.note σ (O.shown d v sent i o), v.h, plan⟩)

variable {O}
/-- The masks, from the tags q = uΔ + v and the messages α and a. -/
def masks (x : R.St × R.Say) (w : Bits S.Wit) (c : S.Chal) (d : S.Draws) (v : O.Seen) : S.Mask → S.K :=
  let (_, _, _, α, a, pads) := d
  let u := up w pads; let Δ := S.lift c; let v₁ := v.q.1 + Δ • u
  let high := fun k : Fin S.dm => ∑ m : Fin S.dm with k ≤ m, Δ ^ (m.val - k.val) * (a m +
    along (R.batch x.1 x.2.1 v.l v.χ) u v₁ (S.dm - m) + if h : m.val + 1 < S.dm then v.q.2 (.inl ⟨m + 1, h⟩) else 0)
  Sum.elim (Sum.elim high (α + R.lines v.M (u, Sum.elim high 0) fun k => along (R.quad x.1 x.2.1 k) u v₁ 1)) pads
/-- **The hidden entries**, from the draws, the left-over coins, the witness and what the simulator saw. -/
def explain (x : R.St × R.Say) (w : Bits S.Wit) (c : S.Chal) (d : S.Draws) (left : S.Left) (v : O.Seen) : S.Unseen :=
  let y := masks x w c d v
  let ρ := fun m => Function.invFun (fun y : S.Chal × Bits S.Spare => mask y.1 y.2) (y m)
  (fun i => (d.2.2.1 i, if h : S.lead i then d.1.1 ⟨i, h⟩ + w ∘ .inr + ∑ j, (v.t i j).2.1 else left ⟨i, h⟩,
      fun m => cutAt (join (ρ m).1 (d.1.2 m + S.res (y m))) i + ∑ j, (v.t i j).2.2 m),
    fun m => (ρ m).2, fun e m => v.z e m + d.2.1 e m + S.f e (y m))
end Ops
/-- On any tables, the draws with the left-over coins and the hidden entries determine each other. -/
def OneToOne : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (Z : Type) (V : Z → Type) (O : Ops R Z V) g x w σ c s,
  S.Exact → Function.Bijective fun y : S.Draws × S.Left => Ops.explain x w c y.1 y.2 (val g (O.look x σ c s y.1))
/-- On tables that hold the hidden entries, the prover reaches the simulator's digest and sends its proof. The prover's seeds
s' are the verifier's off the hidden leaves, and their heads sum to the head of w. -/
def Explains : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (Z : Type) (V : Z → Type) (O : Ops R Z V) g x w σ c s s' d left,
  S.Exact → R.Graded (S.dm + 1) → R.Holds x w → c ≠ 0 → (∀ i j, j ≠ part c i → s' i j = s i j) →
  (∀ i, S.lead i → ∑ j, S.head (s' i j) = w ∘ .inl) →
  let v := val g (O.look x σ c s d); let X := Ops.explain x w c d left v
  (∀ i, val g (O.leaf σ i (part c i) (s' i (part c i))) = X.1 i) →
  (∀ e, val g (O.hash σ (fun i j => (v.t i j).1) e (v.lab e + S.cut w)) = X.2.2 e) →
  let r := val g (O.upto x w σ s' X.2.1); r.1 = v.h ∧ r.2 c = O.shown d v

/-! ## The trees -/
section Trees
variable (G : Gadget) {Head Seed P ι : Type} [Fintype Head]
/-- The inner nodes of the correlated trees, and the one on the path to the hidden leaf. -/
abbrev Gadget.Inner := Σ i : Fin G.τ, Fin (G.n i)
def Gadget.path (c : G.Chal) (p : G.Inner) : Idx p.2 := fun k => part c p.1 (k.castLE (Nat.succ_le_succ p.2.2.le))
/-- From an opening: the tops, and the answers at the hidden inner nodes, whose seeds are δ plus the siblings above. -/
def leanHidden (δ : Bits Head) (c : G.Chal) (o : G.Pos → Bits Head) : (Fin G.τ → Bits Head) × (G.Inner → Bits Head) :=
  (fun i => o ⟨i, 0⟩ + (part c i 0 + 1) • δ,
    fun p => o ⟨p.1, p.2.succ⟩ + (part c p.1 p.2.succ + 1) • (δ + above G o p.1 (p.2 + 1)))
/-- The openings and the hidden entries of the trees determine each other. With these answers the prover opens o, the
verifier regrows its other leaves, the hidden leaf is δ plus all siblings, and the leaves sum to δ. -/
def LeanOpens : Prop := ∀ (G : Gadget) (Head Tail Pad Com Z Salt : Type) (V : Z → Type) [Fintype Head] [Fintype Tail] [Fintype Pad]
  [Fintype Com] [Inhabited Com] (dm ln : ℕ) (T : Salt → Fin G.τ → (n : ℕ) → Idx n → Bits Head → Prog Z V (Bits Head)) δ c,
  Function.Bijective (leanHidden G δ c) ∧ ∀ g σ o, let Y := leanTrees (Tail := Tail) (Pad := Pad) (Com := Com) (dm := dm) (ln := ln) G T
    (∀ p : G.Inner, val g (T σ p.1 p.2 (G.path c p) (δ + above G o p.1 (p.2 + 1))) = (leanHidden G δ c o).2 p) →
    let a := (leanHidden G δ c o).1; let s' := val g (Y.grow σ a δ)
    val g (Y.reveal σ a δ c) = some o ∧ (∃ s ∈ val g (Y.regrow σ c o), ∀ i j, j ≠ part c i → s' i j = s i j) ∧
      ∀ i, s' i (part c i) = δ + above G o i (G.n i + 1) ∧ ∑ j, s' i j = δ
namespace Tr
variable [Inhabited Seed] (hid : ι → Prop) (u : P ⊕ ι → Seed)
def addr : Tr P ι → P ⊕ ι | leaf x => .inr x | node p .. => .inl p
/-- The seed at the root: from the opening if no leaf is hidden, and else a left-over coin. -/
def seedAt (t : Tr P ι) (o : List Seed) : Seed := if ∀ x ∈ t.leaves, ¬ hid x then o.headI else u t.addr
/-- The hidden inner nodes with their answers, and the rest of the opening. The seed of the node p is u p. -/
def explain : Tr P ι → List Seed → List (P × Seed × Seed) × List Seed
  | leaf x, o => ([], if hid x then o else o.tail)
  | node p l r, o => if ∀ x ∈ (node p l r).leaves, ¬ hid x then ([], o.tail) else
    let a := l.explain o; let b := r.explain a.2
    ((p, l.seedAt hid u o, r.seedAt hid u a.2) :: a.1 ++ b.1, b.2)
end Tr
end Trees
namespace Whole
variable (F : Whole)
abbrev Leaf := Σ i, Idx (F.G.n i)
/-- Left over: a seed for each node and leaf, of which those on the paths to hidden leaves are used. -/
abbrev Rest := {p // p ∈ F.tree.1.nodes ++ F.tree.2.nodes} ⊕ F.Leaf → F.Seed
variable {F}
def Rest.at (u : F.Rest) : F.P ⊕ F.Leaf → F.Seed
  | .inl p => if h : p ∈ F.tree.1.nodes ++ F.tree.2.nodes then u (.inl ⟨p, h⟩) else default
  | .inr x => u (.inr x)
def hid (c : F.G.Chal) (x : F.Leaf) : Prop := x.2 = part c x.1
def size (c : F.G.Chal) : ℕ := F.tree.1.count (hid c) + F.tree.2.count (hid c)
/-- The tops, and the entries at the hidden inner nodes. -/
def hidden (σ : F.z.Salt) (c : F.G.Chal) (o : List F.Seed) (u : F.Rest) :
    (F.Seed × F.Seed) × ((z : Pt (S := F.S) F.R F.X) → Option z.Ans) :=
  let a := F.tree.1.explain (hid c) u.at o; let b := F.tree.2.explain (hid c) u.at a.2
  ((F.tree.1.seedAt (hid c) u.at o, F.tree.2.seedAt (hid c) u.at a.2), fun
    | .node σ' p s => if σ' = σ ∧ s = u.at (.inl p) then (a.1 ++ b.1).lookup p else none
    | _ => none)
end Whole
/-- Uniform tops and fresh answers at the hidden nodes have the law of a uniform opening with uniform left-over seeds. With
these answers the prover opens o, and the verifier regrows its other leaves. A long opening is always refused. -/
def WholeOpens : Prop := ∀ (F : Whole) (σ : F.z.Salt) (c : F.G.Chal) δ,
  (F.cap < Whole.size c → ∀ a g, val g (F.ops.T.reveal σ a δ c) = none) ∧ (Whole.size c ≤ F.cap →
  ((unif (F.Seed × F.Seed)).bind fun a => (lawWith (Env.random Pt.law).answer (F.ops.T.reveal σ a δ c) fun _ => none).map (a, ·)) =
    ((unif (Fin (Whole.size c) → F.Seed)).bind fun o => (unif F.Rest).map fun u =>
      let y := Whole.hidden σ c (List.ofFn o) u; (y.1, some (List.ofFn o), y.2)) ∧
  ∀ (o : List F.Seed) u (g : (z : Pt (S := F.S) F.R F.X) → z.Ans), o.length = Whole.size c → let y := Whole.hidden σ c o u
    (∀ z v, y.2 z = some v → g z = v) → let s' := val g (F.ops.T.grow σ y.1 δ)
    val g (F.ops.T.reveal σ y.1 δ c) = some o ∧ (∃ s ∈ val g (F.ops.T.regrow σ c o), ∀ i j, j ≠ part c i → s' i j = s i j) ∧
      ∀ i, s' i (part c i) = u (.inr ⟨i, part c i⟩))
end Vrf.Vole
