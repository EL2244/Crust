import Vrf.Nizk.Statement
import Vrf.Vole.Statement.Rel
/-! # VOLE in the head with residue masks

The proof system of designs/d-symmetric/proofs.md, sections 1 and 6. This file has the algebra, the prover and the verifier.
They call their hashes through `Ops`, which Statement/Modes.lean fills in with hashed trees or with ciphers. Sums of bits are
XORs, and K has characteristic 2. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Finset Polynomial

/-- The index of a node after n + 1 turns, the first turn first. -/
abbrev Idx (n : ℕ) := Bits (Fin (n + 1))
/-- Runs one program for each index and collects the values. -/
def all {Z ι β : Type} {V : Z → Type} [Fintype ι] (f : ι → Prog Z V β) : Prog Z V (ι → β) :=
  (fun v i => v (Fintype.equivFin ι i)) <$> each _ fun n => f ((Fintype.equivFin ι).symm n)
/-- The same, where the type of the value follows the index. -/
def allD {Z ι : Type} {V : Z → Type} {β : ι → Type} [Fintype ι] (f : (i : ι) → Prog Z V (β i)) : Prog Z V ((i : ι) → β i) :=
  (fun v i => v i (Finset.mem_toList.2 (mem_univ i))) <$> go (univ : Finset ι).toList
where go : (l : List ι) → Prog Z V ((i : ι) → i ∈ l → β i)
  | [] => pure fun _ h => nomatch h
  | a :: l => do
    let x ← f a; let v ← go l
    pure fun i h => if e : i = a then e ▸ x else v i ((List.mem_cons.1 h).resolve_left e)
/-- The result of a program on the tables g. It is read only for programs that draw nothing. -/
def val {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) : Prog Z V α → α
  | .ret a => a
  | .draw p k => val g (k p.support_nonempty.some)
  | .ask z k => val g (k (g z))

/-- The tables behind residue masks. Group i has 2^(n i + 1) leaves. -/
structure Gadget where
  (K E Spare : Type) (τ : ℕ) (n : Fin τ → ℕ)
  /-- The groups that fix the challenge and carry the witness. The others serve the masks alone. -/
  (lead : Fin τ → Prop)
  [field : Field K] [alg : Algebra F2 K] [finK : Fintype K] [finE : Fintype E] [finP : Fintype Spare]
  /-- Remaindering: a challenge, or a mask's residues, as an element of K, and the part of a mask that no group fixes. -/
  (lift : Bits {p : Σ i, Fin (n i + 1) // lead p.1} →ₗ[F2] K) (free : Bits Spare →ₗ[F2] K)
  /-- The products f_e(u) g_e(Δ) with their weights, and the weight of a residue in row t of group i. -/
  (f : E → K →ₗ[F2] F2) (g : E → Bits {p : Σ i, Fin (n i + 1) // lead p.1}) (weight : E → K)
  /-- The residues of an element of K in the other groups. -/
  (res : K →ₗ[F2] Bits {p : Σ i, Fin (n i + 1) // ¬ lead p.1})
  (treeWeight : (p : Σ i, Fin (n i + 1)) → Idx (n p.1) →ₗ[F2] K)
attribute [instance] Gadget.field Gadget.alg Gadget.finK Gadget.finE Gadget.finP
namespace Gadget
variable (S : Gadget)
abbrev Pos := Σ i, Fin (S.n i + 1)
/-- A challenge names one hidden leaf in each group. Its b bits are the residues of Δ. -/
abbrev Chal := Bits {p : S.Pos // S.lead p.1}
abbrev Side := Bits {p : S.Pos // ¬ S.lead p.1}
abbrev Leaves (β : Type) := (i : Fin S.τ) → Idx (S.n i) → β
variable {S}
def join (c : S.Chal) (x : S.Side) : Bits S.Pos := fun p => if h : S.lead p.1 then c ⟨p, h⟩ else x ⟨p, h⟩
def cutAt (x : Bits S.Pos) (i : Fin S.τ) : Idx (S.n i) := fun t => x ⟨i, t⟩
/-- The residues of Δ in all groups, and the hidden leaf of group i. -/
def spot (c : S.Chal) : Bits S.Pos := join c (S.res (S.lift c))
def part (c : S.Chal) (i : Fin S.τ) : Idx (S.n i) := cutAt (spot c) i
def form (e : S.E) (c : S.Chal) : F2 := ∑ p, S.g e p * c p
def mask (ρ : S.Chal) (x : Bits S.Spare) : S.K := S.lift ρ + S.free x
variable (S)
/-- The tables multiply: the residues of u and the products give uΔ. Challenges are distinct in K, a uniform list of
residues with a uniform spare part is a uniform mask, and no label is an empty sum. -/
structure Exact : Prop where
  mul : ∀ (ρ c : S.Chal) x, ∑ p, spot c p • S.treeWeight p (cutAt (join ρ (S.res (mask ρ x))) p.1) +
    ∑ e, (S.f e (mask ρ x) * form e c) • S.weight e = mask ρ x * S.lift c
  inj : Function.Injective S.lift
  onto : Function.Bijective fun y : S.Chal × Bits S.Spare => mask y.1 y.2
  used : ∀ e, S.g e ≠ 0
end Gadget
open Gadget

/-- The sizes. The witness has a head, which needs no correction, and a tail. There are dm masks for the degree check,
which takes degree dm + 1, one mask for each of the ln lines, and masks that serve as pads. -/
structure Shape extends Gadget where
  (Head Tail Pad Seed Com Label : Type) (dm ln : ℕ)
  [finH : Fintype Head] [finT : Fintype Tail] [finS : Fintype Seed] [finC : Fintype Com] [finL : Fintype Label]
  [finA : Fintype Pad] [zeroS : Inhabited Seed] [zeroC : Inhabited Com]
  /-- The head of a leaf's string, read from its seed, and the part of a string that labels keep. -/
  (head : Seed → Bits Head) (cut : Bits (Head ⊕ Tail) →ₗ[F2] Bits Label)
attribute [instance] Shape.finH Shape.finT Shape.finS Shape.finC Shape.finL Shape.finA Shape.zeroS Shape.zeroC

namespace Shape
variable (S : Shape)
abbrev Wit := S.Head ⊕ S.Tail
abbrev Mask := (Fin S.dm ⊕ Fin S.ln) ⊕ S.Pad
/-- What the hash of a leaf gives: its commitment, the tail of its string, and a residue for each mask. -/
abbrev Tape (i : Fin S.τ) := S.Com × Bits S.Tail × (S.Mask → Idx (S.n i))
abbrev Tapes := (i : Fin S.τ) → Idx (S.n i) → S.Tape i
/-- One party's rows: for each bit of the challenge, a string and a residue for each mask. -/
abbrev Rows := (p : S.Pos) → Bits S.Wit × (S.Mask → Idx (S.n p.1))
/-- Tags, or intercepts, or slopes: of the witness with the pads, and of the other masks. -/
abbrev Tags := (S.Wit ⊕ S.Pad → S.K) × (Fin S.dm ⊕ Fin S.ln → S.K)
/-- Corrections: of the witness in the groups that carry it, and of the masks in the others. -/
abbrev Fix := ({i // S.lead i} → Bits S.Tail) × (S.Mask → S.Side)
variable {S}
def share (s : S.Leaves S.Seed) (t : S.Tapes) (i) (j : Idx (S.n i)) : Bits S.Wit × (S.Mask → Idx (S.n i)) :=
  (Sum.elim (S.head (s i j)) (t i j).2.1, (t i j).2.2)
/-- The sum over the leaves whose index differs from c in bit p. No hidden leaf enters. The prover takes c = 0. -/
def rows (s : S.Leaves S.Seed) (t : S.Tapes) (c : S.Chal) : S.Rows :=
  fun p => ∑ j with j p.2 ≠ spot c p, share s t p.1 j
/-- The verifier adds the corrections. -/
def corrected (r : S.Rows) (fix : S.Fix) (c : S.Chal) : S.Rows :=
  fun p => if h : S.lead p.1 then ((r p).1 + spot c p • Sum.elim (0 : Bits S.Head) (fix.1 ⟨p.1, h⟩), (r p).2)
    else ((r p).1, (r p).2 + spot c p • fun m t => fix.2 m ⟨⟨p.1, t⟩, h⟩)
def label (r : S.Rows) (e : S.E) : Bits S.Label := S.cut (∑ p, S.g e p • (r p.1).1)
/-- From the rows and the shares z of the products to the elements of K. -/
def tags (r : S.Rows) (z : S.E → Bits S.Mask) : S.Tags :=
  let y := fun m => ∑ p, S.treeWeight p ((r p).2 m) + ∑ e, z e m • S.weight e
  (Sum.elim (fun k => S.lift fun p => (r p.1).1 k) fun a => y (.inr a), fun m => y (.inl m))
/-- The first message, with all commitments. -/
abbrev First (S : Shape) := S.Leaves S.Com × S.Fix × (S.E → Bits S.Mask)
end Shape
open Shape

/-- The coefficient of t^k in φ(w + t v). -/
def along {K ι : Type} [Field K] [Fintype K] (φ : (ι → K) → K) (w v : ι → K) (k : ℕ) : K :=
  (Lagrange.interpolate univ id fun t => φ (w + t • v)).coeff k
/-- φ, made homogeneous of degree d, at the tags q and at Δ. At Δ = 0 only the part of degree d is left. -/
def homog {K ι : Type} [Field K] [Fintype K] (d : ℕ) (φ : (ι → K) → K) (q : ι → K) (Δ : K) : K :=
  if Δ = 0 then along φ 0 q d else Δ ^ d * φ (Δ⁻¹ • q)
variable {S : Shape} (R : Rel S.K S.Wit S.Pad)
namespace Rel
/-- The columns of the matrix of the line check: witness and pads, masks of the degree check, quadratic constraints. -/
abbrev Col := (S.Wit ⊕ S.Pad) ⊕ Fin S.dm ⊕ R.NQ
abbrev Mat := Fin S.ln → R.Col → S.K
/-- R·Q + Q', where y gives the entries of the quadratic constraints. -/
def lines (M : R.Mat) (q : S.Tags) (y : R.NQ → S.K) : Fin S.ln → S.K :=
  fun r => ∑ k, M r k * Sum.elim q.1 (Sum.elim (fun m => q.2 (.inl m)) y) k + q.2 (.inr r)
def batch (s : R.St) (m : R.M0) (l : List (R.Ch × R.Msg)) (χ : R.NH → S.K) (x : S.Wit ⊕ S.Pad → S.K) : S.K :=
  ∑ k, χ k * R.high s m l k x
/-- The only intercepts β with R·Q + Q' = αΔ + β. -/
def beta (s : R.St) (m : R.M0) (M : R.Mat) (α : Fin S.ln → S.K) (q : S.Tags) (Δ : S.K) : Fin S.ln → S.K :=
  fun r => R.lines M q (fun k => homog 2 (R.quad s m k) q.1 Δ) r + α r * Δ
/-- The only constant term of A that meets the degree check. a k is the coefficient of Δ^(k + 1). -/
def const (φ : (S.Wit ⊕ S.Pad → S.K) → S.K) (a : Fin S.dm → S.K) (q : S.Tags) (Δ : S.K) : S.K :=
  homog (S.dm + 1) φ q.1 Δ + ∑ k : Fin S.dm, (Δ ^ k.val * q.2 (.inl k) + a k * Δ ^ (k.val + 1))
/-- The coefficient of Δ^k in the prover's A, from the slopes u and the intercepts v. -/
def coeffA (φ : (S.Wit ⊕ S.Pad → S.K) → S.K) (u v : S.Tags) (k : ℕ) : S.K := along φ u.1 v.1 (S.dm + 1 - k) +
  ∑ m : Fin S.dm, ((if m.val = k then v.2 (.inl m) else 0) + if m.val + 1 = k then u.2 (.inl m) else 0)
end Rel

/-- The seed trees of a proof, as programs on oracles: all leaves; an opening of all but the hidden ones, if it is short
enough; and the leaves that an opening gives. The head δ of the witness may enter the trees. -/
structure Trees (S : Shape) {Z : Type} (V : Z → Type) (Salt : Type) where
  (Tops Open : Type) [fin : Fintype Tops] [ne : Nonempty Tops]
  grow : Salt → Tops → Bits S.Head → Prog Z V (S.Leaves S.Seed)
  reveal : Salt → Tops → Bits S.Head → S.Chal → Prog Z V (Option Open)
  regrow : Salt → S.Chal → Open → Prog Z V (Option (S.Leaves S.Seed))
attribute [instance] Trees.fin Trees.ne
/-- The challenges, for first messages in F. D holds the transcript so far, or a digest of it. -/
structure Chain {Z : Type} (V : Z → Type) (Salt F : Type) where
  (D : Type) (counters : ℕ)
  (first : R.St → Salt → F → R.M0 → Prog Z V D) (one : D → Prog Z V (R.Mat × R.Ch))
  (second : D → (α β : Fin S.ln → S.K) → R.Msg → Prog Z V D)
  /-- The further rounds, with the number of those that are left. -/
  (ask : ℕ → D → Prog Z V R.Ch) (next : ℕ → D → R.Msg → Prog Z V D)
  (chi : D → Prog Z V (R.NH → S.K)) (third : D → (Fin S.dm → S.K) → S.K → Prog Z V D)
  /-- The challenge that a counter gives, if it passes the proof of work. -/
  last : D → Fin counters → Prog Z V (Option S.Chal)
/-- All hashes of a proof. -/
structure Ops (Z : Type) (V : Z → Type) where
  (Salt Sent : Type)
  (T : Trees S V Salt) (C : Chain R V Salt S.First)
  /-- The part of the salt that is sent, the salt, and the prover's coins. -/
  (nonce : Prog Z V Sent) (salt : R.St → Sent → Prog Z V Salt)
  coins : R.St → Salt → Bits S.Wit → Prog Z V (T.Tops × (S.Mask → Bits S.Spare))
  leaf : Salt → (i : Fin S.τ) → Idx (S.n i) → S.Seed → Prog Z V (S.Tape i)
  /-- The hash of a label, which may also cover the commitments. One call serves all masks. -/
  hash : Salt → S.Leaves S.Com → S.E → Bits S.Label → Prog Z V (Bits S.Mask)

variable {R} {Z : Type} {V : Z → Type}
namespace Chain
variable {Salt F : Type} (C : Chain R V Salt F)
/-- All that follows the first message, but for the opening. -/
structure Later where
  (m0 : R.M0) (α : Fin S.ln → S.K) (m1 : R.Msg) (msgs : Fin R.more → R.Msg) (a : Fin S.dm → S.K) (c : S.Chal)
  (ctr : Fin C.counters)
/-- The further rounds. The answer in round r is a r, applied to the challenges so far. -/
def rounds : (k : ℕ) → (a : Fin k → List R.Ch → R.Msg) → C.D → List (R.Ch × R.Msg) → Prog Z V (C.D × List (R.Ch × R.Msg))
  | 0, _, h, l => pure (h, l)
  | k + 1, a, h, l => do
    let c ← C.ask k h; let m := a 0 (c :: l.map Prod.fst); let h ← C.next k h m
    rounds k (fun r => a r.succ) h ((c, m) :: l)
/-- The digest on which the proof of work is done, from a first message f and tags q. -/
def replay (s : R.St) (σ : Salt) (f : F) (q : S.Tags) (π : C.Later) : Prog Z V C.D := do
  let Δ := S.lift π.c
  let h ← C.first s σ f π.m0
  let (M, c) ← C.one h
  let h ← C.second h π.α (R.beta s π.m0 M π.α q Δ) π.m1
  let (h, l) ← C.rounds R.more (fun r _ => π.msgs r) h [(c, π.m1)]
  let χ ← C.chi h
  C.third h π.a (Rel.const (R.batch s π.m0 l χ) π.a q Δ)
def accepts (s : R.St) (σ : Salt) (f : F) (q : S.Tags) (π : C.Later) : Prog Z V Bool := do
  let h ← C.replay s σ f q π
  pure (decide (π.c ≠ 0 ∧ (← C.last h π.ctr) = some π.c))
end Chain

variable (O : Ops R Z V)
structure Proof where
  (sent : O.Sent) (fix : S.Fix) (garbled : S.E → Bits S.Mask) (opening : O.T.Open)
  (hidden : Fin S.τ → S.Com) (later : O.C.Later)
namespace Ops
/-- What an opening gives the verifier: the whole first message, and the tags. -/
def recover (σ : O.Salt) (π : Proof O) : Prog Z V (Option (S.First × S.Tags)) := do
  let c := π.later.c
  let some s ← O.T.regrow σ c π.opening | pure none
  let t : S.Tapes := (fun t i j => t ⟨i, j⟩) <| ← allD fun x : Σ i, Idx (S.n i) =>
    if x.2 = part c x.1 then pure (π.hidden x.1, 0, 0) else O.leaf σ x.1 x.2 (s x.1 x.2)
  let r := corrected (rows s t c) π.fix c
  let z ← all fun e => O.hash σ (fun i j => (t i j).1) e (label r e)
  pure (some ((fun i j => (t i j).1, π.fix, π.garbled), tags r fun e => z e + form e c • π.garbled e))
def verify (s : R.St) (π : Proof O) : Prog Z V Bool := do
  let σ ← O.salt s π.sent
  let some (F, q) ← O.recover σ π | pure false
  O.C.accepts s σ F q π.later
/-- The first counter from the list that gives a nonzero challenge and a short opening. -/
def search (h : O.C.D) (reveal : S.Chal → Prog Z V (Option O.T.Open)) :
    List (Fin O.C.counters) → Prog Z V (Option (Fin O.C.counters × S.Chal × O.T.Open))
  | [] => pure none
  | i :: l => do
    let some c ← O.C.last h i | search h reveal l
    if c = 0 then search h reveal l else
    let some o ← reveal c | search h reveal l
    pure (some (i, c, o))
def prove (x : R.St × R.Say) (w : Bits S.Wit) : Prog Z V (Option (Proof O)) := do
  let (s, m0, tell) := x
  let sent ← O.nonce
  let σ ← O.salt s sent
  let (top, spare) ← O.coins s σ w
  let δ := w ∘ .inl
  let seeds ← O.T.grow σ top δ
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
  let some (i, c', o) ← O.search h (O.T.reveal σ top δ) (List.finRange _) | pure none
  pure (some ⟨sent, fix, garbled, o, fun i => coms i (part c' i),
    m0, α, say [c], fun r => say ((l.map Prod.fst).drop (R.more - 1 - r)), fun k => A (k + 1), c', i⟩)
end Ops
end Vrf.Vole
