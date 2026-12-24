import NodeHiding.NodeBounds
import RecursiveVerifier.EvaluatorTables
/-! The circuit of a file, the prover's program for the words that depend on the fold draws, and its check. Definitions.
A table gives a word for each column 256 u + j, with blocks u counted from the end of the zone. -/
open Finset Classical
namespace NodeHiding.Files
open TowerField RecursiveVerifier

/-- A constraint: the sum of the products equals the form c. -/
structure Con where
  ps : List (Lc × Lc)
  c : Lc
deriving DecidableEq
def cols (l : Lc) : List ℕ := l.map Prod.fst
def Con.cols (k : Con) : List ℕ := (k.ps.flatMap fun p => Files.cols p.1 ++ Files.cols p.2) ++ Files.cols k.c
/-- row r of products, of linear constraints and of sums of eight products -/
def row (G : ℕ → ℕ → Lc) (kind r : ℕ) : Con :=
  if kind = 0 then ⟨[(G 0 r, G 1 r)], G 2 r⟩ else if kind = 1 then ⟨[], G 3 r⟩
  else ⟨(List.range 8).map fun i => (G (16 + i) r, G (24 + i) r), G 8 r⟩
def kT (a : K) : T := ⟨a, 0, 0⟩
def comp (f : T → K) (l : Lc) : Lc := (l.filter fun e => f e.2 ≠ 0).map fun e => (e.1, kT (f e.2))
/-- a linear row is three constraints over the words -/
def parts (k : Con) : List Con := let ps := k.ps.filter fun p => p.1 ≠ [] ∧ p.2 ≠ []
  if ps = [] then [⟨[], comp T.c0 k.c⟩, ⟨[], comp T.c1 k.c⟩, ⟨[], comp T.c2 k.c⟩] else [⟨ps, k.c⟩]
/-- w₀ + 𝗒 w₁ + 𝗒² w₂ -/
def tri (l : List ℕ) : Lc := l.zip [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩]

/-- what three words hold: a pad, a message of round e, or the table's value at the point -/
inductive Src | pad (e : ℕ) | msg (second : Bool) (e : ℕ) | val
deriving DecidableEq
inductive Step
  | solve (k : Con) (outs : List ℕ)      -- the words outs, from the constraint k
  | block (u cls : ℕ)                    -- derived words of block u
  | elt (outs : List ℕ) (s : Src)
  | word (i : ℕ)                         -- word i of κ°, u°, s°
deriving DecidableEq
/-- How a block is filled: the words read, written and changed, the bits of word 167 that are 0, and for step m the
row that defines a bit; bt y = m + 1 for that bit. -/
structure Fill where
  (ins outs chg zero : List ℕ)
  rows : Array (ℕ × ℕ)
  bt : Array ℕ
  at' : Array ℕ
/-- The advice.  Step m writes the columns c with tm c = m + 1.  st: the words that hold id, rank, key and root;
acc: the words of the header that hold the accumulator; br: the branch bit. -/
structure Plan where
  n : ℕ
  (pi ch e0 e1 u t : ℕ → List ℕ)
  (v s κ k salt a y d st acc : List ℕ)
  br : ℕ
  final : Con
  (claim weight : Con)
  steps : Array Step
  tms : Array ℕ
  masks : Array (Option ℕ)
  fills : Array Fill
  bstep : ℕ → ℕ
  mode : ℕ → ℕ × ℕ × K
  place : ℕ → ℕ × ℕ

/-- steps that each write their own places -/
def run {V : Type} (tm : ℕ → ℕ) (sel : ℕ → Bool) (f : ℕ → (ℕ → V) → ℕ → V) (t : ℕ → V) : ℕ → ℕ → V
  | 0 => t
  | n + 1 => fun c => if tm c = n + 1 ∧ sel n then f n (run tm sel f t n) c else run tm sel f t n c

noncomputable section
abbrev Tbl := ℕ → KK
def ev (t : Tbl) (l : Lc) : FF := (l.map fun e => iF e.2 * algebraMap KK FF (t e.1)).sum
def Con.lhs (k : Con) (t : Tbl) : FF := (k.ps.map fun p => ev t p.1 * ev t p.2).sum
def Con.Holds (k : Con) (t : Tbl) : Prop := k.lhs t = ev t k.c
def bas : Module.Basis (Fin 3) KK FF := (AdjoinRoot.powerBasis fF_irr.ne_zero).basis.reindex
  (finCongr ((AdjoinRoot.powerBasis_dim _).trans fF_deg))
/-- the three words of x, at the columns l -/
def put3 (l : List ℕ) (x : FF) (c : ℕ) : KK := nat (bas.repr x) (l.idxOf c)

variable (S : Setup KK FF) (kl : ℕ → ℕ → List ℕ) (G : ℕ → ℕ → Lc)
/-- the circuit with bit matrices kl and rows G -/
def circ : Circ FF := let B := fun q i j i' j' => bF (mbL (kl q (256 * i + j)) (256 * i' + j'))
  ⟨fun s r u j => if j < 256 then mgL 16384 (G s r) (256 * u + j) else 0, B 0, B 1, B 2⟩
def table (t : Tbl) (u j : ℕ) : KK := if 64 ≤ u ∧ j < 256 then t (256 * (u - 64) + j) else 0
def pub (t : Tbl) (i : Fin 8) : KK := t (168 + i)
/-- bit y / 256 of word y % 256 of block u -/
def bitAt (t : Tbl) (u y : ℕ) : ZMod 2 := nat (S.bits (t (256 * u + y % 256))) (y / 256)
def evb (z : ℕ → ZMod 2) (l : List ℕ) : ZMod 2 := (l.map z).sum
def BitRow (z : ℕ → ZMod 2) (r : ℕ) : Prop := evb z (kl 0 r) * evb z (kl 1 r) = evb z (kl 2 r)
def Fill.run (f : Fill) (z : ℕ → ZMod 2) : ℕ → ZMod 2 :=
  Files.run (f.bt.getD · 0) (fun _ => true) (fun m z _ => let p := f.rows.getD m (0, 0)
    evb z (kl 0 p.1) * evb z (kl 1 p.1) + evb z ((kl 2 p.1).erase p.2)) (fun y => if y % 256 ∈ f.ins then z y else 0) f.rows.size
end

namespace Plan
variable (P : Plan)
def tm (c : ℕ) : ℕ := P.tms.getD c 0
def step (m : ℕ) : Step := P.steps.getD m (.word 0)
def fill (i : ℕ) : Fill := P.fills.getD i ⟨[], [], [], [], #[], #[], #[]⟩
def mask (m : ℕ) : Option ℕ := P.masks.getD m none
/-- entry e of the point: challenge plus pad -/
def pt (e : ℕ) : Lc := tri (P.pi e) ++ tri (P.ch e)
/-- the column is word j of pad e -/
def pad (c : ℕ) : Option (ℕ × ℕ) := match P.step (P.tm c - 1) with
  | .elt l (.pad e) => if 0 < P.tm c ∧ e < P.n ∧ l = P.pi e ∧ c ∈ l then some (e, l.idxOf c) else none
  | _ => none
/-- the word of the challenge that a word of a pad is added to -/
def ren (c : ℕ) : ℕ := match P.pad c with | some (e, j) => (P.ch e).getD j 0 | none => c
def root : List ℕ := P.st.drop 6
def Free (k : Con) : Prop := ∀ c ∈ k.cols, P.tm c = 0
instance (k) : Decidable (P.Free k) := by unfold Free; infer_instance

noncomputable section
variable (S : Setup KK FF) (kl : ℕ → ℕ → List ℕ) (G : ℕ → ℕ → Lc)
def stepVal (E : Src → Tbl → FF) (wd : ℕ → KK) : Step → Tbl → ℕ → KK
  | .solve k o, t => put3 o (k.lhs t + ev t (k.c.filter (·.1 ∉ o)))
  | .block u i, t => fun c => S.bits.symm fun b => (P.fill i).run kl (bitAt S t u) (256 * b + c % 256)
  | .elt o s, t => put3 o (E s t)
  | .word i, _ => fun _ => wd i
/-- the steps that compute the weights, run on the table w with the point set to q -/
def atPoint (w : Tbl) (q : ℕ → FF) : Tbl :=
  run P.tm (fun m => (P.mask m).isSome) (fun m => P.stepVal S kl (fun _ _ => 0) 0 (P.step m))
    (fun c => match P.pad c with | some (e, j) => nat (bas.repr (q e)) j + w (P.ren c) | none => w c) P.steps.size
/-- the weights of claim i, as the circuit computes them, at the Boolean point b -/
def weights (w : Tbl) (i b : ℕ) : FF :=
  ev (P.atPoint S kl w fun e => if b.testBit e then 1 else 0) (P.weight.ps.getD i ([], [])).1
/-- π, κ°, u°, s° -/
abbrev Draws := (Fin P.n → FF) × (Fin (4 + 8 - 1) → KK) × (Fin 4 → KK) × (Fin 8 → KK)
def point (t : Tbl) (e : ℕ) : FF := ev t (P.pt e)
variable (M : ℕ → FF) (w : Tbl) (D : P.Draws)
def src : Src → Tbl → FF
  | .pad e, _ => nat D.1 e
  | .msg b e, t => (hS P.n 1 (fun _ p => ∑ i ∈ range P.weight.ps.length, ev t (P.weight.ps.getD i ([], [])).2 * P.weights S kl w i p)
      (fun _ => M) (P.point t) e).coeff (if b then 2 else 0)
  | .val, t => ext P.n (P.point t) M 0
/-- The table that the prover writes: the table w, with the draws and all that depends on them. -/
def prog : Tbl := run P.tm (fun _ => true) (fun m => P.stepVal S kl (P.src S kl M w D)
  (fun i => if i < 11 then nat D.2.1 i else if i < 15 then nat D.2.2.1 (i - 11) else nat D.2.2.2 (i - 15)) (P.step m)) w P.steps.size

/-- A valid table: the constraints that read no word which the program writes hold, and the children's claims are true. -/
structure Valid : Prop where
  one : w 168 = 1
  shape : ∀ c, 208 ≤ c % 256 ∨ 3904 ≤ c / 256 → w c = 0
  rows : ∀ kind < 3, ∀ r < 16384, ∀ k ∈ parts (row G kind r), P.Free k → k.Holds w
  bits : ∀ u < 4032, ∀ r < 16384, (∀ q < 3, ∀ y ∈ kl q r, P.tm (256 * u + y % 256) = 0) → BitRow kl (bitAt S w u) r
  claims : ∀ i < P.weight.ps.length,
    ev w (P.claim.ps.getD i ([], [])).1 = ∑ b ∈ range (2 ^ P.n), P.weights S kl w i b * M b
end
end Plan
end NodeHiding.Files
