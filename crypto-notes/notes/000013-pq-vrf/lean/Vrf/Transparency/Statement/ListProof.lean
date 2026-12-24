import Vrf.Transparency.Statement.Circuit
import Vrf.Math.Sumcheck
import Vrf.Vole.Statement.Rel
/-! # The list proof (proofs.md, section 1)

The sumcheck as constraints in rounds (`Vrf.Vole.Rel`), with the messages of ref.py, prover.c and rust/src/list in their order.
The step numbers are the page's. -/
noncomputable section
namespace Vrf.Transparency
open Classical Function Finset Vrf.Vole Vrf.Math.Sumcheck

/-- The number of a vertex, with the first variable as the lowest bit. -/
def num {m : ℕ} : (Fin m → Bool) ≃ Fin (2 ^ m) := (Equiv.arrowCongr (.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

namespace Circuit
variable {R J W K : Type} [Fintype W] [Field K] (C : Circuit R J W)
/-- A wire as a sum of wires, with the XOR gates of depth `d` replaced by their operands until none is left. -/
def expand (d : ℕ) (n : W) : W → K :=
  match _h : C.gate n with
  | .xor l => if C.depth n = d then (l.attach.map fun a => expand d a.1).sum else Pi.single n 1
  | _ => Pi.single n 1
termination_by C.rank n
decreasing_by exact C.rank_xor n _ _h _ a.2
/-- Step 1: the weights after the XOR gates of depth `d` have passed theirs on. -/
def pass (d : ℕ) (w : W → K) : W → K := ∑ n, w n • C.expand d n
/-- One XOR gate passes its weight to its operands, as in the code's loop. -/
def give (n : W) (w : W → K) : W → K :=
  match C.gate n with
  | .xor l => update w n 0 + w n • (l.map fun a => (Pi.single a 1 : W → K)).sum
  | _ => w
/-- `pass` is that loop, last gate first, over any list of the XOR gates of depth `d` in the order of the circuit. -/
def PassLoop (K : Type) [Field K] : Prop := ∀ d (xs : List W) (w : W → K),
  (∀ n, n ∈ xs ↔ (∃ l, C.gate n = .xor l) ∧ C.depth n = d) → xs.Pairwise (C.rank · ≤ C.rank ·) →
  xs.foldr C.give w = C.pass d w
/-- The weights of Λ: all but those of the AND gates of depth `d`. -/
def rest (d : ℕ) (w : W → K) : W → K := fun n => if n ∈ C.ands d then 0 else C.pass d w n
/-- The weights that give `w_g·a_g` and `b_g` for the `i`-th AND gate `g` of depth `d`. Beyond the last gate they are zero. -/
def factors (d : ℕ) (w : W → K) (i : ℕ) : (W → K) × (W → K) :=
  match (C.ands d)[i]? with
  | some g => match C.gate g with
    | .and a b => (Pi.single a (C.pass d w g), Pi.single b 1)
    | _ => 0
  | none => 0
/-- What the verifier puts for an input wire at the point `r`. It computes the rows' part itself. -/
def input {ι : Type} [Fintype ι] [DecidableEq ι] (key : J → K) (rows : (ι → Bool) → R → K) (r : ι → K) (n : W) : K :=
  match C.gate n with
  | .row j => mle (fun i => rows i j) r
  | .key j => key j
  | .one => 1
  | _ => 0
/-- n(r): the extension of a wire's column. -/
def ext {ι : Type} [Fintype ι] [DecidableEq ι] (key : J → K) (rows : (ι → Bool) → R → K) (r : ι → K) (n : W) : K :=
  mle (fun i => C.val key (rows i) n) r
end Circuit

/-- The sizes: `2^ν` rows, the outputs, the greatest depth, and the AND gates of each depth. -/
structure Size where
  (ν outs top : ℕ) (gates : ℕ → ℕ)
  /-- Which row stands at a vertex. The code permutes the bits of the row's number. -/
  order : (Fin ν → Bool) ≃ Fin (2 ^ ν)
namespace Size
variable (z : Size)
/-- The variables that number the AND gates of depth `d + 1`. -/
def lg (d : Fin z.top) : ℕ := Nat.clog 2 (z.gates (d + 1))
/-- A step is a message and the challenge after it. `d` stands for depth `d + 1`. -/
inductive Step
  | coord (m : Fin z.ν) | weight (o : Fin z.outs)
  | row (d : Fin z.top) (m : Fin z.ν) | inner (d : Fin z.top) | gate (d : Fin z.top) (k : Fin (z.lg d))
  | ends (d : Fin z.top) | mu (d : Fin z.top)
instance : Fintype z.Step := Fintype.ofEquiv _ (proxy_equiv% z.Step)
/-- The number of elements of K in the message. -/
def Step.size {z : Size} : z.Step → ℕ
  | .coord _ | .weight _ | .mu _ => 0 | .inner _ => 1 | .row .. | .gate .. | .ends _ => 2
def layer (d : Fin z.top) : List z.Step :=
  (List.finRange z.ν).map (.row d) ++ .inner d :: (List.finRange (z.lg d)).map (.gate d) ++ [.ends d, .mu d]
def steps : List z.Step :=
  (List.finRange z.ν).map .coord ++ (List.finRange z.outs).map .weight ++ (List.finRange z.top).reverse.flatMap z.layer
/-- One pad for each element sent. -/
abbrev Pad := Σ t : z.Step, Fin t.size
end Size

/-- A family of statements. A statement fixes the circuit, the rows and the constraints of the key commitments. The key bits are
read off the witness, whose bits are `X`. -/
structure Lists (K X R J W : Type) (z : Size) where
  (St NQ NH : Type) [finQ : Fintype NQ] [finH : Fintype NH]
  (quad : St → NQ → (X → K) → K) (high : St → NH → (X → K) → K)
  key : J → (X → K) → K
  circuit : St → Circuit R J W
  rows : St → Fin (2 ^ z.ν) → Bits R
  top : ∀ s, (circuit s).top = z.top
  outs : ∀ s, (circuit s).out.length = z.outs
  gates : ∀ s d, ((circuit s).ands d).length = z.gates d
attribute [instance] Lists.finQ Lists.finH

/-- What follows from the challenges alone: the point, the weights, the point among the gates, and λ. -/
structure Open (K W : Type) (ν : ℕ) where
  (r : Fin ν → K) (w : W → K) (s : ℕ → K) (lam : K)
/-- What depends on the messages: the claims c and p, the message B, and the requirements so far. -/
structure Hidden (K : Type) where
  (c p b : K) (req : ℕ → K)

namespace Lists
variable {K X R J W : Type} [Field K] [Algebra F2 K] [Fintype W] {z : Size} (L : Lists K X R J W z) (s : L.St)
/-- The row at a vertex, in K. -/
def table (i : Fin z.ν → Bool) (j : R) : K := algebraMap F2 K (L.rows s (z.order i) j)
/-- The point among the gates of depth `d + 1`. -/
def spot (d : Fin z.top) (o : Open K W z.ν) : Fin (z.lg d) → K := fun k => o.s k
def openStep (o : Open K W z.ν) (t : K) : z.Step → Open K W z.ν
  | .coord m | .row _ m => { o with r := update o.r m t }
  | .weight i => { o with w := o.w + Pi.single ((L.circuit s).out[i.val]'(i.2.trans_eq (L.outs s).symm)) t }
  | .inner _ => o
  | .gate _ k => { o with s := update o.s k t }
  | .ends _ => { o with lam := t }
  | .mu d => { o with w := (L.circuit s).rest (d + 1) o.w + ∑ i, eqw (spot d o) i •
      (o.lam • ((L.circuit s).factors (d + 1) o.w (num i)).1 + t • ((L.circuit s).factors (d + 1) o.w (num i)).2) }
/-- Steps 2 to 5, on the message `m` without its pads. -/
def hiddenStep (o : Open K W z.ν) (h : Hidden K) (m : Fin 2 → K) (t : K) : z.Step → Hidden K
  | .coord _ | .weight _ => h
  | .row _ k => { h with c := eqStep (o.r k) h.c (m 0) (m 1) t }
  | .inner _ => { h with c := h.c + m 0, p := m 0 }
  | .gate .. => { h with p := plainStep h.p (m 0) (m 1) t }
  | .ends d => { h with req := update h.req d (m 0 * m 1 + h.p), c := h.c + t * m 0, b := m 1 }
  | .mu _ => { h with c := h.c + t * h.b }
/-- The pads of a step's message. -/
def pads (u : z.Pad → K) (t : z.Step) : Fin 2 → K := fun i => if h : i.val < t.size then u ⟨t, i, h⟩ else 0
/-- After the challenges `l`, the newest first. The oldest comes with the line check and is not used. -/
def opened : List K → Open K W z.ν
  | t :: t' :: l => (z.steps[l.length]?).elim (opened (t' :: l)) (L.openStep s (opened (t' :: l)) t)
  | _ => ⟨0, 0, 0, 0⟩
/-- After the transcript `l`, with pads `u`. Each pair is a challenge and the message sent after it. -/
def hidden (u : z.Pad → K) : List (K × (Fin 2 → K)) → Hidden K
  | x :: y :: l => (z.steps[l.length]?).elim (hidden u (y :: l)) fun t =>
      hiddenStep (L.opened s ((y :: l).map Prod.fst)) (hidden u (y :: l)) (y.2 + pads u t) x.1 t
  | _ => ⟨0, 0, 0, 0⟩
/-- The error of the last claim. -/
def last (key : J → K) (o : Open K W z.ν) (h : Hidden K) : K :=
  h.c + (L.circuit s).pass 0 o.w ⬝ᵥ (L.circuit s).input key (L.table s) o.r
/-- A message has two places, and those that its step does not use are zero. So a proof holds `Step.size` elements a step. -/
def Shaped : List (K × (Fin 2 → K)) → Prop
  | [] => True
  | x :: l => (∀ i : Fin 2, (z.steps[l.length]?).elim 0 (·.size) ≤ i.val → x.2 i = 0) ∧ Shaped l
/-- The requirements: those of the key commitments, `A·B = p′` for each depth, the last claim, and the format. -/
inductive Req | base (k : L.NH) | product (d : Fin z.top) | last | format
instance : Fintype L.Req := Fintype.ofEquiv _ (proxy_equiv% L.Req)

def rel [Fintype K] : Rel K X z.Pad where
  St := L.St
  M0 := Unit
  Ch := K
  Msg := Fin 2 → K
  NQ := L.NQ
  NH := L.Req
  more := z.steps.length
  quad s _ k x := L.quad s k (x ∘ .inl)
  high s _ l k x := match k with
    | .base k => L.high s k (x ∘ .inl)
    | .product d => (L.hidden s (x ∘ .inr) l).req d
    | .last => L.last s (fun j => L.key j (x ∘ .inl)) (L.opened s (l.map Prod.fst)) (L.hidden s (x ∘ .inr) l)
    | .format => if Shaped (z := z) l then 0 else 1

/-! ## The honest prover -/
variable (key : J → K)
/-- `w_g·a_g(y)` and `b_g(y)`, as tables over the bits of `g`. -/
def left (d : Fin z.top) (w : W → K) (y : Fin z.ν → K) (i : Fin (z.lg d) → Bool) : K :=
  ((L.circuit s).factors (d + 1) w (num i)).1 ⬝ᵥ (L.circuit s).ext key (L.table s) y
def right (d : Fin z.top) (w : W → K) (y : Fin z.ν → K) (i : Fin (z.lg d) → Bool) : K :=
  ((L.circuit s).factors (d + 1) w (num i)).2 ⬝ᵥ (L.circuit s).ext key (L.table s) y
/-- `f = Σ_g w_g·a_g·b_g + Λ`. -/
def summand (d : Fin z.top) (w : W → K) (y : Fin z.ν → K) : K :=
  ∑ i, L.left s key d w y i * L.right s key d w y i + (L.circuit s).rest (d + 1) w ⬝ᵥ (L.circuit s).ext key (L.table s) y
def message (o : Open K W z.ν) : z.Step → Fin 2 → K
  | .row d m =>
    let g := poly 2 (round (eqW o.r) (later _ (m + 1)) (L.summand s key d o.w) o.r m); ![g.coeff 1, g.coeff 2]
  | .inner d => ![∑ i, L.left s key d o.w o.r i * L.right s key d o.w o.r i, 0]
  | .gate d k =>
    let g := poly 2 (round oneW (later _ (k + 1))
      (fun y => mle (L.left s key d o.w o.r) y * mle (L.right s key d o.w o.r) y) (spot d o) k); ![g.coeff 0, g.coeff 2]
  | .ends d => ![mle (L.left s key d o.w o.r) (spot d o), mle (L.right s key d o.w o.r) (spot d o)]
  | _ => 0
/-- Each message goes out plus its pads. -/
def say [Fintype K] (w : Bits X) : L.rel.Say := ((), fun u l => (z.steps[l.length - 1]?).elim (0 : Fin 2 → K) fun t =>
  L.message s (fun j => L.key j fun k => algebraMap F2 K (w k)) (L.opened s l) t + pads u t)

/-- The witness opens the key commitments, and the circuit accepts every row under its key. -/
def True (x : X → K) : Prop := (∀ k, L.quad s k x = 0) ∧ (∀ k, L.high s k x = 0) ∧
  ∀ i, (L.circuit s).Accepts (fun j => L.key j x) fun j => algebraMap F2 K (L.rows s i j)

/-! ## Claims -/
variable [Fintype K]
/-- The honest prover meets every requirement, on all pads and challenges. -/
def Complete : Prop := ∀ s (w : Bits X), L.True s (fun k => algebraMap F2 K (w k)) → L.rel.Holds (s, L.say s w) w
/-- Soundness round by round, with two bad values a challenge. A point that fails a constraint of the keys, or under whose key
some row is refused, is doomed from the start, whatever the pads. -/
def Sound : Prop := ∃ D : L.rel.Doom (2 / Fintype.card K), ∀ s c a x, ¬ L.True s (x ∘ .inl) → D.Fails s () c a x
/-- With key bits that are affine in the witness, the sumcheck's requirements have degree 2 in the witness and the pads. -/
def Quadratic : Prop := (∀ j, LineDeg 1 (L.key j)) →
  (∀ s l k, (∀ b, k ≠ .base b) → LineDeg 2 (L.rel.high s () l k)) ∧
  ∀ d ≥ 2, (∀ s k, LineDeg 2 (L.quad s k)) → (∀ s k, LineDeg d (L.high s k)) → L.rel.Graded d
/-- If the constraints of the keys force bits, so do those of the list proof. -/
def Bitwise : Prop :=
  (∀ s x, (∀ k, L.quad s k x = 0) → (∀ k, L.high s k x = 0) → ∀ i, x i ^ 2 = x i) → L.rel.Boolean
end Lists
/-- The number of elements sent, which is that of the pads, and the number of challenges. -/
def Size.Count (z : Size) : Prop := (z.steps.map (·.size)).sum = ∑ d, (2 * z.ν + 2 * z.lg d + 3) ∧
  Fintype.card z.Pad = ∑ d, (2 * z.ν + 2 * z.lg d + 3) ∧ z.steps.length = z.ν + z.outs + ∑ d, (z.ν + z.lg d + 3) ∧
  z.steps.Nodup ∧ ∀ t, t ∈ z.steps
end Vrf.Transparency
