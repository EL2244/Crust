import Vrf.Hash.OneInput.Statement.Scheme
/-! # The owners, and the simulator of the ideal game

A proof opens its own input. Two proofs on different messages open their slot. The simulator draws all honest values first.
It programs a point once the values inside it are exposed, and it redraws the digests that repeat the proved digits. It
draws whole tables, so the oracle's domain is finite, as that of SHA-256 is. -/
noncomputable section
namespace Vrf.Hash.OneInput
open Classical Common Vrf.Core
variable {Msg X : Type} (s : Shape Msg) (e : s.Pt ↪ X) {n : ℕ}
/-- An owner and one of its slots. -/
abbrev Cell (n : ℕ) := Fin n × s.Slot
abbrev History (n : ℕ) := List ((scheme s e).Act n × Bool)
variable {s e}
def Proved (l : History s e n) (k : Cell s n) (m : Msg) : Prop := (.prove k.1 (k.2, m) (), true) ∈ l
def Corrupt (l : History s e n) (u : Fin n) : Prop := (.corrupt u, true) ∈ l
/-- The slot keeps no secret. -/
def Void (l : History s e n) (k : Cell s n) : Prop := Corrupt l k.1 ∨ ∃ m m', m ≠ m' ∧ Proved l k m ∧ Proved l k m'
variable (s e)
/-- n owners, with salts drawn from χ and uniform seeds. -/
@[reducible] def system (χ : PMF (Fin n → Half)) (corrupt : Bool) : System X fun _ => Node :=
  { (scheme s e).system ((scheme s e).lasting n corrupt) with
    start := sample χ >>= fun salt => (fun k => (fun u => (k u).1, fun u => ((k u).2, (k u).2))) <$> each n fun u => keygen s e (salt u)
    opens l a := Proved l (a.1, a.2.1) a.2.2 ∨ Void l (a.1, a.2.1) }

/-- The honest values of a slot. -/
inductive Part | seed | rand | chain (i : Fin s.v) (j : Fin (s.top + 1)) | leaf | digest (m : Msg) (t : Fin s.tries)
instance [Fintype Msg] : Fintype (Part s) := .ofEquiv _ (proxy_equiv% (Part s))
instance : Nonempty {a : Half // a ≠ 0} := ⟨1, by decide⟩
/-- The table G for all other points, the seeds, the honest values, and a shift for each digest. -/
abbrev Draw (X : Type) (n : ℕ) :=
  (X → Node) × (Fin n → Node) × (Cell s n × Part s → Node) × (Cell s n × Msg × Fin s.tries → {a : Half // a ≠ 0})
variable {s}
namespace Draw
variable (w : Draw s X n) (salt : Fin n → Half) (k : Cell s n)
def val (p : Part s) : Node := w.2.2.1 (k, p)
def r : Str s.n := cut s.n (w.val k .rand) s.short
def leaf (u : Fin n) (c : ℕ) : Node := w.val (u, .ofNat _ c) .leaf
def pk (u : Fin n) : Key := Fin.append (salt u) (node (M := Id) (par s (M := Id) (w.1 ∘ e)) (w.leaf u) s.h 0)
def choice (m : Msg) : Option (ℕ × s.Digits) := choose s (M := Id) (fun t => w.val k (.digest m t)) m
/-- The point whose hash is the value. -/
def point : Part s → s.Pt
  | .seed => .slot (w.2.1 k.1) (ix k.2)
  | .rand => .rand (w.val k .seed)
  | .chain i j => j.cases (.start (w.val k .seed) (ix i)) fun j =>
      .step (salt k.1) (ix (32 * k.2 + i)) (.ofNat _ j) (w.val k (.chain i j.castSucc))
  | .leaf => .leaf (salt k.1) (ix k.2) (w.r k) fun i => w.val k (.chain i (.last _))
  | .digest m t => .digest (w.pk e salt k.1) (ix k.2) (w.r k) m (ix t)
/-- The point of an output. If the search gives up, this is a point that no verifier hashes. -/
def tip (m : Msg) : s.Pt := let z := (w.choice k m).getD (s.tries, 0)
  .output (w.pk e salt k.1) (ix k.2) (ix (if s.counter then z.1 else 0)) (w.r k) (fun i => w.val k (.chain i (z.2 i))) m
variable {e} (l : History s e n)
/-- The point is programmed after the acts l. -/
def Shown : Part s → Prop
  | .seed | .rand => Corrupt l k.1
  | .chain i j => Corrupt l k.1 ∨ j ≠ 0 ∧ (Void l k ∨ ∃ m, Proved l k m ∧ ∃ z ∈ w.choice k m, z.2 i < j)
  | .leaf | .digest .. => Void l k ∨ ∃ m, Proved l k m
/-- The digest of another input repeats the digits of the one proved input. -/
def Marked (m : Msg) (t : Fin s.tries) : Prop := ¬ Void l k ∧
  ∃ m₀ ≠ m, Proved l k m₀ ∧ ∃ z ∈ w.choice k m₀, s.read (cut 16 (w.val k (.digest m t))) = z.2
/-- The answer at a programmed point. A shift of the first 16 bytes redraws a marked digest. -/
def seen : Part s → Node
  | .digest m t => if w.Marked k l m t then w.val k (.digest m t) + Fin.append (w.2.2.2 (k, m, t)).1 (0 : Half)
      else w.val k (.digest m t)
  | p => w.val k p
variable (e)
def answer (corrupt : Bool) : (a : (scheme s e).Act n) → (scheme s e).Ans a
  | .prove u (c, m) _ => ((w.choice (u, c) m).map fun z => (w.r (u, c), fun i => w.val (u, c) (.chain i (z.2 i)),
      siblings (M := Id) (par s (M := Id) (w.1 ∘ e)) (w.leaf u) s.h c), ())
  | .corrupt u => if corrupt then some (w.2.1 u) else none
end Draw

variable (s) [Fintype X] [Fintype Msg] (χ : PMF (Fin n → Half)) (corrupt : Bool)
/-- **The simulator.** It reads the table of outputs at the point of an open input alone, and reports no gap in it. -/
def sim : (system s e χ corrupt).Sim where
  τ := (Fin n → Half) × Draw s X n × History s e n
  Z := Empty
  V := Nothing
  ν _ := pure ()
  start := do let salt ← sample χ; let w ← sample (unif (Draw s X n)); pure (w.pk e salt, salt, w, [])
  oracle := fun x (salt, w, l) => (·, salt, w, l) <$>
    if h : ∃ a, (system s e χ corrupt).opens l a ∧ e (w.tip e salt (a.1, a.2.1) a.2.2) = x then
      .ask (.inr h.choose) fun y => .ret (y.getD 0)
    else pure (if h : ∃ a : Cell s n × Part s, w.Shown a.1 l a.2 ∧ e (w.point e salt a.1 a.2) = x then
      w.seen h.choose.1 l h.choose.2 else w.1 x)
  defined _ _ := pure true
  agrees a t := pure ((system s e χ corrupt).done a (t.2.1.answer e corrupt a), t)
  act a b t := pure (t.2.1.answer e corrupt a, t.1, t.2.1, (a, b) :: t.2.2)
  keeps _ _ := rfl
end Vrf.Hash.OneInput
