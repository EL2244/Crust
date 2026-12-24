import VrfRefine.Raw.Statement.Games
import Common.Dist
/-! # Points cut from the answers at their strings

This is oracle cloning (Bellare, Davis and Günther, 2020), where the attacker also sees the bytes that no point reads. -/
noncomputable section
namespace VrfRefine.Raw
open Classical Common Quantum Vrf.Core Vrf.Qrom MeasureTheory
variable {S Q α : Type} {B : S → Type} {R : Q → Type}

/-- Answers with their names, and the first answer under the name x, or d. -/
abbrev Named (R : Q → Type) := List (Σ x, R x)
def pick (x : Q) (d : R x) : Named R → R x
  | [] => d | y :: l => if h : y.1 = x then h ▸ y.2 else pick x d l
/-- Independent draws under the names l. -/
def drawn (ν : (x : Q) → PMF (R x)) (l : List Q) : PMF (Named R) := l.mapM fun x => (ν x).map (Sigma.mk x)
/-- A cell holds some strings and the points that read them. A point's answer is cut from the answers at its cell's strings.
Points that the code never names have no home. -/
structure Cells (B : S → Type) (R : Q → Type) where
  (C : Type) (home : Q → Option C) (strings : C → List S) (points : C → List Q) (cut : (x : Q) → Named B → R x)
namespace Cells
variable (K : Cells B R) (β : (s : S) → PMF (B s))
/-- The answers at a cell's points. -/
def cuts (c : K.C) (l : Named B) : Named R := (K.points c).map fun x => ⟨x, K.cut x l⟩
/-- No string serves twice, and a cell has at most k points. If strings have independent answers of the laws β, the cuts are
independent with the laws ν. -/
structure Sound (ν : (x : Q) → PMF (R x)) (k : ℕ) : Prop where
  (once : ∀ c, (K.strings c).Nodup ∧ (K.points c).Nodup ∧ (K.points c).length ≤ k)
  (apart : ∀ c c' s, s ∈ K.strings c → s ∈ K.strings c' → c = c') (homes : ∀ x c, K.home x = some c ↔ x ∈ K.points c)
  law : ∀ c, (drawn β (K.strings c)).map (K.cuts c) = drawn ν (K.points c)
/-- Private oracles: the answers at a cell's strings given those at its points, and the strings of no cell. -/
abbrev Spare := (K.C × Named R) ⊕ S
abbrev Spare.Ans : K.Spare → Type := Two (fun _ => Named B) B
variable [∀ s, Inhabited (B s)]
/-- **The bridge.** A string of a cell is answered by calling the cell's points and drawing answers that have these cuts. Calls are
counted and time is not. The draw is cheap where a cut is easy to invert, as slices and reductions are. -/
def bridge : Bridge B R where
  σ := Unit; Z := K.Spare; V := Spare.Ans K; start := ()
  ζ | .inl y => given (drawn β (K.strings y.1)) (K.cuts y.1 · = y.2) | .inr s => β s
  read x := K.cut x <$> ((K.home x).elim [] K.strings).mapM fun s => Sigma.mk s <$> call s
  back s t := (·, t) <$> if h : ∃ c, s ∈ K.strings c then do
      let v ← (K.points h.choose).mapM fun x => Sigma.mk x <$> call (R := Two R (Spare.Ans K)) (.inl x)
      pick s default <$> call (R := Two R (Spare.Ans K)) (.inr (.inl (h.choose, v)))
    else call (R := Two R (Spare.Ans K)) (.inr (.inr s))
/-- The table that the function G gives, with `rest` at the points with no home. -/
def table (G : (s : S) → B s) (rest : (x : Q) → R x) (x : Q) : R x := (K.home x).elim (rest x) fun c => K.cut x ((K.strings c).map fun s => ⟨s, G s⟩)
end Cells
/-- Each used point has one string of its own. -/
def single (used : Q → Prop) (string : Q → S) (cut : (x : Q) → B (string x) → R x) [∀ s, Inhabited (B s)] : Cells B R :=
  ⟨{x // used x}, fun x => if h : used x then some ⟨x, h⟩ else none, fun c => [string c], fun c => [c], 
    fun x l => cut x (pick (string x) default l)⟩
/-- p is the mean of f over all functions G with independent values of the laws β. -/
def Mean (β : (s : S) → PMF (B s)) (f : ((s : S) → B s) → ℝ) (p : ℝ) : Prop :=
  letI : ∀ s, MeasurableSpace (B s) := fun _ => ⊤
  let μ := Measure.infinitePi fun s => (β s).toMeasure
  Integrable f μ ∧ ∫ G, f G ∂μ = p
/-- f lies below a function whose mean is at most p. -/
def Under (β : (s : S) → PMF (B s)) (f : ((s : S) → B s) → ℝ) (p : ℝ) : Prop := ∃ f' p', f ≤ f' ∧ Mean β f' p' ∧ p' ≤ p
/-- The program with the values of G at strings. -/
def freeze (G : (s : S) → B s) (p : Prog (S ⊕ Q) (Two B R) α) : Prog Q R α := p.via fun | .inl s => pure (G s) | .inr x => call x

/-- A claim on all sound cells. -/
def AllCells (P : ∀ {S Q : Type} {B : S → Type} {R : Q → Type} [∀ s, Inhabited (B s)],
    Cells B R → ((s : S) → PMF (B s)) → ((x : Q) → PMF (R x)) → ℕ → Prop) : Prop :=
  ∀ (S Q : Type) (B : S → Type) (R : Q → Type) [∀ s, Inhabited (B s)] (K : Cells B R) β ν k, K.Sound β ν k → P K β ν k
/-- **One random oracle on strings is the model's tables,** for programs that call no point without a home. -/
def CellsExact : Prop := AllCells fun {S Q B R} _ K β ν k => let b := K.bridge β
  (∀ (α : Type) (p : Prog (S ⊕ Q) (Two B R) α), Law.Calls (onSide fun x => (K.home x).isNone) p 0 →
    (Env.random β).law (b.real p) = (Env.random ν).law (b.ideal p)) ∧
  ((∀ x, K.home x ≠ none) → b.Exact (.random β) (.random ν)) ∧ b.Still k (k + 1) ∧ (∀ x, NoDraw (b.read x)) ∧
  (∀ r, (∀ c, (K.strings c).length ≤ r) → ∀ x, Law.Plain all (b.read x) r) ∧
  ∀ (m' : S → Bool) (m : Q → Bool), (∀ c, ∀ s ∈ K.strings c, ∀ x ∈ K.points c, m x → m' s) → b.Costs m' m k
/-- **Code at tables.** Let f G be the chance of p when strings have the values G and points those of G's table, whatever fills
the points with no home. Then the mean of f is the chance in the model, and bounds pass too. The same holds beside further oracles
O w, such as ideal ciphers, for w drawn from ω. -/
def AtTables : Prop := AllCells fun {S Q B R} _ K β ν _ => ∀ [∀ s, Countable (B s)], let b := K.bridge β
  (∀ (p : Prog (S ⊕ Q) (Two B R) Prop) (f : ((s : S) → B s) → ℝ), let v G rest := (Env.fixed (K.table G rest)).Pr (freeze G p)
    ((∀ G rest, f G = v G rest) → Mean β f ((Env.random ν).Pr (b.ideal p))) ∧
    ((∀ G rest, f G ≤ v G rest) → Under β f ((Env.random ν).Pr (b.ideal p))) ∧ ∀ G g, (frozen G g).ideal p = freeze G p) ∧
  ∀ (C Ω : Type) (RC : C → Type) (ω : PMF Ω) (O : Ω → (c : C) → RC c)
    (p : Prog ((S ⊕ C) ⊕ Q ⊕ C) (Two (Two B RC) (Two R RC)) Prop) (f : Ω → ((s : S) → B s) → ℝ),
    let v w G rest := (beside (.fixed (K.table G rest)) (.fixed (O w))).Pr (((frozen G (K.table G rest)).beside RC).ideal p)
    let u := (beside (.random ν) (Vrf.Core.table ω O)).Pr ((b.beside RC).ideal p); let F G := ∑' w, (ω w).toReal * f w G
    ((∀ w G rest, f w G = v w G rest) → Mean β F u) ∧ ((∀ w G, 0 ≤ f w G) → (∀ w G rest, f w G ≤ v w G rest) → Under β F u)
/-- **Rejection sampling.** Let the cuts have laws ν within ε of the model's laws ν' at the points that o marks. Let the whole game,
with its judge, make h classical calls of such points, and q queries in d layers with j calls each. Its chance moves by at most
2 h ε + 4 √(j q d ε), and by at most 2 √(W ε) for the work W. -/
def CloseLaws : Prop := AllCells fun {S Q B R} _ K β ν _ => ∀ (ν' : (x : Q) → PMF (R x)) (o : Q → Bool) (ε : ℝ), 0 ≤ ε →
  (∀ x, ¬ o x → ν x = ν' x) → (∀ x, statDist (ν x) (ν' x) ≤ ε) → let b := K.bridge β
  ∀ (p : Prog (S ⊕ Q) (Two B R) Prop) j q d h, Counted all o j q d h (b.ideal p) → ∀ u, (u = (Env.random ν).Pr (b.ideal p) ∨
    Law.Calls (onSide fun x => (K.home x).isNone) p 0 ∧ u = (Env.random β).Pr (b.real p)) → let gap := |u - (Env.random ν').Pr (b.ideal p)|
    gap ≤ 2 * (h * ε + 2 * √(j * q * d * ε)) ∧ gap ≤ 2 * √(work (j * q) d h * ε)
/-- One string for each point is sound if strings differ and each cut has its law. -/
def Singles : Prop := ∀ (S Q : Type) (B : S → Type) (R : Q → Type) [∀ s, Inhabited (B s)] (used : Q → Prop) (string : Q → S)
  (cut : (x : Q) → B (string x) → R x) β ν, (∀ x y, used x → used y → string x = string y → x = y) →
  (∀ x, used x → (β (string x)).map (cut x) = ν x) → (single used string cut).Sound β ν 1 ∧
    ∀ G rest x, (single used string cut).table G rest x = if used x then cut x (G (string x)) else rest x
/-- **Parts of streams.** Distinct places of a uniform stream of letters are uniform. Let each point read letters at places of its
cell's strings, where no place serves twice, through a map that gives its law. Then the cuts have the law that Sound asks for. -/
def Parts : Prop := ∀ (A J : Type) [Fintype A] [Inhabited A] [Fintype J],
  (∀ (I : Type) [Fintype I] (e : I → J), e.Injective → (unif (J → A)).map (· ∘ e) = unif (I → A)) ∧
  ∀ (S Q : Type) (R : Q → Type) (K : Cells (fun _ : S => J → A) R) (I : Q → Type) [∀ x, Fintype (I x)] (place : ∀ x, I x → S × J)
    (m : ∀ x, (I x → A) → R x) (ν : (x : Q) → PMF (R x)) c, (K.strings c).Nodup → (K.points c).Nodup →
    (∀ x ∈ K.points c, (∀ l, K.cut x l = m x fun i => pick (place x i).1 default l (place x i).2) ∧ (∀ i, (place x i).1 ∈ K.strings c) ∧
      (unif _).map (m x) = ν x ∧ ∀ y ∈ K.points c, ∀ i j, place x i = place y j → (⟨x, i⟩ : Σ x, I x) = ⟨y, j⟩) →
    (drawn (fun _ => unif _) (K.strings c)).map (K.cuts c) = drawn ν (K.points c)
end VrfRefine.Raw
