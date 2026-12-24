import NoAdvice.Method.FastTime
import NoAdvice.Tools.Copy
import NoAdvice.Tools.Runs

/-! # The reduction for the quadratic generator is an algorithm

The reduction uses an opening, two copies and a sharing. Its tables are sums and products of theirs, and of the
coefficients of a program. This file checks, table by table, that they are computed. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical
open Quad hiding Item

instance debtCodes {X W Cm Jx : Type} [Fintype X] [DecidableEq X] [Coded W] [Fintype W] [Coded Cm] [Fintype Cm]
    [Coded Jx] [Fintype Jx] (w : Windows X W Cm Jx) (ο : Open X (Quad.Cell W Cm Jx) (Wire W Cm Jx)) [Coded ο.Comp] :
    (w.debts.pairs ο).IsCoded := {}

/-- The index sets of the four tools have codes. -/
class SettingCodes {X W Cm Jx : Type} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Cm] [Fintype Jx]
    (T : Setting X W Cm Jx) : Type where
  [c₁ : Coded T.opening.L] [c₂ : ∀ κ, Coded (T.opening.Post κ)] [c₃ : Coded T.opening.Comp]
  [c₄ : Coded T.norm.L] [c₅ : ∀ d, Coded (T.norm.Post d)] [c₆ : Coded T.norm.Comp]
  [c₇ : Coded T.copy.L] [c₈ : ∀ o, Coded (T.copy.Post o)] [c₉ : Coded T.copy.Comp]
  [letters : Coded T.share.L] [products : Coded T.share.J]

/-- So do their keys. -/
class PrintCodes {X W Cm Jx : Type} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Cm] [Fintype Jx]
    {T : Setting X W Cm Jx} (m : Quad.Print T 0 1) : Type where
  [k₁ : ∀ κ, Coded (m.ν.Key κ)] [k₂ : ∀ d, Coded (m.μ.Key d)] [k₃ : Coded m.σ.Ω] [k₄ : ∀ o, Coded (m.χ.Key o)]

open SettingCodes PrintCodes in
attribute [instance_reducible, instance] c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ SettingCodes.letters products k₁ k₂ k₃ k₄

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X W Cm Jx : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (Cm a)]
  [∀ a, Fintype (Cm a)] [∀ a, Coded (Jx a)] [∀ a, Fintype (Jx a)] {T : ∀ a, Setting (X a) (W a) (Cm a) (Jx a)}
  [∀ a, SettingCodes (T a)]

omit [∀ a, Fintype (W a)] [∀ a, Fintype (Cm a)] [∀ a, Fintype (Jx a)] in
@[ptime] theorem ptime_wireMask {x : ∀ a, Wire (W a) (Cm a) (Jx a)} {i : α → Fin 2} {j : ∀ a, Cm a} (hx : PTime e x)
    (hi : PTime e i) (hj : PTime e j) : PTime e fun a => mask (x a) (i a) (j a) :=
  PTime.congr (f := fun a => (x a).elim (fun u => .inl (u, i a, j a)) fun g => .inr (g, i a, j a)) (by ptime)
    fun a => by cases x a <;> rfl

@[ptime] theorem ptime_otherSide {i : α → Fin 2} (hi : PTime e i) : PTime e fun a => (i a).rev :=
  .app (fun _ => Fin.rev) i (.const _) hi

/-- The aggregates of a board are listed, and the aggregate and the window of each post are computed. -/
structure UBoard (e : α → Unif.Tree) {I : α → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)] (b : ∀ a, Board (X a) (I a))
    [∀ a, Coded (b a).L] [∀ a o, Coded ((b a).Post o)] : Prop where
  owners : Unif.Listed e I
  letters : Unif.Listed e fun a => (b a).L
  letter : PTime (ext e I) fun o => (b o.1).letter o.2
  win : PTime (ext e I) fun o => (b o.1).win o.2

section Board
variable {I : α → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)] {b : ∀ a, Board (X a) (I a)} [∀ a, Coded (b a).L]
  [∀ a o, Coded ((b a).Post o)]
omit [∀ a, DecidableEq (X a)]

theorem UBoard.pull (h : UBoard e b) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UBoard e' fun a => b (φ a) :=
  ⟨h.owners.pull φ hφ, h.letters.pull φ hφ, h.letter.pull _ (hφ.ext_map I), h.win.pull _ (hφ.ext_map I)⟩

@[ptime] theorem UBoard.total {po : ∀ a, (b a).Posts} (h : UBoard e b) (hZ : Unif.Listed e fun a => X a → F2)
    (hpo : PTime e po) : PTime e fun a => (b a).total (po a) := by
  obtain ⟨_, _, letter, -⟩ := h
  have := letter.listed
  unfold Board.total
  ptime
end Board

/-- The windows of the reduction are computed, and so are generators of the spaces from which it draws. -/
structure USetting (e : α → Unif.Tree) (T : ∀ a, Setting (X a) (W a) (Cm a) (Jx a)) [∀ a, SettingCodes (T a)] :
    Prop where
  points : Unif.Listed e fun a => X a → F2
  bits : Unif.Listed e W
  gates : Unif.Listed e Jx
  openComp : Unif.Listed e fun a => (T a).opening.Comp
  letters : Unif.Listed e fun a => (T a).share.L
  cell : PTime e fun a => (T a).w.cell
  org : PTime e fun a => (T a).share.org
  side : PTime e fun a => (T a).share.side
  normComp : PTime e fun a j => (T a).normComp j
  copyComp : PTime e fun a j => (T a).copyComp j
  opening : UBoard e fun a => (T a).opening.toBoard
  norm : UBoard e fun a => (T a).norm.toBoard
  copy : UBoard e fun a => (T a).copy.toBoard
  normPosts : UPosts e fun a => (T a).norm
  copyPosts : UPosts e fun a => (T a).copy
  words : Coins e fun a => (T a).U × ∀ l, (T a).Ξ l

theorem USetting.pull (h : USetting e T) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : USetting e' fun a => T (φ a) :=
  ⟨h.points.pull φ hφ, h.bits.pull φ hφ, h.gates.pull φ hφ, h.openComp.pull φ hφ, h.letters.pull φ hφ, h.cell.pull φ hφ,
    h.org.pull φ hφ, h.side.pull φ hφ, h.normComp.pull φ hφ, h.copyComp.pull φ hφ, h.opening.pull φ hφ,
    h.norm.pull φ hφ, h.copy.pull φ hφ, h.normPosts.pull φ hφ, h.copyPosts.pull φ hφ, h.words.pull φ hφ⟩

theorem USetting.item (h : USetting e T) : PTime e fun a => (T a).w.item := by
  have := h.bits
  have := h.normComp.listed
  have := h.cell
  show PTime e fun a i => (T a).w.cell (some (.inl i))
  ptime

theorem USetting.listed (h : USetting e T) : (Unif.Listed e fun a => ((T a).w.debts.pairs (T a).opening).O) ∧
    (Unif.Listed e fun a => ((T a).w.debts.pairs (T a).opening).A) ∧
    (Unif.Listed e fun a => ((T a).w.debts.pairs (T a).opening).B) ∧ Unif.Listed e fun a => (T a).w.inputs.A := by
  have := h.bits
  have := h.gates
  have := h.normComp.listed
  have debts : Unif.Listed e fun a => Quad.Cell (W a) (Cm a) (Jx a) × Wire (W a) (Cm a) (Jx a) := by ptime
  exact ⟨debts, debts.prod (h.normComp.listed.prod h.openComp), debts.prod h.openComp,
    (h.bits.prod h.bits).prod h.normComp.listed⟩

@[ptime] theorem USetting.letter {v : ∀ a, (T a).View} (h : USetting e T) (hv : PTime e v) :
    PTime e fun a => Setting.letter (v a) :=
  have := h.opening.owners
  (h.opening.total h.points (by ptime)).sumElimTable ((h.norm.total h.points hv.snd.snd).sumElimTable
    (hv.fst.fst.sumElimTable (h.copy.total h.points hv.fst.snd)))

@[ptime] theorem USetting.output {b : α → F2} {u : ∀ a, Table (X a)} {ξ : ∀ a, (T a).Letter → Table (X a)}
    {v : ∀ a, (T a).View} (h : USetting e T) (hb : PTime e b) (hu : PTime e u) (hξ : PTime e ξ) (hv : PTime e v) :
    PTime e fun a => Setting.output (b a) (u a) (ξ a) (v a) := by
  have := h.points
  have := h.bits
  have := h.gates
  have := h.normComp.listed
  have := hξ.listed
  unfold Setting.output Setting.factor plane
  ptime

@[ptime] theorem ptime_form {p : ∀ a, Wire (W a) (Cm a) (Jx a) → Cm a → Fin 2 → Table (X a)}
    {κ : ∀ a, Coef (X a) (W a) (Cm a) (Jx a)} {ct : ∀ a, Quad.Item (W a) (Cm a) → F2 × F2 → Table (X a)}
    (hZ : Unif.Listed e fun a => X a → F2) (hW : Unif.Listed e W) (hCm : Unif.Listed e Cm) (hJx : Unif.Listed e Jx)
    (hp : PTime e p) (hκ : PTime e κ) (hct : PTime e ct) : PTime e fun a => form (p a) (κ a) (ct a) :=
  PTime.congr
    (f := fun a (o : Quad.Cell (W a) (Cm a) (Jx a)) => o.elim (0 : Form (X a) (Wire (W a) (Cm a) (Jx a))) fun o =>
      o.elim (fun i => (κ a).2 i + ∑ b, ct a i b • (pairForm (Gate (W a) (Cm a) (Jx a)) i.1 b : Form (X a) _))
        fun g => p a (.inr g.1) g.2.2 g.2.1 • (κ a).1 g.1 g.2.1)
    (by ptime) fun _ => funext fun | none => rfl | some (.inl _) => rfl | some (.inr _) => rfl

/-- The four tools, the order of the gates, and the place of the hidden bit are computed. -/
structure UPrint (e : α → Unif.Tree) (m : ∀ a, Quad.Print (T a) 0 1) [∀ a, PrintCodes (m a)] : Prop where
  setting : USetting e T
  ν : UOpen e fun a => (m a).ν
  μ : UCopy e fun a => (m a).μ
  σ : UShare e fun a => (m a).σ
  χ : UCopy e fun a => (m a).χ
  rank : PTime e fun a => (m a).rank
  v₀ : PTime e fun a => (m a).v₀
  j₀ : PTime e fun a => (m a).j₀

/-- Puts the parts of `h : UPrint e m` into the context. -/
macro "unpack_print " h:term : tactic => `(tactic| (
  have ⟨setting, _, _, _, _, _, _, _⟩ := $h
  have ⟨_, _, _, _, _, _, org, _, norm, copy, _, _, _, _, _, _⟩ := setting
  have ⟨_, _, _, _⟩ := setting.listed
  have := org.listed
  have := norm.listed
  have := norm.unlam
  have := copy.unlam))

namespace UPrint
variable {m : ∀ a, Quad.Print (T a) 0 1} [∀ a, PrintCodes (m a)] {q : ∀ a, (m a).Coins}
  {z : ∀ a, Input (X a) (W a) (Cm a) (Jx a)} {val : ∀ a, Wire (W a) (Cm a) (Jx a) → Table (X a)}
  {f : ∀ a, Quad.Cell (W a) (Cm a) (Jx a) → Form (X a) (Wire (W a) (Cm a) (Jx a))}

theorem pull (h : UPrint e m) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UPrint e' fun a => m (φ a) :=
  ⟨h.setting.pull φ hφ, h.ν.pull φ hφ, h.μ.pull φ hφ, h.σ.pull φ hφ, h.χ.pull φ hφ, h.rank.pull φ hφ, h.v₀.pull φ hφ,
    h.j₀.pull φ hφ⟩

@[ptime] theorem wireTable {k : ∀ a d, (m a).μ.Key d} (h : UPrint e m) (hk : PTime e k) :
    PTime e fun a => (m a).wireTable (k a) := by
  unpack_print h
  have owed : PDec (ext e fun a => Quad.Cell (W a) (Cm a) (Jx a) × Wire (W a) (Cm a) (Jx a))
      fun d => Windows.Owed d.2 :=
    PDec.congr (p := fun d => (d.2.1 = none ∧ ∃ u, d.2.2 = .inl u) ∨ ∃ o, d.2.1 = some o ∧ Windows.Owes o d.2.2)
      (by ptime) fun ⟨_, o, _⟩ => by cases o <;> simp [Windows.Owed, -Sum.exists, -Prod.exists]
  unfold Quad.Print.wireTable Copy.Maps.merged Windows.owedWire
  ptime

@[ptime] theorem itemTable {k : ∀ a o, (m a).χ.Key o} (h : UPrint e m) (hk : PTime e k) :
    PTime e fun a => (m a).itemTable (k a) := by
  unpack_print h
  unfold Quad.Print.itemTable Copy.Maps.merged Setting.target
  ptime

@[ptime] theorem inputData {k : ∀ a d, (m a).μ.Key d} (h : UPrint e m) (hk : PTime e k) :
    PTime e fun a => (m a).inputData (k a) := by
  unpack_print h
  unfold Quad.Print.inputData
  ptime

@[ptime] theorem sidePosts {k : ∀ a o, (m a).χ.Key o} {U : ∀ a, (T a).share.J → Fin 2 → Table (X a)} (h : UPrint e m)
    (hk : PTime e k) (hU : PTime e U) : PTime e fun a => (m a).sidePosts (k a) (U a) := by
  unpack_print h
  unfold Quad.Print.sidePosts
  ptime

@[ptime] theorem debtData {k : ∀ a κ, (m a).ν.Key κ} (h : UPrint e m) (hf : PTime e f) (hk : PTime e k) :
    PTime e fun a => (m a).debtData (f a) (k a) := by
  unpack_print h
  have idle : PDec (ext e fun a => Quad.Cell (W a) (Cm a) (Jx a) × Wire (W a) (Cm a) (Jx a))
    fun d => Idle (m d.1).rank d.2 := by unfold Idle; ptime
  unfold Quad.Print.debtData Debts.data known
  dsimp only
  ptime

@[ptime] theorem masked {k : ∀ a, (m a).Keys} (h : UPrint e m) (hval : PTime e val) (hf : PTime e f) (hk : PTime e k) :
    PTime e fun a => (m a).masked (val a) (f a) (k a) := by
  unpack_print h
  unfold Quad.Print.masked
  simp only [Form.eval_apply]
  ptime

@[ptime] theorem forms (h : UPrint e m) (hq : PTime e q) (hz : PTime e z) :
    PTime e fun a => (m a).forms (q a) (z a) := by
  unpack_print h
  unfold Quad.Print.forms
  ptime

@[ptime] theorem prods (h : UPrint e m) (hq : PTime e q) : PTime e fun a => (m a).prods (q a) :=
  h.σ.prod hq.fst.fst (h.inputData hq.snd.snd)

@[ptime] theorem view (h : UPrint e m) (hval : PTime e val) (hq : PTime e q) (hz : PTime e z) :
    PTime e fun a => (m a).view (val a) (q a) (z a) :=
  ((h.σ.pub hq.fst.fst (h.inputData hq.snd.snd)).pair (h.sidePosts hq.fst.snd (h.prods hq))).pair
    (h.masked hval (h.forms hq hz) hq.snd)

/-- The table that the reduction hands to the distinguisher is computed from the coins and from what a run shows. -/
@[ptime] theorem table {b : α → F2} {u : ∀ a, Table (X a)} {ξ : ∀ a, (T a).Letter → Table (X a)} (h : UPrint e m)
    (hb : PTime e b) (hu : PTime e u) (hξ : PTime e ξ) (hq : PTime e q) (hz : PTime e z) :
    PTime e fun a => (m a).table (b a) (u a) (ξ a) (q a) (z a) := by
  unpack_print h
  have := hξ.listed
  unfold Quad.Print.table Quad.Print.knownTerms Quad.Print.maskSum
  ptime

end UPrint
end NoAdvice
