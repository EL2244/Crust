import Proofs.HistoryInterface
import Proofs.AuthsObject
import LedgerSpec.Statement
/-! What a stamp of a derivation gives. -/
namespace PrimeDesign
variable (c : Cfg) (Hi : Hist) (E : Env) (C : Ev → Prop) (B : List Blk) (At : W → Nat → Nat → Prop)
/-- The calls of the step that seeds a note. -/
structure Sec (o : Note) (ak nk cm mk : W) : Prop where
  v : o.v ≤ MAX
  pk : Hs E C .pk [ak, nk] o.pk
  hcm : Ok E C o.cm cm
  hmk : Ok E C (mkey o nk cm) mk
/-- nf_f is not filed in epoch f, for es ≤ f < en. -/
def Clear (mk : W) (es en : Nat) : Prop := ∀ f, es ≤ f → f < en → ∃ x, Ok E C (nf mk f) x ∧ ∀ t, c.ep t = f → ¬ Filed B t x
/-- A spend line has a filing in a block below l and is clear up to its epoch. -/
def Src (y : Line) (l : Nat) : Prop := y.e < c.emax ∧ ∃ cm mk, Sec E C y.o y.au y.nk cm mk ∧
  (∃ t, t < l ∧ c.ep t = y.e0 ∧ Filed B t cm) ∧ Clear c E C B mk y.e0 y.e
/-- What a covered bundle b, mined at ht under an anchor fixed by the first l blocks, opens to. -/
def Paged (b : Body) (ht l : Nat) : Prop := ∃ g : Page, g.ht = ht ∧ g.b = b ∧ Ok E C (g.ok c) () ∧ (∀ y ∈ g.lines, y.spend → Src c E C B y l) ∧
  ∃ m, Ok E C b.eff.m m ∧ Covered E C m ((true, b.eff.fcw) :: b.eff.rks.map (false, ·))
def StepOK : Prop := ∀ (E : Env) (C : Ev → Prop) B At Inv, Good E C → Laws c Hi E C B At Inv → ∀ (D : Dag Hi) obs, Ok E C (eval c D) obs →
  ∀ a Y ws w (b : Body) ht l e, .stamp a Y ∈ obs → Ok E C (name c .wd ws) Y → w ∈ ws → Ok E C (b.word c e) w → At a l e → l ≤ ht → e < 2 ^ 32 → e ≤ c.ep ht → c.ep ht ≤ e + 1 →
    b.pairs.length = b.eff.rks.length → b.fee ≤ MAX → Paged c E C B b ht l
variable {c E C}
theorem max_lt : MAX < 2 ^ 51 := by decide
theorem cm_inj (G : Good E C) {o o' : Note} {w : W} (h1 : o.v ≤ MAX) (h2 : o'.v ≤ MAX) (h3 : Ok E C o.cm w) (h4 : Ok E C o'.cm w) : o = o' := by
  have e := (G.hs (ok_h.mp h3) (ok_h.mp h4)).2
  have := max_lt
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  have e3 := num_inj (by omega) (by omega) e3
  cases o; cases o'; simp_all
/-- cm fixes the secret. -/
theorem Sec.inj (G : Good E C) {o o' : Note} {ak nk ak' nk' cm mk mk' : W} (h1 : Sec E C o ak nk cm mk) (h2 : Sec E C o' ak' nk' cm mk') :
    o = o' ∧ ak = ak' ∧ nk = nk' ∧ mk = mk' := by
  cases cm_inj G h1.v h2.v h1.hcm h2.hcm
  cases (G.hs h1.pk h2.pk).2
  exact ⟨rfl, rfl, rfl, h1.hmk.fn h2.hmk⟩
theorem Sec.master {o : Note} {ak nk cm mk : W} (h1 : Sec E C o ak nk cm mk) : Ok E C (master o ak nk) mk := by
  simp only [PrimeDesign.master, ok_bind, ok_need, ok_h]
  exact ⟨_, h1.pk, (), rfl, _, h1.hcm, h1.hmk⟩
end PrimeDesign
