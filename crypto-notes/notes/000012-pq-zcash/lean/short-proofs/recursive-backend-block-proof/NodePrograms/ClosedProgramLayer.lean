import NodePrograms.SingleClientGrid
import NodePrograms.SealSuffixRows
import TerminalLayersClosed
/-! Soundness of the program layer for a given layout; true calls as a function; places for the words of the calls. -/
namespace NodeLayerPrograms
open SampledLists SampledLists.TerminalLayers SampledLists.BuiltInstances SampledLists.Pt Module Leaf RowChecker CompiledCircuits Circ
open TowerProofs (Q)
theorem cardQ : Fintype.card Q = 2 ^ 128 := (Fintype.ofEquiv_card _).trans (Fintype.card_fin _)
section
variable {F Kp K0 R X U ι : Type} [Field F] [Fintype F] [Field Kp] [Fintype Kp] [Algebra F Kp] [Algebra Z2 Kp]
  [Fintype U] [DecidableEq U] [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] [Field K0] [Algebra F K0] [Fintype K0]
/-- t moves make V accept while no words with the program's rows, true calls and V's public words are extracted: ≤ t 2^-132 -/
theorem K_prog {s : Sh} {st : Bool} (C : s.Closed st) (S : TS F Kp (Fin s.j) U s.b s.D) (Dom : Finset F) {thr : ℚ → ℕ} (hF : Fintype.card F = 2 ^ s.L)
    (h0 : finrank F K0 = s.t) (hι : Fintype.card ι = s.n) (hD : Dom.card = s.n) (hg : ∀ z ∈ s.tab (Xi F Kp s.D).card, thr z.1 ≤ z.2) (B : FB Kp U)
    {P : Pg} (L : X → Lay P (R × Fin s.b × Fin s.j) U) (Gx) {A : List ℚ} (hA : ∀ ε ∈ A, 0 ≤ ε ∧ ε * thr ε / 2 ^ 64 ≤ 1 / 2 ^ 132)
    (hl : ∀ x, LabS A ((L x).kl.front B Gx)) {Nn t' m v} (W : Rd True (s.tree K0 ι st S Dom (fun x => (L x).kl.front B Gx) fun x Om =>
      Sat P ((L x).W fun p => B.e.repr (Om p)) RealLg) t') (hv : SRVal id [grindT Nn True thr t'] m v) : v ≤ m * (1 / 2 ^ 132) :=
  Gr.sr W hv <| C F Kp K0 R X U ι S Dom Unit (ret ()) (fun _ x => (L x).kl.front B Gx) (fun _ x Om => Sat P ((L x).W fun p => B.e.repr (Om p)) RealLg) A thr hF h0 hι hD hg (.ret fun x Om n => ((L x).kl.descent_rbr_sound B Gx Om).1 fun r => n ((L x).sat _ r)) ⟨.ret, fun _ => hl⟩ hA
end
def realC : Cf := fun t lf k p q => (Leaf.cmp t (lf.toNat % 2 ^ 32) (lf.toNat / 2 ^ 32) k (p.l ++ q.l), Cell.cmpHi t (lf.toNat % 2 ^ 32) (lf.toNat / 2 ^ 32) k (p.l ++ q.l))
theorem real_fun (t lf k p q lo hi) (h : RealLg t lf k p q lo hi) : realC t lf k p q = (lo, hi) := Prod.ext h.1.symm h.2.symm
/-- If the words of the calls are distinct, some map sends each to its call and its place in that call. This is one ingredient of a layout; K_prog takes the layout itself as a hypothesis. -/
theorem pos_ex (P : Pg) (h : ∀ n < P.ca.size, ∀ g < 10, ∀ n' < P.ca.size, ∀ g' < 10, cw P n g = cw P n' g' → (n, g) = (n', g')) :
    ∃ pos : ℕ → ℕ × ℕ, ∀ n < P.ca.size, ∀ g < 10, pos (cw P n g) = (n, g) := by
  classical
  refine ⟨fun w => if e : ∃ p : ℕ × ℕ, p.1 < P.ca.size ∧ p.2 < 10 ∧ cw P p.1 p.2 = w then e.choose else 0, fun n a g b => ?_⟩
  have e : ∃ p : ℕ × ℕ, p.1 < P.ca.size ∧ p.2 < 10 ∧ cw P p.1 p.2 = cw P n g := ⟨(n, g), a, b, rfl⟩
  exact (dite_eq_left e).trans (h _ e.choose_spec.1 _ e.choose_spec.2.1 _ a _ b e.choose_spec.2.2)
end NodeLayerPrograms
#print axioms NodeLayerPrograms.K_prog
