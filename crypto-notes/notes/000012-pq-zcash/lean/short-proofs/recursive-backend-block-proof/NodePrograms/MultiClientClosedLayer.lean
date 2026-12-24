import NodePrograms.ClosedProgramLayer
import NodePrograms.MultiClientAdderGrid
import NodePrograms.TwoLevelSoundness
/-! The program layer with three-operand adders on programs, closed: one level, and two levels.  P x = the program with the statement's table views. -/
namespace NodeLayerPrograms
open SampledLists SampledLists.TerminalLayers SampledLists.BuiltInstances SampledLists.Pt Module Finset Classical
open Leaf hiding ev
open TowerProofs (Q)
/-- each client's rows and calls, and the parity rows -/
def Lay3.Chk {S U : Type} {P : Pg} (L : Lay3 P S U) (B : S → U → Z2) : Prop :=
  (∀ y < sz L.cl, Sat P (L.W B y) RealLg) ∧ ∀ j : Fin L.nl, L.par j + ∑ y ∈ range (sz L.cl), L.W B y (j + 1) = 0
attribute [local irreducible] instFintypeQ
theorem cardQ' : (Fintype.card Q : ℚ) = 2 ^ 128 := by rw [cardQ]; exact Nat.cast_pow 2 128
theorem Pr_mul {K : Type} [Field K] [Fintype K] [Algebra Z2 K] (e : K) (y : e ≠ 0) (d) : UniformProbability.Pr (fun c : K => LinearMap.mulLeft Z2 c e = d) ≤ 1 / Fintype.card K :=
  Pr_one fun _ _ p r => mul_right_cancel₀ y (p.trans r.symm)
variable {F Kp K0 R X U ι : Type} [Field F] [Fintype F] [Field Kp] [Fintype Kp] [Algebra F Kp] [Algebra Z2 Kp]
  [Fintype U] [DecidableEq U] [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] [Field K0] [Algebra F K0] [Fintype K0]
  {s : Sh} {st : Bool} (C : s.Closed st) (S : TS F Kp (Fin s.j) U s.b s.D) (Dom : Finset F) {thr : ℚ → ℕ} (hF : Fintype.card F = 2 ^ s.L)
  (h0 : finrank F K0 = s.t) (hι : Fintype.card ι = s.n) (hD : Dom.card = s.n) (B : FB Kp U) {P : X → Pg}
  {A : List ℚ} (hA : ∀ ε ∈ A, 0 ≤ ε ∧ ε * thr ε / 2 ^ 64 ≤ 1 / 2 ^ 132)
include C hF h0 hι hD hA
theorem three_adder_tree (hg : ∀ z ∈ s.tab (Xi F Kp s.D).card, thr z.1 ≤ z.2) (L : ∀ x, Lay3 (P x) (R × Fin s.b × Fin s.j) U) (Gx)
    (hl : ∀ x, LabS A ((L x).kl.front B Gx (1 / Fintype.card Kp) id)) :
    Gr thr (s.tree K0 ι st S Dom (fun x => (L x).kl.front B Gx (1 / Fintype.card Kp) id) fun x Om => (L x).Chk fun p => B.e.repr (Om p)) :=
  C F Kp K0 R X U ι S Dom Unit (ret ()) (fun _ x => (L x).kl.front B Gx (1 / Fintype.card Kp) id) (fun _ x Om => (L x).Chk fun p => B.e.repr (Om p)) A thr
    hF h0 hι hD hg (.ret fun x Om n => ((L x).kl.three_adder_reduce B Gx _ id (by positivity) (fun _ e d => Pr_map e d) Om).1 fun r =>
      n ⟨fun y e => (L x).sat _ y r e, (L x).parity _ r⟩) ⟨.ret, fun _ => hl⟩ hA
/-- the program layer at two levels: the merge multiplies by om -/
theorem twoLevel_prog {j : JS} (ok : j.ok) (hk : j.kap = s.L * s.D) (hg : ∀ z ∈ s.tab (Xi F Kp s.D).card ++ j.tab, thr z.1 ≤ z.2) {I U' : Type} [Fintype I]
    [Fintype U'] [DecidableEq U'] {Gn : Q → I → Q} {pt} (hG : ∀ g ≠ 0, #{y | Gn y ⬝ᵥ g = 0} < j.k) (hp : Function.Injective pt) (wd : I → Fm Q (R × Fin s.b × Fin s.j) U) (B' : FB Q U')
    (L : ∀ x, Lay3 (P x) (Grid j.ar × I) U') (Gx) (hl : ∀ x, LabS A ((L x).kl.front B' Gx (1 / Fintype.card Q) (LinearMap.mulLeft Z2))) :
    Gr thr ((j.pre fun x => (L x).kl.front B' Gx (1 / Fintype.card Q) (LinearMap.mulLeft Z2)).bind fun o => s.tree K0 ι st S Dom
      (fun _ : Unit => j.mid Gn pt B wd o) fun _ => j.Wit Gn pt B wd (fun x f => (L x).Chk fun p => B'.e.repr (f p)) o) :=
  twoLevel_top ok C hk S Dom hF h0 hι hD cardQ' hg (fun g e => by convert hG g e) hp B wd (fun x f n => ((L x).kl.three_adder_reduce B' Gx _ _ (one_div_nonneg.2 (Nat.cast_nonneg _))
    Pr_mul f).1 fun r => n ⟨fun y e => (L x).sat _ y r e, (L x).parity _ r⟩) hl hA
end NodeLayerPrograms
#print axioms NodeLayerPrograms.three_adder_tree
#print axioms NodeLayerPrograms.twoLevel_prog
