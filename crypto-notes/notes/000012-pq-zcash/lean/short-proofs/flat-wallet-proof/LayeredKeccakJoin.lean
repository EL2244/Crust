import LayeredFrontEnd
import AbstractFrontBackEnd

/-! The layered front end joined to the back end of `AbstractFrontBackEnd` (its data is the structure `KD`), from the oracle to the queries. -/
open Polynomial Finset
namespace SampledLists.MaskedFront
open Pt Module PinProtocolCounts Fold
open UniformProbability (Pr Pr_false)
variable {F0 F ι R J K Im Ω X Qs U W Wr Tm : Type} [Field F0] [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]
  [Fintype R] [Fintype J] [DecidableEq J] [Field K] [Algebra F K] [Fintype K] [Fintype Im] [DecidableEq Im]
  [Fintype Ω] [Fintype Qs] [Algebra F0 F] [Algebra F0 K] [IsScalarTower F0 F K] [Fintype U] [DecidableEq U]
  [AddCommGroup W] [Module K W] [Fintype Wr] [DecidableEq Wr] [Fintype Tm] [DecidableEq Tm]
  {b m l lf lr lc : ℕ}

lemma runs_triv (p : Prog K Wr Tm) (Ls : ℕ → Lay K W Wr Tm l) : ∀ d s, Holds (fun _ => True) (runs p Ls d s)
  | 0, _ => .ret trivial
  | d + 1, _ => Holds.bind (P := fun _ => True) (Holds.bind (P := fun _ => True)
      ((iter_triv (by positivity) _ _ _).bind fun _ _ => Holds.bind (P := fun _ => True)
      ((iter_triv (by positivity) _ _ _).bind fun _ _ => (tail_triv _).1.bind fun _ _ => .ret trivial)
      fun _ _ => .ret trivial) fun _ _ => .ret trivial) fun s _ => runs_triv p Ls d s

/-- A format of the front end: program, layers and the wires as functions of the statement and the bit table -/
structure Fmt (D : KD F0 F R J K Im Ω X (St K W Wr Tm l) Qs U b m lf lr lc) (N : ℕ) where
  p : X → Prog K Wr Tm
  A : X → Top K W Wr l
  Ls : X → ℕ → Lay K W Wr Tm l
  x : X → (R → Fin b → Fin (m + 1) → U → F0) → ℕ → Cube l → W
  val : X → (R → Fin b → Fin (m + 1) → U → F0) → Wr → K
  cst : X → Cube l → W
  emb : R → Fin b → Fin (m + 1) → U → Cube l → W
  lay : ∀ st B, ∀ i < N + 1, (Ls st i).True (p st) (val st B) (x st B (i + 1)) (x st B i) ∧ 2 ≤ (Ls st i).e
  top : ∀ st, 3 ≤ (Ls st N).e
  sums : ∀ st B, ∀ w ∈ (A st).pulls, IsSum (p st) (val st B) w
  outs : ∀ st B, ∀ w ∈ (A st).Vo, val st B w = ∑ c, (A st).Mo w c (x st B (N + 1) c)
  sched : ∀ st, sups (p st) (Ls st) (N + 1) ((A st).sup (p st)) = (∅, ∅)
  row : ∀ st B c, x st B 0 c = cst st c + ∑ i, ∑ a, ∑ j, ∑ u, algebraMap F0 K (B i a j u) • emb i a j u c
  mid : ∀ st ω y, D.P0.mid st ω y = (front (p st) (A st) (Ls st) (N + 1)).bind fun s =>
    ret { s with v := s.v - ∑ c, ten eqw s.τ c * s.U c (cst st c) }
  ck : ∀ st s, D.P0.ck st s () → s.ok
  vl : ∀ s, D.val s = s.v
  wt : ∀ s i a j u, D.Wt s i a j u = ∑ c, ten eqw s.τ c * s.U c (emb i a j u c)

variable {D : KD F0 F R J K Im Ω X (St K W Wr Tm l) Qs U b m lf lr lc} {N : ℕ} (Φ : Fmt D N)
/-- R(x): all rows 0, all junctions closed -/
def Fmt.Rel (st : X) (B : R → Fin b → Fin (m + 1) → U → F0) : Prop :=
  (∀ i w, (Φ.A st).row i = some w → Φ.val st B w = 0) ∧ ∀ c j, (Φ.A st).Jn j (Φ.x st B (N + 1) c) = 0

theorem layered_front_k {η κ a D' σ0 : ℕ} {εp εg εQ : ℚ} (h1 : 1 / (Fintype.card K : ℚ) ≤ D.ε1)
    (h2 : 2 / (Fintype.card K : ℚ) ≤ D.ε2) (hk : κ + 1 = b * (m + 1))
    (hpin : ∀ (x : ι → F) v, SampledLists.PinOK (Fin η → F) D.P0.ξ D.P0.φ x v κ a D' σ0 εp εg) (hD : 2 ≤ D')
    (hZ : ∀ ζ ∈ D.P0.Zs, Gen F ζ D')
    (hQ : ∀ A : Finset F, A.card < a → Pr (fun q => D.P0.pos q ⊆ A) ≤ εQ) (hQ0 : 0 ≤ εQ) :
    Holds id (D.form.xtree ι η κ a εp (((m + σ0 : ℕ) : ℚ) / D.P0.Zs.card) εg εQ
      fun st acc π => acc → ∃ x, π = (1, fun i => asmX D.P0.T D.P0.Xc (D.comp x i)) ∧
        (∀ i, (π.2 i).natDegree ≤ κ) ∧ Φ.Rel st (D.bits x)) := by
  refine D.back_end_k_sound h1 h2 hk Φ.Rel hpin hD hZ (fun st ω y B => ?_) hQ hQ0
  rw [Φ.mid]
  by_cases r : Φ.Rel st B
  · exact Holds.bind (P := fun _ => True) (.round (fun _ _ => False)
      (fun _ => by rw [Pr_false (by simp)]; positivity) fun _ _ _ => runs_triv _ _ _ _)
      fun _ _ => .ret fun n => absurd r n
  refine ((layered_front (Φ.lay st B) (Φ.top st) (Φ.sums st B) (Φ.outs st B) (Φ.sched st)).1 r).bind ?_
  rintro s ⟨V, e, h⟩
  refine .ret fun _ c z => h (Φ.ck _ _ c :) ?_
  rw [Φ.vl] at z
  simp only [KD.tv, Φ.wt, e] at z
  rw [sub_eq_iff_eq_add'.1 z]
  simp only [Φ.row, map_add, map_sum, map_smul, smul_eq_mul, mul_add, sum_add_distrib, mul_sum, sum_mul]
  congr 1
  symm
  iterate 4 rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
  exact sum_congr rfl fun _ _ => by ring
end SampledLists.MaskedFront
#print axioms SampledLists.MaskedFront.layered_front_k
