import LearningDnf.Identity.Defs
import LearningDnf.LookupGenerator
import LearningDnf.ManyKeys.Levels

/-! # The generator after the identity

Applying the identity to each product writes an output of the lookup generator as a main part, which is a sum of single
lookups at linear digests of the key, plus a remainder of few cylinder intersections. This is equation (10.3), and nothing
else about the generator is used afterwards. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace LearningDnf.ManyKeys
open Pke Finset

abbrev Blocks (T f : ℕ) : Type := Fin T → V f

/-- A generator whose keys are strings indexed by κ, and whose addresses are pairs of some a : A and blocks y. Its outputs
are one-time pads at level L. As a function of y, a pad differs from its main part by C cylinder intersections. -/
structure SplitGenerator (T f μ C : ℕ) (Piece κ A : Type) [Fintype Piece] [Fintype A] (L : ℕ) : Type 1 where
  Ω : Coins
  digest : Blocks T f → Piece → (κ → F2) →ₗ[F2] V μ
  key : Ω → κ → F2
  table : Ω → A → Blocks T f → Piece → V μ → F2
  pad : Ω → A → Blocks T f → F2
  remainder : ∀ ω a, IsCylinderSum C fun y => pad ω a y + ∑ i, table ω a y i (digest y i (key ω))
  hides : ∀ m, Alike L (law fun ω => (table ω, pad ω + m)) (law fun ω => (table ω, pad ω))

variable {K z f T μ r size L L' : ℕ}

/-- The pointers of product i, padded with zeros. -/
def pointersOf (f : ℕ) (i : V z) : (V z × Fin K × Fin z → F2) →ₗ[F2] Fin K → V f where
  toFun key k t := if h : t.1 < z then key (i, k, ⟨t, h⟩) else 0
  map_add' _ _ := funext₂ fun k t => by by_cases h : t.1 < z <;> simp [h]
  map_smul' _ _ := funext₂ fun k t => by by_cases h : t.1 < z <;> simp [h]

theorem split_generator {A : Type} [Fintype A] (G : LookupGenerator (A × Blocks T f) (V z) (Fin K) (V z) L')
    (I : Identity K f T μ r size) (short : z ≤ f) (le : L + size + 3 ≤ L') :
    Nonempty (SplitGenerator T f μ (2 ^ z * 2 ^ r) (V z × V r) (V z × Fin K × Fin z) A L) := by
  let tables (S : A × Blocks T f → V z → Fin K → V z → F2) (a : A) (i : V z) (k : Fin K) (p : V f) (y : Blocks T f) : F2 :=
    S (a, y) i k fun t => p (Fin.castLE short t)
  let convert S (a : A) (y : Blocks T f) (i : V z × V r) (q : V μ) : F2 := I.table (tables S a i.1) i.2 y q
  refine ⟨{
    Ω := G.Ω
    digest := fun y i => I.digest i.2 y ∘ₗ pointersOf f i.1
    key := fun ω p => G.pointer ω p.1 p.2.1 p.2.2
    table := fun ω => convert (G.table ω)
    pad := fun ω a y => ∑ i, ∏ k, G.table ω (a, y) i k (G.pointer ω i k)
    remainder := fun ω a => ?_
    hides := fun m => ?_ }⟩
  · have each (i : V z) := I.remainder (tables (G.table ω) a i) (pointersOf f i fun p => G.pointer ω p.1 p.2.1 p.2.2)
    refine ((IsCylinderSum.sum univ fun i _ => each i).mono (by simp)).congr fun y => ?_
    rw [sum_add_distrib, Fintype.sum_prod_type]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => prod_congr rfl fun k _ => ?_) rfl
    exact congrArg (G.table ω (a, y) i k) (funext fun t => by simp [pointersOf])
  · have random : RandomGiven (L + size + 2 + 1) _ _ := Alike.lower G.random le
    refine Alike.process (RandomGiven.hides random fun p => m p.1 p.2) (k := size)
      (f := fun D => (convert D.1, fun a y => D.2 (a, y))) (.prodMk ?_ (IsProj.localCirc (by fun_prop))) le_rfl
    refine .pi fun a => .pi fun y => .pi fun i => ?_
    exact IsProj.comp_local (g := fun t : V r → Blocks T f → V μ → F2 => t i.2 y) (by fun_prop)
      (I.circuit.comp_proj (f := fun D : _ × (A × Blocks T f → F2) => tables D.1 a i.1) (by simp only [tables]; fun_prop))

end LearningDnf.ManyKeys
