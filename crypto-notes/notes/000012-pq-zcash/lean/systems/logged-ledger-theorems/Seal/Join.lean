import Seal.Main
import RowLevels.TowerSoundness
/-! Soundness at the level of oracles: the front steps, the switch at GF(2), and the tower. -/
open Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace Seal.Plan
open PolyMultLevels BlockRowFolds BlockRowFolds.BlockRowProofs
variable {B F F' St X J : Type} [Field B] [Fintype B] [Field F] [Fintype F] [Algebra F2 F] [Algebra B F] [Field F'] [Fintype F']
  [Algebra F2 F'] [Fintype St] [Fintype X] [Fintype J] {l m : ℕ} (T : Plan F F' St l) (e : Basis J F2 F) (es : J → F)
  (loc : Cube l × St → Option (X × J))
/-- The table named by words: bit b of site c stands at loc (c, b), or is 0 (sites from J on). Other bits are unused. -/
noncomputable def table (φ : X → F) (c : Cube l) (b : St) : F2 := (loc (c, b)).elim 0 fun z => e.repr (φ z.1) z.2
noncomputable def Ψ (s : (Fin l → F) × Dual F (St ⊕ St → F)) (j : J) (x : X) : F :=
  ∑ y, if loc y = some (x, j) then eqw s.1 y.1 * (s.2 (Pi.single (.inl y.2) 1) + s.2 (Pi.single (.inr y.2) 1)) else 0
theorem Ψ_eq (s φ) : ∑ j, ∑ x, Ψ loc s j x * algebraMap F2 F (e.repr (φ x) j) = left (table e loc φ) s := by
  rw [left, form_eq, Fintype.sum_sum_type, ← sum_add_distrib, sum_comm, ← Fintype.sum_prod_type']
  simp only [Ψ, sum_mul, mle, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, up, Sum.elim_inl, Sum.elim_inr, mul_sum,
    ← sum_add_distrib]
  rw [sum_comm, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  unfold table
  cases loc (c, b) <;> simp
  ring
variable (m) in
/-- The front steps and the switch: the rounds that the tower inserts after its opening step. -/
noncomputable def front : Proto (Prop × Dual F (X → F) × F) := T.steps.bind fun o =>
  (switch m (Fintype.card F2) (firstW (Fintype.card F2) (finrank F2 F) es (Ψ loc o.1)) o.2).bind fun c => .done (True, c)
variable {es} (hm : finrank F2 F = 2 ^ m) (hes : ∀ j j', Algebra.trace F2 F (es j * e j') = if j' = j then 1 else 0)
include hm hes
theorem tot_eq (s φ) : left (table e loc φ) s =
    tot (Fintype.card F2) (2 ^ m) fun i => firstW (Fintype.card F2) (finrank F2 F) es (Ψ loc s) i φ := by
  rw [← Ψ_eq, switch_identity e es hes _ fun j x => e.repr (φ x) j, hm]
  simp only [e.sum_repr]
/-- Accepted off the bad sets, the oracle names words whose table meets all rows. -/
theorem tower_rbr {s : Stage F X} (h : Tower B F X s) :
    (s (T.front m es loc)).RBR fun o => o.1 → ∃ φ, o.2 φ ∧ T.Rows (table e loc φ) :=
  tower_sound h _ _ fun φ n => (Proto.rbr_bind _ _).2 (((T.steps_rbr _).1 n).mono fun o x => (Proto.rbr_bind _ _).2
    ((switch_sound hm _ _ φ (by rwa [← tot_eq e loc hm hes])).mono fun _ y _ => y))
/-- Words whose table meets all rows get a true claim at all coins (the input of the completeness of the descent). -/
theorem front_complete {φ} (h : T.Rows (table e loc φ)) : (T.front m es loc).Complete fun c => c.1 ∧ c.2.1 φ = c.2.2 :=
  (Proto.complete_bind _ _).2 (((T.steps_rbr _).2 h).mono fun o x => (Proto.complete_bind _ _).2 (by
    rw [x, tot_eq e loc hm hes]; exact (switch_complete hm _ φ).mono fun _ y => ⟨trivial, y⟩))
end Seal.Plan
