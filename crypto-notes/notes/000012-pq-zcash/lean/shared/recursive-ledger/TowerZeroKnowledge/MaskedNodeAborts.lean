import TowerZeroKnowledge.MaskedNodeTrueCoins
import TowerZeroKnowledge.AbortedTopHiding
/-! The masked node with ABORTED attempts shown (cut traces). -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT CosetLeafHiding
namespace Mk
open MkT (Col encC ans)
open MkG (leaf_unif fO_hon)
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell] {P : Slot K} {A : Clms K} (Z : Mk K Cell P A) (N : Core K Msg Cell S) (dX : S → T3 K)
  (enc : List K → Msg) (Fq : Subfield K) (Mc Ac Rc : ℕ → Prop) (JR : Finset ℕ) (p0 : ℕ)
/-- coins on which every honest table is released -/
def Gd (x : S) (cs : ℕ → Cell) : Prop := ∀ f p, Z.g.Hon N dX Z.Rel (Z.Y N) x f → view (fx cs) (Z.prover N dX x enc Fq Mc JR p0 f p) ≠ none
noncomputable def vc (x D St) (ω : Z.g.Om N (Z.Y N) Fq) := cutT (Z.Gd N dX enc Fq Mc JR p0 x) St (trace St (Z.prover N dX x enc Fq Mc JR p0 (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω) (ex0 ω.2.2)) [])
noncomputable def opA (x : S) (St : List (List K) → Cell) (v : List (List K)) (a : Fin N.L0.c.n) : Bool := (Z.Gd N dX enc Fq Mc JR p0 x fun n => St (v.take n)) ∧ a ∈ MkT.pos N St (some v)
variable {V Ky O : Type} [Fintype V] [Fintype Ky] [Fintype O] [Nonempty V] [Nonempty Ky] (T : Ky → V → Col Fq)
noncomputable def realA (x D) (hs : Fin N.L0.c.n → Col Fq × V → O) (St : Ky → (Fin N.L0.c.n → O) → List (List K) → Cell) :=
  real T hs (fun k d => Z.opA N dX enc Fq Mc JR p0 x (St k d)) (Z.g.leaf N (Z.Y N) Fq Mc Ac Rc D) fun k d => Z.vc N dX enc Fq Mc Ac Rc JR p0 x D (St k d)
variable {Z N dX enc Fq Mc Ac Rc JR p0 T}
/-- aborts read coins only, so a released run is its own cut trace -/
theorem gd_of (z : Z.g.TZ N (Z.Y N) Fq Mc Ac Rc JR p0) {ε x} (h : Z.OK N ε ∧ Z.YOK N enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) {cs f p v} (H : Z.g.Hon N dX Z.Rel (Z.Y N) x f)
    (y : view (fx cs) (Z.prover N dX x enc Fq Mc JR p0 f p) = some v) : Z.Gd N dX enc Fq Mc JR p0 x cs := fun f' p' H' => by
  cases e : N.L0.pin (cs 1) with | none => simp [view, prover, play_chal, show fx cs [[]] = cs 1 from rfl, e] at y | some η => ?_
  obtain ⟨_, _, _, _, _, _, r0⟩ := run_ex (η := η) (p := p) (cs := cs) z h hd H fun k => by
    simp only [view, prover, play_chal, play, play_bind, show fx cs ([] ++ [[]]) = cs 1 from rfl, e, Option.bind_some, Option.map_eq_some_iff, Option.bind_eq_some_iff] at y
    obtain ⟨_, ⟨⟨_, _⟩, a, -⟩, -⟩ := y
    obtain ⟨_, rfl⟩ := play_pre _ _ _ _ a
    cases k.symm.trans (fx_hist _ _ _ [[], []] _ _ (by rfl) a)
  obtain ⟨_, _, _, _, r⟩ := run_sync z h hd H' r0 p'
  have := pair z h.1.ln h.2 r r0; have a := congrArg List.length this.1.1; have b := congrArg List.length this.2.2.1
  simp only [List.length_map] at a b
  rw [view_run e r0] at y; rw [view_run e r, a, b]
  simp only [Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at y
  obtain ⟨g1, _, g2, g3, _, g4, g5, -⟩ := y
  simp only [if_pos g1, g2, if_pos g3, g4, if_pos g5, Option.bind_some]; exact Option.some_ne_none _
theorem vc_law (z : Z.g.TZ N (Z.Y N) Fq Mc Ac Rc JR p0) {x D D'} (B : Z.g.Bd N dX Z.Rel (Z.Y N) x Fq p0 D) (B' : Z.g.Bd N dX Z.Rel (Z.Y N) x Fq p0 D')
    (law : ∀ St v, pr (Z.vw N dX enc Fq Mc Ac Rc JR p0 x D St · = some v) = pr (Z.vw N dX enc Fq Mc Ac Rc JR p0 x D' St · = some v)) (St) :
    ∀ v ≠ [], pr (Z.vc N dX enc Fq Mc Ac Rc JR p0 x D St · = v) = pr (Z.vc N dX enc Fq Mc Ac Rc JR p0 x D' St · = v) := by
  unfold vc; unfold vw at law
  exact cut_law (G := Z.Gd N dX enc Fq Mc JR p0 x) fun cs g => fxd_of (fun ω => g _ _ (fO_hon z B ω)) (fun ω => g _ _ (fO_hon z B' ω)) (law (fx cs))
theorem vc_ans (z : Z.g.TZ N (Z.Y N) Fq Mc Ac Rc JR p0) {x D} (B : Z.g.Bd N dX Z.Rel (Z.Y N) x Fq p0 D) (St ω a) (e : Z.opA N dX enc Fq Mc JR p0 x St (Z.vc N dX enc Fq Mc Ac Rc JR p0 x D St ω) a) :
    ans N Fq St (some (Z.vc N dX enc Fq Mc Ac Rc JR p0 x D St ω)) a = Z.g.leaf N (Z.Y N) Fq Mc Ac Rc D ω a := by
  generalize u : Z.vc N dX enc Fq Mc Ac Rc JR p0 x D St ω = v at e
  replace e := of_decide_eq_true e
  have w : Z.vw N dX enc Fq Mc Ac Rc JR p0 x D St ω = some v := cut_view (G := Z.Gd N dX enc Fq Mc JR p0 x) (fun cs g => g _ _ (fO_hon z B ω)) u e.1
  rw [← w] at e ⊢; exact ans_ok z B St ω a e.2
theorem abort_many (m0 : Mc 0) (g0 : ∀ a : Fin N.L0.c.n, N.L0.c.gen a 0 = 1) (hT : DU T) (x : List (Out (Fin N.L0.c.n) V Ky O (List (List K))) → S) (z : Z.g.TZ N (Z.Y N) Fq Mc Ac Rc JR p0) {ε} (h : Z.OK N ε ∧ Z.YOK N enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0))
    (D : Bool → List _ → Z.g.La N (Z.Y N) → ℕ → K) (B : ∀ b l, Z.g.Bd N dX Z.Rel (Z.Y N) (x l) Fq p0 (D b l)) (hs : List _ → _) (St : List _ → _) (m : ℕ) (φ) (h0 : ∀ l, 0 ≤ φ l) (h1 : ∀ l, φ l ≤ 1) :
    let re := fun b => seq (fun l => Z.realA N dX enc Fq Mc Ac Rc JR p0 T (x l) (D b l) (hs l) (St l)) m [] φ
    |re false - re true| ≤ 2 * √(m * (N.L0.c.n * (Fintype.card O / Fintype.card V)) / 2) := by
  have a := fun b => many (fun _ => real_ex ..) (fun _ => ideal_ex ..) (fun l => one_tree (h := hs l) (an := fun k d v => ans N Fq (St l k d) (some v))
    (op := fun k d => Z.opA N dX enc Fq Mc JR p0 (x l) (St l k d))
    (vw := fun k d => Z.vc N dX enc Fq Mc Ac Rc JR p0 (x l) (D b l) (St l k d)) (sv := fun k d => Z.vc N dX enc Fq Mc Ac Rc JR p0 (x l) (D false l) (St l k d)) hT (leaf_unif z m0 g0 (B b l)) []
    (fun k d => vc_law z (B b l) (B false l) (hide z h hd (B b l) (B false l)) (St l k d)) fun k d => vc_ans z (B b l) (St l k d)) m φ h0 h1
  rw [Fintype.card_fin] at a
  exact (abs_sub_le _ _ _).trans (by rw [two_mul]; exact add_le_add (a false) ((abs_sub_comm _ _).le.trans (a true)))
end Mk
#print axioms Mk.gd_of
#print axioms Mk.abort_many
end TowerProofs
