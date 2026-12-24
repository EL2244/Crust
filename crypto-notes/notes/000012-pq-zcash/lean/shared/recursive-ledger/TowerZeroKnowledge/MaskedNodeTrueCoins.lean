import TowerZeroKnowledge.MaskedNodeIndependence
import TowerZeroKnowledge.ListTopHiding
/-! Mk.hide on true coins: the masked node on true coins, any column hashes, any strategy. -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT CosetLeafHiding
namespace Mk
open MkT (Col encC ans)
open MkG (leaf1 leaf_unif)
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell] {P : Slot K} {A : Clms K} (Z : Mk K Cell P A) (N : Core K Msg Cell S) (dX : S → T3 K)
  (enc : List K → Msg) (Fq : Subfield K) (Mc Ac Rc : ℕ → Prop) (JR : Finset ℕ) (p0 : ℕ)
noncomputable def vw (x D St) (ω : Z.g.Om N (Z.Y N) Fq) := view St (Z.prover N dX x enc Fq Mc JR p0 (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω) (ex0 ω.2.2))
variable {V Ky O : Type} [Fintype V] [Fintype Ky] [Fintype O] [Nonempty V] [Nonempty Ky] (T : Ky → V → Col Fq)
noncomputable def realC (x D) (hs : Fin N.L0.c.n → Col Fq × V → O) (St : Ky → (Fin N.L0.c.n → O) → List (List K) → Cell) :=
  real T hs (fun k d v a => a ∈ MkT.pos N (St k d) v) (Z.g.leaf N (Z.Y N) Fq Mc Ac Rc D) fun k d => Z.vw N dX enc Fq Mc Ac Rc JR p0 x D (St k d)
variable {Z N dX enc Fq Mc Ac Rc JR p0 T} (z : Z.g.TZ N (Z.Y N) Fq Mc Ac Rc JR p0)
include z
theorem ans_ok {x D} (B : Z.g.Bd N dX Z.Rel (Z.Y N) x Fq p0 D) (St ω a) (e : a ∈ MkT.pos N St (Z.vw N dX enc Fq Mc Ac Rc JR p0 x D St ω)) :
    ans N Fq St (Z.vw N dX enc Fq Mc Ac Rc JR p0 x D St ω) a = Z.g.leaf N (Z.Y N) Fq Mc Ac Rc D ω a := by
  generalize hv : Z.vw N dX enc Fq Mc Ac Rc JR p0 x D St ω = v at e
  obtain _ | l := v; cases e
  have d : (some l).bind List.getLast? = some ((MkT.pos N St (some l)).map fun a => encC Fq (Z.g.leaf N (Z.Y N) Fq Mc Ac Rc D ω a)).flatten := by
    simp only [vw, view, prover, play_chal, play, play_bind, check, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hv
    obtain ⟨r, ⟨_, -, _, -, y⟩, rfl⟩ := hv
    split_ifs at y; swap; cases y
    simp only [play, play_chal, Option.bind_eq_some_iff] at y
    obtain ⟨_, -, y⟩ := y
    split_ifs at y; swap; cases y
    simp only [play, play_chal, Option.bind_eq_some_iff] at y
    obtain ⟨w, u, y⟩ := y
    split_ifs at y; swap; cases y
    cases y
    simp only [MkT.pos, Option.bind_some, List.dropLast_concat, u, Option.elim_some, List.getLast?_concat]
    exact congrArg _ (congrArg _ (List.map_congr_left fun a _ => congrArg (· ++ _) (vec_congr fun i l => by rw [ex0, dif_pos l, leaf1 z B])))
  have := List.map_inj_left.mp (List.eq_iff_flatten_eq.mpr ⟨Option.some.inj ((epsilon_spec (p := fun c : Fin N.L0.c.n → Col Fq =>
    (some l).bind List.getLast? = some ((MkT.pos N St (some l)).map fun a => encC Fq (c a)).flatten) ⟨_, d⟩).symm.trans d), by simp [encC]⟩) a e
  obtain ⟨s, t⟩ := List.append_inj this (by simp)
  exact Prod.ext (funext fun i => Subtype.ext (by have := vec_inj s i i.2; simp only [ex0, dif_pos i.2] at this; exact this)) (List.cons.inj t).1
variable (m0 : Mc 0) (g0 : ∀ a : Fin N.L0.c.n, N.L0.c.gen a 0 = 1)
include m0 g0
variable {ε : ℝ} (h : Z.OK N ε ∧ Z.YOK N enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0))
include h hd
/-- m adaptive proofs of one node format -/
theorem coset_many (hT : DU T) (x : List (Out (Fin N.L0.c.n) V Ky O (Option (List (List K)))) → S)
    (D : Bool → List _ → Z.g.La N (Z.Y N) → ℕ → K) (B : ∀ b l, Z.g.Bd N dX Z.Rel (Z.Y N) (x l) Fq p0 (D b l)) (hs : List _ → _) (St : List _ → _) (m : ℕ) (φ) (h0 : ∀ l, 0 ≤ φ l) (h1 : ∀ l, φ l ≤ 1) :
    let re := fun b => seq (fun l => Z.realC N dX enc Fq Mc Ac Rc JR p0 T (x l) (D b l) (hs l) (St l)) m [] φ
    |re false - re true| ≤ 2 * √(m * (N.L0.c.n * (Fintype.card O / Fintype.card V)) / 2) := by
  have a := fun b => many (fun _ => real_ex ..) (fun _ => ideal_ex ..) (fun l => one_tree (h := hs l) (op := fun k d v a => a ∈ MkT.pos N (St l k d) v) (an := fun k d => ans N Fq (St l k d))
    (vw := fun k d => Z.vw N dX enc Fq Mc Ac Rc JR p0 (x l) (D b l) (St l k d)) (sv := fun k d => Z.vw N dX enc Fq Mc Ac Rc JR p0 (x l) (D false l) (St l k d)) hT (leaf_unif z m0 g0 (B b l)) none
    (fun k d v n => by obtain _ | v := v; exacts [(n rfl).elim, hide z h hd (B b l) (B false l) _ v]) fun k d ω a e => ans_ok z (B b l) _ ω a (of_decide_eq_true e)) m φ h0 h1
  rw [Fintype.card_fin] at a
  exact (abs_sub_le _ _ _).trans (by rw [two_mul]; exact add_le_add (a false) ((abs_sub_comm _ _).le.trans (a true)))
end Mk
#print axioms Mk.coset_many
end TowerProofs
