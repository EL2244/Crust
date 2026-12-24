import Vrf.Ring.Quantum.Proof.Steers
/-! # Parts 1 and 2 on a sound proof system, and bias under any proof system -/
noncomputable section
namespace Vrf.Ring.Owned
open Vrf.Ring.Scheme
open Common Classical Function Vrf.Ideal Vrf.Nizk Vrf.Qrom
open Quantum (Tabled)
open scoped ENNReal
theorem qAnyKey : QAnyKey := by
  intro W K X M V _ _ T b nv ⟨u₀⟩ sound hv Y _ _ q d h n
  have lie (A) (sh : Leaves (·.length ≤ n) A) (c : Counted all onProof 1 q d h A) :
      T.S.lies (outerHash X V Y) T.E₀ (T.L.liar u₀ A) ≤ b q d (h + n * nv) :=
    sound _ _ _ _ _ _ _ (Quantum.Lifting.tabled_random ..) (((qLifts W K X M V Y Unit Unit T.S T.L 1 q d h n nv 0).1 A).1 u₀ hv sh c)
  refine ⟨fun A sh c => ?_, fun N B β A q' d' h' p sh c c' => ?_⟩
  · have u := qUnique W K X M V Y T u₀ A
    exact ⟨u.1.trans (add_le_add (lie _ sh c) le_rfl), u.2.trans (add_le_add (lie _ sh c) le_rfl)⟩
  have lf := ((qLifts W K X M V Y N B T.S T.L 1 q d h n nv 0).2 A).2 β onProof
  have pl := ((qLifts W K X M V Y N B T.S T.L 1 q' d' h' n nv 0).2 A).1 sh c'
  have one (Φ) := (qUnbiased W K X M V Y N B T u₀ β Φ A).trans (add_le_add (add_le_add le_rfl (lie _ (lf.2 sh) (lf.1 c))) le_rfl)
  have tb := side_tabled (Y := Y) T.E₀ T.tabled
  exact ⟨one, fun j x D hx hD => (one _).trans (add_le_add (add_le_add
      (by exact_mod_cast qTrialHits _ X V Y N B _ _ β j x D p _ q' d' _ tb hx hD pl) le_rfl) le_rfl),
    fun m c input D η hD sp => (one _).trans (add_le_add (add_le_add
      (by exact_mod_cast qTrialSteers _ X V Y N B _ _ β m c input D p η _ q' d' _ tb hD sp pl) le_rfl) le_rfl)⟩
/-- The verifier up to the outer hash. -/
def _root_.Vrf.Ring.Scheme.Listed.value {W : Ideal.World} {K X M V Y : Type} {S : Scheme W K X M V} (L : S.Listed) [Fintype K] [Nonempty K]
    (c : (L.vrf Y).Claim) : S.Base (Option (X × V)) := (L.sub c).elim (pure none) fun u => do
  let root ← up (S.T.root u.ring).prog
  (fun ok => if ok then some (u.x, u.v) else none) <$> S.verify ⟨root, u.x, u.m, u.v⟩ u.π
theorem qHits : QHits := by
  intro W K X M V Y _ _ _ _ S L E₀ D p A q d h tb hp share c
  let last (a : Option (X × V)) : Prog (X × V) (fun _ => Y) Prop := a.elim (pure False) fun a => .ask a fun y => .ret (y ∈ D a.1)
  have e : (L.vrf Y).hits (S.upon E₀ Y) D A = (S.upon E₀ Y).Pr ((A () >>= fun c => up (L.value c)) >>= fun a => own (last a)) := by
    rw [LawfulMonad.bind_assoc]
    refine congrArg (Env.Pr _) (congrArg (A () >>= ·) (funext fun ⟨l, x, m, π⟩ => ?_))
    simp only [Core.Ring.check, Listed.value, Listed.sub]
    rcases L.ring l with _ | g
    · exact congrArg Prog.ret (by simp)
    rcases π with _ | ⟨v, π⟩
    · exact congrArg Prog.ret (by simp)
    simp only [Option.bind_some, Option.map_some, Option.elim, up, via_bind, via_map, LawfulMonad.bind_assoc, bind_map_left]
    congr 1; funext root; congr 1; funext ok
    cases ok
    · exact congrArg Prog.ret (by simp)
    · exact congrArg (Prog.ask _) (funext fun y => congrArg Prog.ret (by simp))
  have ct : Counted all second 1 q d (h + 0) (A () >>= fun c => up (L.value c)) := c.bind fun _ => calls_up (fun _ => rfl) (calls_none _)
  generalize (A () >>= fun c => up (L.value c)) = B at e ct
  rw [e, Env.Pr, upon, outerHash, Math.law_beside, law_world]
  have hb : 0 ≤ Core.work q d (h + 1) * p := mul_nonneg (work_nonneg ..) hp
  refine ENNReal.toReal_le_of_le_ofReal hb ?_
  rw [← mean_ind_true, mean_bind]
  refine mean_le _ fun ω _ => (mean_ind_true _).trans_le ((ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hb).2
    (Normal.pr_le_const tb hb fun g => ?_))
  rw [Math.fixed_fill, Math.fixed_aside, via_bind]
  have := lucky _ _ (fun _ : X × V => Y) (fun _ => unif Y) (fun T z => T z ∈ D z.1) _ last all _ q d _ 1 p hp
    ⟨fun _ _ _ => rfl, fun T z => ?_⟩ (counted_fill (Math.join (W.g ω) g) ct) (fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩)
    fun T _ a _ r hr w => ?_
  · refine le_trans (le_of_eq (congrArg (fun k => (Env.random _).Pr (_ >>= k)) (funext fun a => Normal.right_fill ..))) (this.trans_eq (by simp))
  · simp only [update_self]
    exact (mean_ind _ (· ∈ D z.1)).trans_le ((ENNReal.le_ofReal_iff_toReal_le (by rw [← mean_ind]; exact mean_ind_ne_top _ _) hp).2 (share _))
  · rcases a with _ | a <;> obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exacts [w.elim, ⟨_, List.mem_cons_self, w⟩]
end Vrf.Ring.Owned
