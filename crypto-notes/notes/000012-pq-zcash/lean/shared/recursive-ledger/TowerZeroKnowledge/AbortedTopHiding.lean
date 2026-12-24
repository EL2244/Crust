import TowerZeroKnowledge.ListTopHiding
import TowerZeroKnowledge.AbortedRuns
import TowerZeroKnowledge.TreeSaltLevels
/-! The masked top with ABORTED attempts shown: prefix and cut-trace laws from the law of released views, and hiding of the top on cut traces. -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT CosetLeafHiding
theorem fxd_of {K Cell Ω Θ : Type} [Fintype Ω] [Fintype Θ] [Nonempty Ω] [Nonempty Θ] {p : Ω → PT K Cell Unit} {q : Θ → PT K Cell Unit} {S} (a : ∀ ω, view S (p ω) ≠ none) (b : ∀ τ, view S (q τ) ≠ none)
    (law : ∀ v, (pr fun ω => view S (p ω) = some v) = pr fun τ => view S (q τ) = some v) (φ : List (List K) → Prop) : (pr fun ω => φ (trace S (p ω) [])) = pr fun τ => φ (trace S (q τ) []) := by
  have t : ∀ r : PT K Cell Unit, view S r ≠ none → trace S r [] = (view S r).getD [] := fun r n => by obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.mp n; rw [trace_view e, e]; rfl
  simp only [fun ω => t _ (a ω), fun τ => t _ (b τ), pr_av]
  exact av_law none (fun v n => by obtain _ | v := v; exacts [(n rfl).elim, law v]) fun v => if φ (v.getD []) then 1 else 0
namespace MkG
open MkT (Col ans)
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell] {P : Slot K} (Z : MkG K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K)
  (pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))) (Rel : S → (ℕ → T2 K) → Prop) (Y : Pre K Cell) (enc : List K → Msg) (Fq : Subfield K) (Mc Ac Rc : ℕ → Prop) (JR : Finset ℕ) (p0 : ℕ)
/-- coins on which every honest table is released -/
def Gd (x : S) (cs : ℕ → Cell) : Prop := ∀ f p, Z.Hon N dX Rel Y x f → view (fx cs) (Z.prover N dX pre Y x enc Fq Mc JR p0 f p) ≠ none
noncomputable def vc (x D St) (ω : Z.Om N Y Fq) := cutT (Z.Gd N dX pre Rel Y enc Fq Mc JR p0 x) St (trace St (Z.prover N dX pre Y x enc Fq Mc JR p0 (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2)) [])
noncomputable def opA (x : S) (St : List (List K) → Cell) (v : List (List K)) (a : Fin N.L0.c.n) : Bool := (Z.Gd N dX pre Rel Y enc Fq Mc JR p0 x fun n => St (v.take n)) ∧ a ∈ MkT.pos N St (some v)
variable {V Ky O : Type} [Fintype V] [Fintype Ky] [Fintype O] [Nonempty V] [Nonempty Ky] (T : Ky → V → Col Fq)
noncomputable def realA (x D) (hs : Fin N.L0.c.n → Col Fq × V → O) (St : Ky → (Fin N.L0.c.n → O) → List (List K) → Cell) :=
  real T hs (fun k d => Z.opA N dX pre Rel Y enc Fq Mc JR p0 x (St k d)) (Z.leaf N Y Fq Mc Ac Rc D) fun k d => Z.vc N dX pre Rel Y enc Fq Mc Ac Rc JR p0 x D (St k d)
variable {Z N dX pre Rel Y enc Fq Mc Ac Rc JR p0 T}
/-- aborts read coins only, so a released run is its own cut trace -/
theorem gd_of (z : Z.TZ N Y Fq Mc Ac Rc JR p0) {ε x} (h : Z.OK N pre Rel ε ∧ Z.PreOK pre Rel Y x enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) {cs f p v} (H : Z.Hon N dX Rel Y x f)
    (y : view (fx cs) (Z.prover N dX pre Y x enc Fq Mc JR p0 f p) = some v) : Z.Gd N dX pre Rel Y enc Fq Mc JR p0 x cs := fun f' p' H' => by
  cases e : N.L0.pin (cs 1) with | none => simp [view, prover, play_chal, show fx cs [[]] = cs 1 from rfl, e] at y | some η => ?_
  obtain ⟨_, _, _, _, _, _, r0⟩ := run_ex (η := η) (p := p) (cs := cs) z h hd H fun k => by
    simp only [view, prover, play_chal, play, play_bind, show fx cs ([] ++ [[]]) = cs 1 from rfl, e, Option.bind_some, Option.map_eq_some_iff, Option.bind_eq_some_iff] at y
    obtain ⟨_, ⟨⟨_, _⟩, a, -⟩, -⟩ := y
    obtain ⟨_, rfl⟩ := play_pre _ _ _ _ a
    cases k.symm.trans (fx_hist _ _ _ [[], []] _ _ (by rfl) a)
  obtain ⟨_, _, _, _, r⟩ := run_sync z h hd H' r0 p'
  have := pair z h.2 r r0; have a := congrArg List.length this.1.1; have b := congrArg List.length this.2.2.1
  simp only [List.length_map] at a b
  rw [view_run e r0] at y; rw [view_run e r, a, b]
  simp only [Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at y
  obtain ⟨g1, _, g2, g3, _, g4, g5, -⟩ := y
  simp only [if_pos g1, g2, if_pos g3, g4, if_pos g5, Option.bind_some]; exact Option.some_ne_none _
theorem vc_law (z : Z.TZ N Y Fq Mc Ac Rc JR p0) {x D D'} (B : Z.Bd N dX Rel Y x Fq p0 D) (B' : Z.Bd N dX Rel Y x Fq p0 D')
    (law : ∀ St v, pr (Z.vw N dX pre Y enc Fq Mc Ac Rc JR p0 x D St · = some v) = pr (Z.vw N dX pre Y enc Fq Mc Ac Rc JR p0 x D' St · = some v)) (St) :
    ∀ v ≠ [], pr (Z.vc N dX pre Rel Y enc Fq Mc Ac Rc JR p0 x D St · = v) = pr (Z.vc N dX pre Rel Y enc Fq Mc Ac Rc JR p0 x D' St · = v) := by
  unfold vc; unfold vw at law
  exact cut_law (G := Z.Gd N dX pre Rel Y enc Fq Mc JR p0 x) fun cs g => fxd_of (fun ω => g _ _ (fO_hon z B ω)) (fun ω => g _ _ (fO_hon z B' ω)) (law (fx cs))
theorem vc_ans (z : Z.TZ N Y Fq Mc Ac Rc JR p0) {x D} (B : Z.Bd N dX Rel Y x Fq p0 D) (St ω a) (e : Z.opA N dX pre Rel Y enc Fq Mc JR p0 x St (Z.vc N dX pre Rel Y enc Fq Mc Ac Rc JR p0 x D St ω) a) :
    ans N Fq St (some (Z.vc N dX pre Rel Y enc Fq Mc Ac Rc JR p0 x D St ω)) a = Z.leaf N Y Fq Mc Ac Rc D ω a := by
  generalize u : Z.vc N dX pre Rel Y enc Fq Mc Ac Rc JR p0 x D St ω = v at e
  replace e := of_decide_eq_true e
  have w : Z.vw N dX pre Y enc Fq Mc Ac Rc JR p0 x D St ω = some v := cut_view (G := Z.Gd N dX pre Rel Y enc Fq Mc JR p0 x) (fun cs g => g _ _ (fO_hon z B ω)) u e.1
  rw [← w] at e ⊢; exact ans_ok z B St ω a e.2
theorem abort_many (m0 : Mc 0) (g0 : ∀ a : Fin N.L0.c.n, N.L0.c.gen a 0 = 1) (hT : DU T) (x : List (Out (Fin N.L0.c.n) V Ky O (List (List K))) → S) (Y : S → Pre K Cell) (z : ∀ x, Z.TZ N (Y x) Fq Mc Ac Rc JR p0)
    (law : ∀ x D D', Z.Bd N dX Rel (Y x) x Fq p0 D → Z.Bd N dX Rel (Y x) x Fq p0 D' → ∀ St v, pr (Z.vw N dX pre (Y x) enc Fq Mc Ac Rc JR p0 x D St · = some v) = pr (Z.vw N dX pre (Y x) enc Fq Mc Ac Rc JR p0 x D' St · = some v))
    (D : Bool → ∀ l, Z.La N (Y (x l)) → ℕ → K) (B : ∀ b l, Z.Bd N dX Rel (Y (x l)) (x l) Fq p0 (D b l)) (hs : List _ → _) (St : List _ → _) (m : ℕ) (φ) (h0 : ∀ l, 0 ≤ φ l) (h1 : ∀ l, φ l ≤ 1) :
    let re := fun b => seq (fun l => Z.realA N dX pre Rel (Y (x l)) enc Fq Mc Ac Rc JR p0 T (x l) (D b l) (hs l) (St l)) m [] φ
    |re false - re true| ≤ 2 * √(m * (N.L0.c.n * (Fintype.card O / Fintype.card V)) / 2) := by
  have a := fun b => many (fun _ => real_ex ..) (fun _ => ideal_ex ..) (fun l => one_tree (h := hs l) (an := fun k d v => ans N Fq (St l k d) (some v))
    (op := fun k d => Z.opA N dX pre Rel (Y (x l)) enc Fq Mc JR p0 (x l) (St l k d))
    (vw := fun k d => Z.vc N dX pre Rel (Y (x l)) enc Fq Mc Ac Rc JR p0 (x l) (D b l) (St l k d)) (sv := fun k d => Z.vc N dX pre Rel (Y (x l)) enc Fq Mc Ac Rc JR p0 (x l) (D false l) (St l k d)) hT (leaf_unif (z _) m0 g0 (B b l)) []
    (fun k d => vc_law (z _) (B b l) (B false l) (law _ _ _ (B b l) (B false l)) (St l k d)) fun k d => vc_ans (z _) (B b l) (St l k d)) m φ h0 h1
  rw [Fintype.card_fin] at a
  exact (abs_sub_le _ _ _).trans (by rw [two_mul]; exact add_le_add (a false) ((abs_sub_comm _ _).le.trans (a true)))
#print axioms gd_of
end MkG
namespace ReferenceVerifier
open WeightExact Fmt IndexMaps
attribute [local irreducible] instFintypeQ
variable {Msg Cell O : Type} [Fintype Cell] [Fintype O] {c : Coin Cell} (dK un : Msg → ℕ → Q) {f : Fmt} {P : SlotProgramsModel.Prog} {TB : T2 Q} {D : Pads} {lb la : ℕ} {q u r p v s}
/-- hiding of the top with fixed runs, aborted attempts shown, with the key of 37 words (on 33 words, five salt words) -/
theorem topA (h : GoodT f P TB D 4 q u r p v s) (y : lb + 4 ≤ f.sp ∧ la ≤ 15 ∧ lg (f.gg + max f.sp 19) ≤ 64) (m : 4096 ≤ c.n) {p0} (k : lzOK f p.k p0) (dp : q.lk + lg q.nco ≤ 32)
    {enc} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (dX) (L T : Msg → ℕ → Q × Q) (β) (hO : Fintype.card O = 2 ^ 256) :
    let Z := mkL c f P D; let N := (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)))
    let c0 := c.rd (5 + f.X) fun w => (w (f.gg + lb), fun i : Fin (f.gg + lb) => w i)
    let pre := fun x => (soS (shO f) ((kl f).slot P.z12)).mlift (f.sp - 4 - lb) lb la (L x) (T x) dK (c.src f.X) c0 (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (k1L f) (ktL f lb la) fun k => kpT f 4 (f.gg + k)
    let Rel := fun x V => (soS (shO f) ((kl f).slot P.z12)).Lift V (f.sp - 4 - lb) lb la (L x) (T x)
    let Y := fun x => (soS (shO f) ((kl f).slot P.z12)).preL (f.sp - 4 - lb) lb la (T x) (c.src f.X) c0 (k1L f) (ktL f lb la) fun k => kpT f 4 (f.gg + k)
    ∀ (x : List (Out (Fin N.L0.c.n) (Fin 5 → Q) (Fin (32 + 1 + 5 - 1) → Q) O (List (List Q))) → Msg) (W : Bool → ∀ l, Z.La N (Y (x l)) → ℕ → Q), (∀ b l, Z.Bd N dX Rel (Y (x l)) (x l) (fix Q 32) p0 (W b l)) →
    ∀ (hs : List _ → _) (St : List _ → _) (n : ℕ) (φ), (∀ l, 0 ≤ φ l) → (∀ l, φ l ≤ 1) →
    let re := fun b => seq (fun l => Z.realA N dX pre Rel (Y (x l)) enc (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256)
      (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0 (fun a s => Et β (hank a s)) (x l) (W b l) (hs l) (St l)) n [] φ
    |re false - re true| ≤ 2 * √(n * (2 ^ (q.lk + lg q.nco) : ℕ) / 2 ^ 385) := by
  intro Z N c0 pre Rel Y x W B hs St n φ a0 a1
  rw [← (top_key β hO n _).2]
  exact MkG.abort_many (by omega) (fun a => (if_pos (a.2.trans_le (Nat.pow_le_pow_right two_pos dp))).trans (by simp)) (top_key β hO 0 0).1 x Y (fun _ => lz dK un h m k rfl)
    (fun x => hideL dK un h y m k hd dX L T x) W B hs St n φ a0 a1
#print axioms topA
end ReferenceVerifier
end TowerProofs
