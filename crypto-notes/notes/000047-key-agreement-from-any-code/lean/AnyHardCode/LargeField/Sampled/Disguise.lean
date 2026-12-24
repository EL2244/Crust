import AnyHardCode.Protocol.Parallel.Sampled

/-! # An eavesdropper on a sum of keys is an eavesdropper on each of them

To attack one session, simulate the others, show Eve the whole transcript, and add their keys to her answer. A solver can do
this by itself, so it needs to call only the original Eve. -/

noncomputable section
namespace AnyHardCode.Sampled
open Complexity Cryptography Parallel

/-- A disguise turns a transcript into one that Eve understands, together with a bit to be added to her answer. -/
abbrev Disguise : Type := List Word → Law (List Word × F2)

/-- The eavesdropper who puts on the disguise and calls `E`. -/
def Disguise.eve (f : Disguise) (E : Eve) : Eve := fun t => (f t).bind fun q => (E q.1).map (· + q.2)

/-- Adds the stored bit to the answer at the front of the memory. -/
def restore (w : Word) : Word := if w = [] then [] else xor (w.headD false) (w.tail.headD false) :: w.tail.tail

/-- The solver that puts on the disguise, and stores the bit. -/
def Disguise.solver {O : Type} (f : Disguise) (M : Solver O) : Solver O where
  step w := (M.step (restore w)).bind fun r => (f r.2).map fun q => (decide (q.2 = 1) :: r.1, q.1)
  vertices := M.vertices
  graphs w := M.graphs (restore w)
  finish w π := M.finish (restore w) π

theorem Disguise.memory_solver {O : Type} (f : Disguise) (M : Solver O) (E : Eve) :
    ∀ N, M.memory (f.eve E) N = ((f.solver M).memory E N).map restore
  | 0 => rfl
  | N + 1 => by
    rw [Solver.memory, Solver.memory, memory_solver f M E N]
    refine Law.ext' fun φ => ((f.solver M).memory E N).ex_congr fun w => (M.step (restore w)).ex_congr fun r =>
      (f r.2).ex_congr fun q => (E q.1).ex_congr fun u => ?_
    exact congrArg (fun b => φ (b :: r.1))
      ((by decide : ∀ u v : F2, decide (u + v = 1) = xor (decide (u = 1)) (decide (v = 1))) u q.2)

theorem Disguise.run_solver {O : Type} (f : Disguise) (M : Solver O) (E : Eve) (iso : IsoFinder) (N : ℕ) :
    (f.solver M).run E iso N = M.run (f.eve E) iso N := by
  rw [Solver.run, Solver.run, f.memory_solver]
  rfl

/-- A solver that puts on an efficient disguise is still efficient. -/
theorem Disguise.isUniform_solver {I : Type} [Coded I] {O : I → Type} [∀ i, Coded (O i)] {f : I → Disguise}
    {M : ∀ i, Solver (O i)} (hf : PPT f) (hM : Solver.IsUniform M) : Solver.IsUniform fun i => (f i).solver (M i) where
  step := ppt_iff.2 (by dsimp only [solver]; polytime [hM.step.call, hf.call])
  graphs := efficient_iff.2 (hM.graphs.call ptree_ext (by polytime))
  finish := efficient_iff.2 (hM.finish.call₂ ptree_ext (by polytime) (PTime.snd .var))
  short := by
    obtain ⟨c, short⟩ := hM.short
    have hL : PTime enc fun i : I => (codeLength i + 1) ^ c := by polytime
    obtain ⟨L', hL', short'⟩ := exists_short_outcomes (e := enc)
      (fun i (t : {t : List Word // codeLength t ≤ (codeLength i + 1) ^ c}) => f i t.1) (hf.call ptree_ext (.subtypeVal .var))
      ⟨_, hL.pbound, fun _ t => (codeLength_eq t.1).ge.trans t.2⟩
    refine ((hL.addNat hL').addNat (.const 3)).pbound.imp fun c' le i w => ?_
    simp only [solver, Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨⟨memory, t⟩, drawn, ⟨t', u⟩, disguised, rfl⟩
    have first := short i _ _ drawn
    rw [Length.pair] at first
    have second := short' i ⟨t, by omega⟩ _ disguised
    have bit := (by decide : ∀ b : Bool, codeLength b ≤ 3) (decide (u = 1))
    have total := le i
    simp only [Length.pair, Length.cons, ← codeLength_eq] at second total ⊢
    omega

variable {Ω : Type} [Coded Ω] {R : ℕ} (ω : Ω) (P : Fin R → BitAgreement) (L : ℕ)

/-- The transcript is put in place `k`, among simulated sessions of the other protocols. -/
def among (k : Fin R) : Disguise := fun t =>
  (Law.pi fun j => sessions (P j)).map fun o => (combine ω L fun j => if j = k then (t, 0, 0) else o j).written.target

/-- Eve's advantage on the sum of the keys, given Alice's first message. -/
def advantageGiven (E : Eve) : ℝ :=
  E.success ((Law.pi fun j => sessions (P j)).map fun o => (combine ω L o).written.target) - 1 / 2

theorem advantageGiven_le (E : Eve) : advantageGiven ω P L E ≤ 1 :=
  (sub_le_self _ (by norm_num)).trans (Law.ex_le_const _ fun _ => Law.pr_le_one ..)

theorem advantage_among (k : Fin R) (E : Eve) : ((among ω P L k).eve E).advantage (P k) = advantageGiven ω P L E := by
  rw [Eve.advantage_eq, advantageGiven]
  simp only [Eve.success, Disguise.eve, among, Law.ex_map, Law.pr_bind, Law.pr_map]
  rw [Law.ex_comm]
  refine congrArg (· - _) (Eq.trans ?_ (Law.ex_pi_update _ k _).symm)
  refine Law.ex_congr _ fun o => Law.ex_congr _ fun own => ?_
  have transcripts : (fun j => (if j = k then (own.1, 0, 0) else o j).1) = fun j => (Function.update o k own j).1 :=
    funext fun j => by rw [Function.update_apply]; split_ifs <;> rfl
  have keys : ∑ j, (Function.update o k own j).2.2 = ∑ j, (if j = k then (own.1, 0, 0) else o j).2.2 + own.2.2 := by
    simpa [Fintype.sum_eq_sum_compl_add k] using Finset.sum_congr rfl fun j other => by simp_all
  simp only [Session.target, Session.written, combine, transcripts, keys, CharTwo.add_eq_iff_eq_add, add_comm own.2.2]

omit [Coded Ω] in
/-- The errors add. -/
theorem pr_fails_combined (setup : Law Ω) (P : Ω → Fin R → BitAgreement) {ε : ℝ}
    (h : ∀ ω ∈ setup.support, ∀ k, (P ω k).error ≤ ε) : (combined setup P L).pr Session.Fails ≤ R * ε := by
  refine setup.ex_le_const_support fun ω hω => ?_
  have union := (Law.pi fun k => sessions (P ω k)).pr_exists_le_card_mul_const (E := fun k o => (o k).Fails)
    fun k => (Law.pr_pi_apply (fun k => sessions (P ω k)) k Session.Fails).trans_le (h ω hω k)
  rw [Fintype.card_fin] at union
  refine le_trans (Law.pr_mono _ (E := fun o => (combine ω L o).Fails) fun o fails => ?_) union
  exact not_forall.1 fun same => fails (by simp only [combine, same])

end AnyHardCode.Sampled
