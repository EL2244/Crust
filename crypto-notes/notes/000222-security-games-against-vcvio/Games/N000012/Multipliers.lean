import Statements
import Games.Layer.Table
import Games.Layer.Coins
/-! For note 000012 (polynomial multipliers), the algorithms have no coins and the oracle is a uniform function. The bounds hold
for all programs of the layer against the lazily sampled oracle. -/
open Sylvanite ENNReal PolyMultLevels Polynomial Module
open scoped Classical
namespace Games.N000012.Multipliers
variable {Tr Col Lab Ext Str Pos Inp Ans α β : Type}

/-- `Pr` is the probability under the uniform law. -/
theorem pr_eq [Fintype α] [Nonempty α] (E : α → Prop) :
    ENNReal.ofReal (PolyMultLevels.Pr E) = Sylvanite.Pr (PMF.uniformOfFintype α) E := by
  rw [Sylvanite.Pr, PMF.toOuterMeasure_uniformOfFintype_apply, PolyMultLevels.Pr,
    ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos), ofReal_natCast, ofReal_natCast, Fintype.card_subtype]
  rfl

/-- An algorithm of the note as a program. -/
def up : Alg Inp Ans α → Comp Inp (fun _ => Ans) α
  | .stop o => .pure o
  | .ask x k => .query x fun a => up (k a)

/-- A program as an algorithm of the note, every die showing 0. -/
def back : Dice Inp (fun _ => Ans) α → Alg Inp Ans α
  | .pure o => .stop o
  | .unif _ k => back (k 0)
  | .query x k => .ask x fun a => back (k a)

theorem up_back {c : Comp Inp (fun _ => Ans) α} {d} (h : Fix c d) : up (back d) = dice d := by
  induction h with
  | pure a => rfl
  | query q k k' _ ih => exact congrArg (Comp.query q) (funext ih)
  | sample p k b d _ ih => exact ih

theorem up_bind (p : Alg Inp Ans α) (f : α → Alg Inp Ans β) : up (p.bind f) = (up p).bind fun a => up (f a) := by
  induction p <;> simp_all [up, Alg.bind, Comp.bind]

/-- `Bound` is the query bound. -/
theorem bound_iff (p : Alg Inp Ans α) (n : ℕ) : p.prog.Bound n ↔ (up p).QBound n := by
  induction p generalizing n with
  | stop a => exact ⟨fun _ => .pure _ _, fun _ => trivial⟩
  | ask x k ih => cases n <;> simp [Alg.prog, Prog.Bound, up, cost_query, ih]

theorem fix_bind {c : Comp Inp (fun _ => Ans) α} {d} (h : Fix c d) {f : α → Comp Inp (fun _ => Ans) β} {n}
    (hc : (c.bind f).QBound n) : ((dice d).bind f).QBound n := by
  induction h generalizing n with
  | pure a => exact hc
  | query q k k' _ ih => exact cost_query.2 ⟨(cost_query.1 hc).1, fun r => ih r ((cost_query.1 hc).2 r)⟩
  | sample p k b d _ ih => exact ih (cost_sample.1 hc b)

/-- Passes a query on and lists it with its answer. -/
def listed (tag : Inp → Query Col Lab Str) (x : Inp) (l : PolyMultLevels.Log Col Lab Ext Str) :
    Comp Inp (fun _ => Lab × Ext) ((Lab × Ext) × PolyMultLevels.Log Col Lab Ext Str) :=
  .query x fun a => .pure (a, (tag x, a) :: l)

theorem eval_up (tag : Inp → Query Col Lab Str) (H : Inp → Lab × Ext) (p : Alg Inp (Lab × Ext) α) (l) :
    ((up p).sim (listed tag) l).eval H = PMF.pure (p.out H, p.prog.run tag H l) := by
  induction p generalizing l <;> simp_all [up, Comp.sim, Comp.eval, Comp.bind, listed, Alg.out, Alg.prog, Prog.run]

variable [Fintype Lab] [Fintype Ext] [Fintype Inp] [Nonempty Lab] [Nonempty Ext]

/-- The chance of an event of the output and the list of queries, against the random oracle. -/
noncomputable def chance (tag : Inp → Query Col Lab Str) (c : Comp Inp (fun _ => Lab × Ext) α)
    (E : α → PolyMultLevels.Log Col Lab Ext Str → Prop) : ℝ≥0∞ :=
  Sylvanite.Pr (rom (unif _) (c.sim (listed tag) [])) fun o => E o.1 o.2

/-- The note's probability is the chance against the random oracle. -/
theorem chance_up (tag : Inp → Query Col Lab Str) (p : Alg Inp (Lab × Ext) α) (E) :
    ENNReal.ofReal (PolyMultLevels.Pr fun H => E (p.out H) (p.prog.run tag H [])) = chance tag (up p) E := by
  simp only [pr_eq, chance, rom_eq_table, table_unif, Pr_eq_Ex, Ex_bind, eval_up, Ex_pure]

/-- A bound for all algorithms of the note, followed by `f`, holds for all programs. -/
theorem carry (tag : Inp → Query Col Lab Str) (f : α → Alg Inp (Lab × Ext) β) {E} {n : ℕ} {ε : ℝ}
    (h : ∀ p : Alg Inp (Lab × Ext) α, (p.bind f).prog.Bound n →
      (PolyMultLevels.Pr fun H => E ((p.bind f).out H) ((p.bind f).prog.run tag H [])) ≤ ε)
    (c : Comp Inp (fun _ => Lab × Ext) α) (hc : (c.bind fun a => up (f a)).QBound n) :
    chance tag (c.bind fun a => up (f a)) E ≤ ENNReal.ofReal ε := by
  obtain ⟨d, hd, le⟩ := exists_fix_seen (PMF.pure ()) id (fun _ q (u : _ × Sylvanite.Log Inp fun _ => Lab × Ext) =>
    ((listed tag q u.1).run (ro (unif _)) u.2).map fun o => (o.1.1, o.1.2, o.2)) (fun _ => ([], []))
    (g := fun _ o => Ex (((up (f o.1)).sim (listed tag) o.2.1).run (ro (unif _)) o.2.2) fun r => if E r.1.1 r.1.2 then 1 else 0)
    (fun _ _ => Ex_le_one _ fun _ => by split <;> simp) fun _ => c
  have b := ofReal_le_ofReal (h (back (d ())) (by rw [bound_iff, up_bind, up_back (hd ())]; exact fix_bind (hd ()) hc))
  rw [chance_up, up_bind, up_back (hd ())] at b
  refine le_trans ?_ b
  simpa only [chance, rom, Pr_eq_Ex, Ex_map, sim_bind, run_bind, Ex_bind, Ex_pure, run_sim (c := c), run_sim (c := dice (d ())), id] using le

/-- A bound on an event of the list of queries, for all algorithms of the note, holds for all programs. -/
theorem carry_log (tag : Inp → Query Col Lab Str) {E} {n : ℕ} {ε : ℝ}
    (h : ∀ p : Prog Inp (Lab × Ext), p.Bound n → (PolyMultLevels.Pr fun H => E (p.run tag H [])) ≤ ε)
    (c : Comp Inp (fun _ => Lab × Ext) α) (hc : c.QBound n) : chance tag c (fun _ => E) ≤ ENNReal.ofReal ε := by
  have e : ∀ c : Comp Inp (fun _ => Lab × Ext) α, (c.bind fun a => up (.stop a)) = c := fun c => by
    induction c <;> simp_all [Comp.bind, up]
  have := carry tag Alg.stop (E := fun _ => E) (fun p => h (p.bind Alg.stop).prog) c (by rw [e]; exact hc)
  rwa [e] at this

variable [Inhabited Col] {ε : ℝ} {n : ℕ}

/-- The non-interactive argument for any protocol and one tree. The program `c` is prover and verifier together, with `n` queries. -/
theorem general {π : Proto Tr} {reads : Tr → Set Pos} {acc : Tr → (Pos → Col) → Prop} {good : (Pos → Col) → Tr → Prop}
    (loc : ∀ tr U U', (∀ x ∈ reads tr, U x = U' x) → acc tr U → acc tr U') (h : ∀ U, π.RBR fun tr => acc tr U → good U tr)
    (fmt : π.Format Str (Lab × Ext)) (hε : 0 ≤ ε) (hg : π.Ground ε fmt) (path : Pos → List Bool) (tag : Inp → Query Col Lab Str)
    (c : Comp Inp (fun _ => Lab × Ext) α) (hc : c.QBound n) :
    chance tag c (fun _ log => ∃ root tr, Accepts log ⟨π, fmt⟩ path reads acc root tr ∧ ¬ good (descent log path root) tr) ≤
      ENNReal.ofReal (n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab)) :=
  carry_log tag (E := fun log => ∃ root tr, Accepts log ⟨π, fmt⟩ path reads acc root tr ∧ ¬ good (descent log path root) tr)
    (fun _ => noninteractive_general loc h fmt hε hg path tag) c hc

/-- The same for several trees. -/
theorem trees {π : IOP Tr} {reads : Tr → Set (ℕ × Pos)} {acc : Tr → (ℕ → Pos → Col) → Prop} {good : Tr → List (Pos → Col) → Prop}
    (loc : ∀ tr U U', (∀ q ∈ reads tr, U q.1 q.2 = U' q.1 q.2) → acc tr U → acc tr U')
    (h : (π.full []).RBR fun o => acc o.1 (o.2.getD · default) → good o.1 o.2)
    (fmt : π.clear.Format Str (Lab × Ext)) (hε : 0 ≤ ε) (hg : π.clear.Ground ε fmt) (root : Str → Lab) (path : Pos → List Bool)
    (tag : Inp → Query Col Lab Str) (c : Comp Inp (fun _ => Lab × Ext) α) (hc : c.QBound n) :
    chance tag c (fun _ log => ¬ Settled log root path ∨ ∃ roots tr, AcceptsTrees log root ⟨π, fmt, []⟩ path reads acc roots tr ∧
      ¬ good tr (roots.map (descent log path))) ≤ ENNReal.ofReal (n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab)) :=
  carry_log tag (E := fun log => ¬ Settled log root path ∨ ∃ roots tr, AcceptsTrees log root ⟨π, fmt, []⟩ path reads acc roots tr ∧
      ¬ good tr (roots.map (descent log path))) (fun _ => noninteractive_trees loc h fmt hε hg root path tag) c hc

/-- The same for several trees, with the verifier as a program that follows the prover `c`. -/
theorem program {π : IOP Tr} {reads : Tr → List (ℕ × Pos)} {acc : Tr → (ℕ → Pos → Col) → Prop} {good : Tr → List (Pos → Col) → Prop}
    (loc : ∀ tr U U', (∀ q ∈ reads tr, U q.1 q.2 = U' q.1 q.2) → acc tr U → acc tr U')
    (h : (π.full []).RBR fun o => acc o.1 (o.2.getD · default) → good o.1 o.2)
    (fmt : π.clear.Format Str (Lab × Ext)) (hε : 0 ≤ ε) (hg : π.clear.Ground ε fmt) (root : Str → Lab) (path : Pos → List Bool)
    (tag : Inp → Query Col Lab Str) (c : Comp Inp (fun _ => Lab × Ext) (Argument Tr Str Col Lab Pos)) :
    let game := c.bind fun pf => up (verify root ⟨π, fmt, []⟩ tag path reads acc pf)
    game.QBound n → chance tag game (fun o log => ∃ roots tr, o = some (roots, tr) ∧ ¬ good tr (roots.map (descent log path))) ≤
      ENNReal.ofReal (n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab)) :=
  carry tag (verify root ⟨π, fmt, []⟩ tag path reads acc)
    (E := fun o log => ∃ roots tr, o = some (roots, tr) ∧ ¬ good tr (roots.map (descent log path)))
    (noninteractive_program loc h fmt hε hg root path tag) c

/-- The running example, with prover and verifier in `c`: the array read off the list of queries has the claimed value, except with this chance. -/
theorem worked_example {B K F I : Type} [Field B] [Field K] [Field F] [Algebra B K] [Algebra B F] [Fintype K] [Fintype I] {Dom : Finset B}
    (hK : Fintype.card K = 2 ^ 64) (hF : finrank B F = 4) (hn : Dom.card = 230685) (hL : Fintype.card Lab = 2 ^ 256) (σ : Split B B I 18)
    {Xb : Fin 106 → K[X]} (hX : IsBasis Xb) {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B ζ) (A : Solver 414 105 Dom (Fin 211) Unit)
    (pr : Projection B 23) (path : Dom → List Bool) (tag : Inp → Query (ExampleColumn B K) Lab (ExampleString B K F))
    (c : Comp Inp (fun _ => Lab × ExampleBits) α) (hc : c.QBound n) :
    letI : Inhabited (ExampleColumn B K) := ⟨0⟩
    chance tag c (fun _ log => ∃ root tr, ExampleAccepts σ Z Xb path log root tr ∧
      let p := tr.state (exampleSeeds Xb) Prod.fst Prod.snd (descent log path root)
      ¬ ExampleValue σ tr.st fun j => pr.pr (σ.cmpRat (A.fracs p.U p.S j.1) j.2)) ≤ ENNReal.ofReal (n / 2 ^ 128 + 3 * n ^ 2 / 2 ^ 257) :=
  letI : Inhabited (ExampleColumn B K) := ⟨0⟩
  carry_log tag (E := fun log => ∃ root tr, ExampleAccepts σ Z Xb path log root tr ∧
      let p := tr.state (exampleSeeds Xb) Prod.fst Prod.snd (descent log path root)
      ¬ ExampleValue σ tr.st fun j => pr.pr (σ.cmpRat (A.fracs p.U p.S j.1) j.2))
    (fun _ => example_noninteractive hK hF hn hL σ hX hZ A pr path tag) c hc

end Games.N000012.Multipliers
