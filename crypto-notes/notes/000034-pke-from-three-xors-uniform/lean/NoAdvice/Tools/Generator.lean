import NoAdvice.Tools.GeneratorView

/-! # The quadratic generator is pseudorandom

The reduction's table is the generator's expression, applied to a view that looks uniform, plus a uniform table times
the sum of the hidden bit and the reduction's guess. So whoever tells the generator from uniform predicts the hidden
bit. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical
open Quad hiding Item

/-! ## Facts that involve no algorithm -/
section Exact
variable {X W Cm Jx : Type} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Cm] [Fintype Jx] {T : Setting X W Cm Jx}

omit [DecidableEq X] in
/-- Our runs are runs in the sense of the reduction, which names a gate by its item and its number. -/
theorem IsRun.named {rank : Jx → ℕ} {win : Quad.Item W Cm → Finset X} {r : Run (wiring (Quad.Item W Cm) rank) X W}
    (h : IsRun win r) : Runs win (fun g => rank g.2) r.1 r.2.1 r.2.2.1 r.2.2.2 where
  left_mem g := (h.left g).mem
  left_input g p := by_contra fun ne => nomatch (h.left g).input p ne
  left_gate g g' ne := ⟨Option.some.inj ((h.left g).gate g' ne).1, ENat.natCast_lt_natCast.1 ((h.left g).gate g' ne).2⟩
  right_mem g := (h.right g).mem
  right_gate g g' := by_contra fun ne => nomatch ((h.right g).gate g' ne).1
  last_mem i := (h.last i).mem
  last_gate i g ne := Option.some.inj ((h.last i).gate g ne).1
  input := h.input
  gate := h.gate
  gate_mem g := h.val_mem (.inr g)
  out_eq := h.out
  out_mem := h.out_mem

/-- The generator's expression in the view v, with the first word and the cofactors u, plus t times the last cell. -/
def expression (t : F2) (v : T.View) (u : T.U × ∀ l, T.Ξ l) : Table X := Setting.output t u.1 (fun l => u.2 l) v

/-- When the guess has the error t, the reduction's table is distributed like this expression. The first word and the
cofactors absorb the remainders of the tools, which nobody has to compute. -/
theorem law_table (m : Quad.Print T 0 1) (good : T.Good) {κ c val out} (run : Runs T.w.item m.rank κ c val out)
    (t : F2) :
    (law fun p : (∀ i, F2 × F2 → Bl (T.w.item i)) × m.Coins × T.U × ∀ l, T.Ξ l =>
      m.table (c m.v₀ + t) p.2.2.1 (fun l => p.2.2.2 l) p.2.1 (κ, plantPair (·.1) c out fun i b => p.1 i b)) =
    (law fun p : m.Coins × (∀ i, F2 × F2 → Bl (T.w.item i)) =>
      m.view val p.1 (κ, plantPair (·.1) c out fun i b => p.2 i b)).bind fun v => law (expression t v) := by
  rw [law_left_comm, ← law_equiv (Equiv.prodAssoc ..), law_prod, law_bind]
  refine Law.bind_congr _ fun p => ?_
  obtain ⟨ρ, ζ, eq⟩ := m.identity good run p.1 (E := plantPair (·.1) c out fun i b => p.2 i b) (fun i b => by
    unfold plantPair
    split_ifs
    exacts [run.out_mem i, (p.2 i b).2]) fun i => ite_eq_left rfl
  refine Eq.trans (law_congr fun u => ?_) (law_comp (law_add_right (ρ, ζ)) _)
  simp only [expression, Equiv.prodAssoc_apply, eq, add_add_cancel_left, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Submodule.coe_add]

variable (T) in
theorem law_expression (t : F2) :
    (law fun p : T.views × T.U × ∀ l, T.Ξ l => Setting.output t p.2.1 (fun l => p.2.2 l) (p.1 : T.View)) =
      (unifOn T.views).bind fun v => law (expression t v) := by
  rw [law_prod, unifOn, law_bind]
  rfl

end Exact

/-! ## The reduction -/

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {X W Cm Jx : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, DecidableEq (X a)] [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (Cm a)] [∀ a, Fintype (Cm a)]
  [∀ a, Coded (Jx a)] [∀ a, Fintype (Jx a)] {T : ∀ a, Setting (X a) (W a) (Cm a) (Jx a)} [∀ a, SettingCodes (T a)]

/-- Since the hidden bit is unpredictable, the expressions for a right and for a wrong guess look alike. -/
theorem PrintHides.guesses {m : ∀ a, Quad.Print (T a) 0 1} [∀ a, PrintCodes (m a)] (h : PrintHides e m)
    (hm : UPrint e m) (good : ∀ a, (T a).Good) {rank : ∀ a, Jx a → ℕ} (ranks : ∀ a, (m a).rank = fun g => rank a g.2)
    (hard : HardRuns e (fun a => wiring (Quad.Item (W a) (Cm a)) (rank a)) (fun a => (T a).w.item) (fun _ i => i.1)
      fun a => (m a).v₀) :
    Secure e (fun a => (unifOn (T a).views).bind fun v => law (expression 0 v))
      fun a => (unifOn (T a).views).bind fun v => law (expression 1 v) := by
  unpack_print hm
  have hT := hm.setting
  have letters := hT.opening.letters.sum (hT.norm.letters.sum (hT.letters.sum hT.copy.letters))
  refine hard.secure
    (fun a (θ : (m a).Coins × (T a).U × ∀ l, (T a).Ξ l) z b => (m a).table b θ.2.1 (fun l => θ.2.2 l) θ.1 z)
    (fun a t => (unifOn (T a).views).bind fun v => law (expression t v)) (.prod (by ptime) hT.words) (by ptime)
    fun t => ?_
  -- On every run the view looks uniform, and the reduction's table is the expression in the view.
  have run := (Extends.val (e := ext e fun a => Run (wiring (Quad.Item (W a) (Cm a)) (rank a)) (X a) (W a))
    (c := fun r => IsRun (T r.1).w.item r.2)).trans .fst
  have named (r : {r : Σ a, Run (wiring (Quad.Item (W a) (Cm a)) (rank a)) (X a) (W a) // IsRun (T r.1).w.item r.2}) :
      Runs (T r.1.1).w.item (m r.1.1).rank r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 r.1.2.2.2.2 := ranks r.1.1 ▸ r.2.named
  have near := (h.along run).view (hm.pull _ run.code) (fun r => good r.1.1) named (by ptime) (by ptime) (by ptime)
    (by ptime)
  have applied := near.random_map (fun r => expression (T := T r.1.1) t) (hT.words.pull _ run.code)
    (by unfold expression; ptime)
  have table (r) := law_table _ (good _) (named r) t
  exact applied.congr table fun _ => rfl

/-- **The quadratic generator** (Proposition 18.2). Let the windows of the setting T be computed and satisfy the
inclusions of Three XORs. If its four tools are secure and there are hard runs, then a uniform first word plus the
products of pairs of uniform words looks like a uniform table. -/
theorem secure_words [∀ a, Nonempty (Cm a)] {cap : α → ℕ} (hT : USetting e T) (good : ∀ a, (T a).Good)
    (opening : SecureOpen e fun a => (T a).opening) (norm : SecureCopy e fun a => (T a).norm)
    (share : SecureShare e fun a => (T a).share) (copy : SecureCopy e fun a => (T a).copy) (runs : HasRuns e X W Jx cap)
    (few : ∀ a, Fintype.card (Quad.Item (W a) (Cm a)) ≤ cap a) :
    LooksUniform e fun a (t : ∀ o, (T a).words o) =>
      (t none : Table (X a)) + ∑ π, (t (some (π, 0)) : Table (X a)) * t (some (π, 1)) := by
  obtain ⟨ν, k₁, hν, h₁⟩ := opening
  obtain ⟨μ, k₂, hμ, h₂⟩ := norm
  obtain ⟨σ, k₃, hσ, h₃⟩ := share
  obtain ⟨χ, k₄, hχ, h₄⟩ := copy
  have bits := hT.bits
  have gates := hT.gates
  have comps := hT.normComp.listed
  obtain ⟨j₀, hj, -⟩ := PDec.exists_ptime (p := fun _ _ => True) comps (.const True)
    fun _ => ⟨Classical.arbitrary _, trivial⟩
  obtain ⟨rank, v₀, hrank, hv, hard⟩ := runs .refl (fun a => (T a).w.item) (fun _ i => i.1) hT.item (by ptime) few
  let m (a) : Quad.Print (T a) 0 1 := ⟨ν a, μ a, σ a, χ a, fun g => rank a g.2, v₀ a, j₀ a⟩
  let codes (a) : PrintCodes (m a) := { k₁ := k₁ a, k₂ := k₂ a, k₃ := k₃ a, k₄ := k₄ a }
  have hides : PrintHides e m := ⟨h₁, h₂, h₃, h₄⟩
  have near := hides.guesses ⟨hT, hν, hμ, hσ, hχ, by dsimp only [m]; ptime, hv, hj⟩ good (rank := rank)
    (fun _ => rfl) hard
  exact near.congr (fun a => Setting.law_output_zero.symm.trans (law_expression (T a) 0))
    fun a => Setting.law_output_one.symm.trans (law_expression (T a) 1)

end NoAdvice
