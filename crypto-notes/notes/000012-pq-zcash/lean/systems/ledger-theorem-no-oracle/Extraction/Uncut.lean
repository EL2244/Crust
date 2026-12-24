import Extraction.SupplyAuthority
/-! Infinite tapes: the probability space of the tapes, and the all-witnesses and ledger theorems for the uncut programs. -/
open Finset BigOperators Classical MeasureTheory Filter ENNReal
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems

/-- A law as a measure. -/
noncomputable def Law.measure {α : Type} [Fintype α] [MeasurableSpace α] (μ : Law α) : Measure α :=
  ∑ a, ENNReal.ofReal (μ.w a) • Measure.dirac a
theorem Law.measure_single {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Law α) (a : α) :
    μ.measure {a} = ENNReal.ofReal (μ.w a) := by
  simp [Law.measure, Set.indicator_apply]
instance {α : Type} [Fintype α] [MeasurableSpace α] (μ : Law α) : IsProbabilityMeasure μ.measure :=
  ⟨by simp [Law.measure, ← ENNReal.ofReal_sum_of_nonneg fun a _ => μ.nonneg a, μ.total]⟩
instance {Qry Ans : Type} (t : Tree Qry Ans) : MeasurableSpace t.Run := ⊤
instance {Qry Ans : Type} (t : Tree Qry Ans) : DiscreteMeasurableSpace t.Run := ⟨fun _ => trivial⟩

theorem filt_fail_append {Ω V : Type} (val : Ω → Option V) (K : ℕ) (u : V) (U : Finset V) (l' l : List Ω) :
    ∀ S, filt val K u S l = .fail U → filt val K u S (l ++ l') = .fail U := by
  induction l with
  | nil => intro S h; simp only [filt] at h; split_ifs at h with c; cases l' <;> simpa [filt, c] using h
  | cons a l ih => intro S h; simp only [filt, List.cons_append] at h ⊢; split_ifs at h ⊢; exacts [h, ih _ h]

namespace MainLine
variable {S : Sys} (M : MainLine S)
/-- A point holds the main run (index none) and draw j of the tape of s (index (s, j)). -/
abbrev Point := Option (M.Fork × ℕ) → M.Run
/-- All coordinates are independent. -/
noncomputable def PP : Measure M.Point :=
  Measure.infinitePi fun i => (i.elim M.law fun x => M.t.draw S.oracle x.1).measure
instance : IsProbabilityMeasure M.PP := by unfold PP; infer_instance
/-- The first n draws of every tape. -/
def cut (n : ℕ) (ω : M.Point) : M.Tapes := fun s => List.ofFn fun j : Fin n => ω (some (s, j))
/-- An event holds for the uncut program if it holds for all long enough cuts. -/
def Ev (A : M.Run → M.Tapes → Prop) : Set M.Point := {ω | ∀ᶠ n in atTop, A (ω none) (M.cut n ω)}
/-- The mean of a count for the uncut program. -/
noncomputable def MeanU (f : M.Run → M.Tapes → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, liminf (fun n => ENNReal.ofReal (f (ω none) (M.cut n ω))) atTop ∂M.PP

def proj (n : ℕ) (ω : M.Point) : M.Run × (M.Fork → Fin n → M.Run) := (ω none, fun s j => ω (some (s, j)))
theorem proj_meas (n : ℕ) : Measurable (M.proj n) := by unfold proj; fun_prop
theorem proj_law (n : ℕ) (x) : M.PP (M.proj n ⁻¹' {x}) = ENNReal.ofReal ((M.space n).w x) := by
  let e : Option (M.Fork × Fin n) ↪ Option (M.Fork × ℕ) := ((Function.Embedding.refl _).prodMap Fin.valEmbedding).optionMap
  let v : Option (M.Fork × Fin n) → M.Run := fun i => i.elim x.1 fun y => x.2 y.1 y.2
  have h1 : M.proj n ⁻¹' {x} = Set.pi (univ.map e) fun i => {a | ∀ i', e i' = i → a = v i'} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_setOf_eq]
    constructor
    · rintro rfl _ _ (_ | y) rfl <;> rfl
    · intro h
      exact Prod.ext (h _ (mem_map_of_mem e (mem_univ none)) none rfl)
        (funext fun s => funext fun j => h _ (mem_map_of_mem e (mem_univ (some (s, j)))) (some (s, j)) rfl)
  have h2 : ∀ i, {a | ∀ i', e i' = e i → a = v i'} = {v i} := fun i => by ext a; simp
  rw [h1, PP, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete, prod_map]
  simp only [h2, Law.measure_single]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => Law.nonneg _ _, Fintype.prod_option, Fintype.prod_prod_type]
  rfl
theorem lint (n : ℕ) {f : M.Run → M.Tapes → ℝ} (f0 : ∀ H tp, 0 ≤ f H tp) :
    Measurable (fun ω : M.Point => ENNReal.ofReal (f (ω none) (M.cut n ω))) ∧
    ∫⁻ ω, ENNReal.ofReal (f (ω none) (M.cut n ω)) ∂M.PP = ENNReal.ofReal (M.Mean n f) := by
  let g : M.Run × (M.Fork → Fin n → M.Run) → ℝ≥0∞ := fun x => ENNReal.ofReal (f x.1 fun s => List.ofFn (x.2 s))
  have gm : Measurable g := Measurable.of_discrete
  refine ⟨gm.comp (M.proj_meas n), (lintegral_map gm (M.proj_meas n)).symm.trans ?_⟩
  rw [lintegral_fintype, Mean, Law.E, ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (Law.nonneg _ _) (f0 _ _)]
  refine sum_congr rfl fun x _ => ?_
  rw [Measure.map_apply (M.proj_meas n) (measurableSet_singleton x), proj_law, ENNReal.ofReal_mul (Law.nonneg _ _), mul_comm]
theorem real_cut (n : ℕ) (A : M.Run → M.Tapes → Prop) : M.PP.real {ω | A (ω none) (M.cut n ω)} = M.Pr n A := by
  have m : MeasurableSet {ω : M.Point | A (ω none) (M.cut n ω)} :=
    M.proj_meas n (MeasurableSet.of_discrete (s := {x : M.Run × (M.Fork → Fin n → M.Run) | A x.1 fun s => List.ofFn (x.2 s)}))
  rw [Measure.real, ← lintegral_indicator_one m, Pr, ← ENNReal.toReal_ofReal (r := M.Mean n _)
    (Law.E_nonneg _ fun _ => ind_nonneg _), ← (M.lint n fun _ _ => ind_nonneg _).2]
  refine congrArg _ (lintegral_congr fun ω => ?_)
  by_cases h : A (ω none) (M.cut n ω) <;> simp [ind, h]
theorem MeanU_le {f : M.Run → M.Tapes → ℝ} (f0 : ∀ H tp, 0 ≤ f H tp) {c : ℝ} (h : ∀ n, M.Mean n f ≤ c) :
    M.MeanU f ≤ ENNReal.ofReal c :=
  (lintegral_liminf_le fun n => (M.lint n f0).1).trans (liminf_le_of_frequently_le' (.of_forall fun n =>
    (M.lint n f0).2.trans_le (ENNReal.ofReal_le_ofReal (h n))))
theorem Ev_le {A : M.Run → M.Tapes → Prop} {c : ℝ} (h : ∀ n, M.Pr n A ≤ c) : M.PP.real (M.Ev A) ≤ c := by
  have e : M.Ev A = ⋃ N, {ω | ∀ n ≥ N, A (ω none) (M.cut n ω)} := by ext ω; simp [Ev]
  have c0 : 0 ≤ c := le_trans (Law.E_nonneg _ fun _ => ind_nonneg _) (h 0)
  have mono : Monotone fun N : ℕ => {ω : M.Point | ∀ n ≥ N, A (ω none) (M.cut n ω)} :=
    fun a b hab ω h n hn => h n (hab.trans hn)
  rw [e, Measure.real, mono.measure_iUnion]
  refine ENNReal.toReal_le_of_le_ofReal c0 (iSup_le fun N => le_trans (b := M.PP {ω | A (ω none) (M.cut N ω)})
    (measure_mono fun ω h => h N le_rfl) ?_)
  rw [← ofReal_measureReal, real_cut]; exact ENNReal.ofReal_le_ofReal (h N)

/-- A holds on longer tapes once it holds. -/
def Stable (A : M.Run → M.Tapes → Prop) : Prop := ∀ H tp tp', (∀ s, tp s <+: tp' s) → A H tp → A H tp'
theorem cut_prefix {n m : ℕ} (h : n ≤ m) (ω : M.Point) (s : M.Fork) : M.cut n ω s <+: M.cut m ω s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, (List.ofFn_add (f := fun j : Fin (n + k) => ω (some (s, j)))).symm⟩
theorem Stable.sub {M : MainLine S} {A} (h : M.Stable A) (n : ℕ) : {ω | A (ω none) (M.cut n ω)} ⊆ M.Ev A :=
  fun ω a => eventually_atTop.mpr ⟨n, fun _ hm => h _ _ _ (M.cut_prefix hm ω) a⟩
theorem Stable.le {M : MainLine S} {A B} (h : M.Stable A) (hB : ∀ H tp, A H tp → B H tp) (n : ℕ) :
    M.Pr n A ≤ M.PP.real (M.Ev B) :=
  (M.real_cut n A).symm.trans_le (measureReal_mono ((h.sub n).trans fun _ h => h.mono fun _ => hB _ _))

/-- Once Ext has returned something for π, longer tapes change neither its reading nor its output. -/
theorem Ext_stable {H : M.Run} {tp tp' : M.Tapes} {π : S.Proof} (hπ : π ∈ M.Out H) (hp : ∀ s, tp s <+: tp' s)
    (h : M.Ext H tp π ≠ .nothing) : M.Ext H tp' π = M.Ext H tp π := by
  obtain ⟨s, hs, -⟩ := M.node_spec hπ 0 (Nat.zero_le _)
  obtain ⟨hat, h0⟩ := M.at_of_node hπ (Nat.zero_le _) hs
  simp only [Ext, hs, Option.elim_some] at h ⊢
  obtain ⟨x, hx⟩ := hp s
  rw [← hx]
  generalize tp s = l at h ⊢
  have new : ∀ l j, j < M.reads s π l →
      j < l.length ∧ ¬ π.pos ⊆ opened (M.val s) (M.posAt s) (π.val 0) (l.take j) := by
    intro l j hj
    unfold reads at hj
    rw [← hat.pos] at hj ⊢
    obtain ⟨h1, u, hv, -, hn⟩ := new_of_lt_eReads _ _ _ _ H (h0 ▸ hat.val) (hat.pos ▸ (S.iop π.id).pos_ne _) _ _ hj
    obtain rfl : u = π.val 0 := Option.some.inj (hv.symm.trans (h0 ▸ hat.val))
    exact ⟨h1, hn⟩
  have c : filt (M.val s) (S.K π.id 0) (π.val 0) ∅ (l.take (M.reads s π l)) = .pass ∧
      π.pos ⊆ opened (M.val s) (M.posAt s) (π.val 0) (l.take (M.reads s π l)) := by
    by_contra hc; exact h (if_neg hc)
  have le : M.reads s π l ≤ l.length := not_lt.mp fun hc => lt_irrefl _ (new l _ hc).1
  have pass : filt (M.val s) (S.K π.id 0) (π.val 0) ∅ (l ++ x) = .pass := by
    rw [pass_iff, ← List.take_append_drop (M.reads s π l) l, List.append_assoc, lst_append]
    exact sub_lst _ _ _ _ ((pass_iff _ _ _ _).mp c.1)
  have e : M.reads s π (l ++ x) = M.reads s π l := by
    refine le_antisymm (not_lt.mp fun hc => (new _ _ hc).2 (by rw [List.take_append_of_le_length le]; exact c.2))
      (not_lt.mp fun hc => ?_)
    rcases eReads_spec _ _ (M.posAt s) _ π.pos _ pass with h1 | h1
    · exact (new _ _ hc).2 (by rw [← List.take_append_of_le_length (l₂ := x) (hc.le.trans le)]; exact h1)
    · have : M.reads s π (l ++ x) = l.length + x.length := h1.trans List.length_append
      omega
  rw [e, List.take_append_of_le_length le]
theorem ExtOk_stable : M.Stable M.ExtOk := by
  rintro H tp tp' hp (⟨π, hπ, x, h, c⟩ | h)
  · exact Or.inl ⟨π, hπ, x, (M.Ext_stable hπ hp (by simp [h])).trans h, c⟩
  · refine Or.inr fun π hπ => (h π hπ).imp fun w hw => ⟨(M.Ext_stable hπ hp (by simp [hw.1])).trans hw.1, hw.2⟩
theorem FWin_stable (id : S.Ty) (i : ℕ) : M.Stable (M.FWin id i) := by
  rintro H tp tp' hp ⟨π, hπ, e, U, h⟩
  refine ⟨π, hπ, e, U, ?_⟩
  unfold Fil at h ⊢
  cases hs : M.node H π i with
  | none => simp [hs] at h
  | some s =>
    obtain ⟨x, hx⟩ := hp s
    simp only [hs, Option.elim_some, ← hx] at h ⊢
    exact filt_fail_append _ _ _ _ _ _ _ h
theorem ExtBrk_stable (b : Break S M.Run) {H : M.Run} {tp tp' : M.Tapes} (hp : ∀ s, tp s <+: tp' s)
    (h : ∀ π ∈ M.Out H, M.Ext H tp π ≠ .nothing) : M.ExtBrk b H tp' = M.ExtBrk b H tp := by
  have e1 : M.wits H tp' = M.wits H tp := funext fun π => by
    unfold wits; split_ifs with hπ
    exacts [by rw [M.Ext_stable hπ hp (h π hπ)], rfl]
  have e2 : (fun x => Coll S.h x ∧ ∃ π ∈ M.Out H, M.Ext H tp' π = .coll x) =
      fun x => Coll S.h x ∧ ∃ π ∈ M.Out H, M.Ext H tp π = .coll x := funext fun x => propext
    (and_congr_right fun _ => exists_congr fun π => and_congr_right fun hπ => by rw [M.Ext_stable hπ hp (h π hπ)])
  unfold ExtBrk
  rw [e1]
  exact congrArg (fun p : S.Str × S.Str → Prop => if h : ∃ x, p x then b.emb h.choose else b.brk H (M.wits H tp)) e2

/-- The extractor's failure probability, infinite tapes. -/
theorem all_witness_uncut : M.PP.real (M.Ev M.ExtOk)ᶜ ≤
    S.sumKinds fun id i => S.K id i * (S.iop id).ε i * M.N id i + M.PP.real (M.Ev (M.FWin id i)) := by
  refine _root_.le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (M.draws / η)
  have n0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  refine (measureReal_mono (Set.compl_subset_compl.mpr (M.ExtOk_stable.sub (n + 1)))).trans
    ((M.real_cut (n + 1) fun H tp => ¬ M.ExtOk H tp).trans_le ((M.all_witness_error (n + 1) n.succ_pos).trans (add_le_add
      (S.sumKinds_mono fun id i _ => add_le_add le_rfl ((M.FWin_stable id i).le (fun _ _ => fun h => h) _)) ?_)))
  rw [div_le_iff₀ n0]; rw [div_lt_iff₀ hη] at hn; push_cast; nlinarith
end MainLine

namespace Game
variable {S : Sys} {t : Tree S.Query S.Ans} (G : Game S t)
/-- The hypotheses of ledger_uncut, with work factors for the uncut finders: success ≤ mean time / W. -/
structure Hyp (b : Break S t.Run) (Q : ℕ) (κ T Wc m : ℝ) (W : S.Ty → ℕ → ℝ) : Prop extends G.Params Q κ T Wc m W where
  W0 : ∀ id i, 0 < W id i
  Wc0 : 0 < Wc
  hW : ∀ id, ∀ i ≤ (S.iop id).last, G.line.PP.real (G.line.Ev (G.line.FWin id i)) ≤
    T * (G.line.MeanU fun H tp => G.line.FRuns id i H tp).toReal / W id i
  hWc : G.line.PP.real (G.line.Ev fun H tp => b.Solved (G.line.ExtBrk b H tp)) ≤ T * (G.line.MeanU G.line.ExtBrkTime).toReal / Wc

theorem up {f : G.line.Run → G.line.Tapes → ℝ} {T c w : ℝ} (T0 : 0 ≤ T) (f0 : ∀ H tp, 0 ≤ f H tp)
    (hc : ∀ n, G.line.Mean n f ≤ c) (w0 : 0 < w) : T * (G.line.MeanU f).toReal / w ≤ T * c / w :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal
    (le_trans (Law.E_nonneg _ fun _ => f0 _ _) (hc 0)) (G.line.MeanU_le f0 hc)) T0) w0.le
theorem assemble_uncut (b : Break S t.Run) (Win Short : t.Run → Prop) (hw : G.Witnessed b Win Short)
    {Q : ℕ} {κ T Wc m Δ : ℝ} {W : S.Ty → ℕ → ℝ} (h : G.Params Q κ T Wc m W) (Wc0 : 0 < Wc)
    (hδ : ∀ n, S.sumKinds (fun id i => G.line.Pr n (G.line.FWin id i)) ≤
      S.sumKinds (fun id i => T * (1 + S.K id i * G.line.N id i) / W id i) + Δ)
    (hWc : G.line.PP.real (G.line.Ev fun H tp => b.Solved (G.line.ExtBrk b H tp)) ≤
      T * (G.line.MeanU G.line.ExtBrkTime).toReal / Wc) :
    G.line.law.P Win ≤ κ + Q / Fintype.card S.Link + G.line.law.P Short +
      G.line.PP.real (G.line.Ev fun H tp => b.Hit H (G.line.ExtBrk b H tp)) + Q * m +
      S.sumKinds (fun id i => T / W id i) + 2 * T / Wc + Δ := by
  refine G.assemble b Win Short hw h hδ (fun n => (MainLine.Stable.le ?_ (fun _ _ h => h.2) n).trans (hWc.trans
    (G.up h.T0 (fun _ _ => by unfold MainLine.ExtBrkTime; positivity) (G.cost_ExtBrk h.K1) Wc0)))
    fun n => MainLine.Stable.le ?_ (fun _ _ h => h.2) n
  · rintro H tp tp' hp ⟨ok, sol⟩
    refine ⟨G.line.ExtOk_stable H tp tp' hp ok, ?_⟩
    rcases ok with ⟨π, hπ, x, e, c⟩ | all
    · have ex : ∃ x, Coll S.h x ∧ ∃ π ∈ G.line.Out H, G.line.Ext H tp' π = .coll x :=
        ⟨x, c, π, hπ, (G.line.Ext_stable hπ hp (by simp [e])).trans e⟩
      unfold MainLine.ExtBrk; rw [dif_pos ex]; exact b.emb_ok _ ex.choose_spec.1
    · rwa [G.line.ExtBrk_stable b hp fun π hπ => by obtain ⟨w, e, -⟩ := all π hπ; simp [e]]
  · rintro H tp tp' hp ⟨all, hit⟩
    exact ⟨fun π hπ => by rw [G.line.Ext_stable hπ hp (all π hπ)]; exact all π hπ, by rwa [G.line.ExtBrk_stable b hp all]⟩

/-- The ledger theorem, infinite tapes. -/
theorem ledger_uncut (b : Break S t.Run) (Win Short : t.Run → Prop) (hw : G.Witnessed b Win Short)
    {Q : ℕ} {κ T Wc m : ℝ} {W : S.Ty → ℕ → ℝ} (h : G.Hyp b Q κ T Wc m W) :
    G.line.law.P Win ≤ κ + Q / Fintype.card S.Link + G.line.law.P Short +
      G.line.PP.real (G.line.Ev fun H tp => b.Hit H (G.line.ExtBrk b H tp)) + Q * m +
      S.sumKinds (fun id i => T / W id i) + 2 * T / Wc :=
  (G.assemble_uncut b Win Short hw h.toParams h.Wc0 (fun n => (S.sumKinds_mono fun id i hi =>
    ((G.line.FWin_stable id i).le (fun _ _ h => h) n).trans ((h.hW id i hi).trans (G.up h.T0
      (fun _ _ => Nat.cast_nonneg _) (fun n => G.line.cost_F n id i hi) (h.W0 id i)))).trans_eq (add_zero _).symm)
    h.hWc).trans_eq (add_zero _)
end Game
end TapeTheorems
