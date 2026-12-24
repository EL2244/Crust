import CircuitFiles.Header
/-! The point of a step depends only on the id, the children and the fold draws. -/
set_option linter.deprecated false
namespace StepInputs
open TowerField CompiledCircuits RecursiveGate
open RecursiveVerifier.ProductDecider (kr Gm)
open NodeHiding NodeHiding.Files
theorem kid_regs {σ} {L cap} {emit : σ → Rq → σ} {ρ ρ' : Env} (c : ρ.c = ρ'.c) (e : ∀ t, kidVar t = true → ρ.v t = ρ'.v t) : ∀ (l : List CompiledCircuits.Op) (s : Sy σ) (C : Array Bool), C.size = s.regs.size →
    (∀ r, C.getD r false = true → s.regs[r]!.t.ev ρ = s.regs[r]!.t.ev ρ' ∧ tb ρ s.regs[r]!.t = tb ρ' s.regs[r]!.t) →
    ∀ r, (l.foldl kidStep C).getD r false = true → let x := (l.foldl (step L cap emit) s).regs[r]!.t; x.ev ρ = x.ev ρ' ∧ tb ρ x = tb ρ' x
  | [], _, _, _, h => h
  | o :: l, ⟨R, _, _⟩, C, n, h => by
    have key : ∀ (y : CompiledCircuits.Rg) b, (b = true → y.t.ev ρ = y.t.ev ρ' ∧ tb ρ y.t = tb ρ' y.t) → ∀ r, (C.push b).getD r false = true →
        (R.push y)[r]!.t.ev ρ = (R.push y)[r]!.t.ev ρ' ∧ tb ρ (R.push y)[r]!.t = tb ρ' (R.push y)[r]!.t := fun y b q r u => by
      dsimp only at n h
      rcases lt_trichotomy r R.size with a | rfl | a
      · have := h r; simp [Array.getElem_push_lt, a, n, Nat.lt_succ_of_lt a] at u this ⊢; exact this u
      · rw [← n] at u; simp at u ⊢; exact q u
      · simp [n, show ¬ r < R.size + 1 by omega] at u
    refine kid_regs c e l _ _ (by cases o <;> simpa [kidStep, step] using n) ?_
    rcases o with ⟨o, a⟩ | ⟨j, r⟩
    · refine key _ _ fun b => ?_
      obtain ⟨b, d⟩ := Bool.and_eq_true_iff.mp b
      have s : sem ρ o = sem ρ' o := funext fun x => by
        unfold kidOp at b; split at b
        exacts [by rw [sem, sem, e _ b], by rw [sem, sem, e _ b], closed_sem b (fun _ => c) x]
      have v : (tup ((a.map (R[·]!)).map (·.t))).ev ρ = (tup ((a.map (R[·]!)).map (·.t))).ev ρ' := by
        rw [ev_tup, ev_tup, List.map_map, List.map_map, List.map_map, List.map_map]
        exact List.map_congr_left fun r m => congrArg (List.getD · 0 0) (h r (List.all_eq_true.mp d r m)).1
      exact ⟨by rw [ap, Tm.ev, Tm.ev, v, s], by rw [ap, tb, tb, v]; funext j; rw [inp.eq_def, inp.eq_def, s]⟩
    · exact key _ _ fun b => ⟨by rw [Tm.ev, Tm.ev, (h r b).1], rfl⟩
variable {g : Gt} {i : ℕ} {P : Plan} {app : App} {a : Advice} {x x' : Input} (k : x.kids = x'.kids)
include k
theorem kid_var {t} (h : kidVar t = true) : progV g i x t = progV g i x' t := by
  simp only [kidVar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [progV, progV, k]; split; swap; · rfl
  rw [frameV, frameV, k]
  rcases h with (h | h) | h
  · rw [if_pos (by omega), if_pos (by omega)]; interval_cases t <;> rfl
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · omega
theorem kid_word (h0 : a.adv.oh 0 = none) {c} (h : kidWord P a (a.adv.tm (a.adv.parts (a.progs g i app)).toArray) (a.Q.foldl kidStep #[]) c = true) :
    x.words g i app a c = x'.words g i app a c := by
  simp only [kidWord, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨s, l⟩, d⟩, -⟩, h⟩ := h
  have e : ∀ y : Input, y.words g i app a c = uOf realC off0 a.adv (envs g i y) _ _ c := fun y => by
    rw [Input.words, if_pos s, (good_full (w_good h0 _)).2 _ l, RowChecker.blk, Nat.div_add_mod, w_u h0 d]
  rw [e, e, uOf, uOf]
  refine CompiledCircuits.ev_congr _ fun y m => ?_
  have := h y m
  rw [w0, w0]; split
  · next q => rw [if_pos q, Bool.and_eq_true, decide_eq_true_eq] at this; rw [this.1]; simp only [Nat.sub_self, envs, kid_var k this.2]
  next q =>
  rw [if_neg q, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
  split; · rfl
  obtain ⟨u, v⟩ := this.resolve_left ‹_›
  rw [← Array.foldl_toList] at v
  have := (kid_regs (L := L0 0 (a.adv.nv + a.adv.S * 0)) (cap := a.adv.nv + a.adv.S * 0 + 1 + a.Q.size) (emit := Array.push) (ρ := envs g i x 0) (ρ' := envs g i x' 0) rfl
    (fun _ => kid_var k) _ ⟨#[], true, #[]⟩ #[] rfl (by simp) _ v).2
  rw [Array.foldl_toList] at this
  rw [CompiledCircuits.Adv.tm, Nat.div_eq_of_lt u, Nat.mod_eq_of_lt u]
  exact congrArg (fin realC off0 · _) this
omit k in
theorem point_eq {S : Setup KK FF} {kl G M D gr} {t t' : Tbl} (o : P.ok kl G = true) (w : ∀ c, gr c = true → t c = t' c ∧ P.tm c = 0)
    (h1 : P.shows id (fun c => gr c || (P.pad c).isSome || c ∈ P.κ ++ P.k ++ P.salt) true P.chs = true)
    (h2 : ∀ m < P.steps.size, (!(P.mask m).isSome || P.agrees P.ren gr (fun m => (P.mask m).isSome) false m) = true)
    (h3 : ∀ p ∈ P.weight.ps, Plan.formOk P.ren (P.good gr (fun m => (P.mask m).isSome) P.steps.size) p.1 = true) {e} (l : e < P.n) :
    P.point (P.prog S kl M t D) e = P.point (P.prog S kl M t' D) e := by
  obtain ⟨s, -, -, -, -, dr, ow, fo, -⟩ := Plan.ok_all o
  have wt : ∀ j < P.weight.ps.length, P.weights S (kl) t j = P.weights S (kl) t' j := fun j l => funext fun b => by
    unfold Plan.weights
    generalize (fun e => if b.testBit e then (1 : FF) else 0) = q
    have p : ∀ c, P.atPoint S (kl) t q c + P.atPoint S (kl) t' q c = P.atPoint S (kl) t q (P.ren c) + P.atPoint S (kl) t' q (P.ren c) := fun c => by
      rcases e : P.pad c with _ | ⟨e', j⟩
      · simp [Plan.ren, e]
      · rw [Plan.at_pad ow e, Plan.at_pad ow e, Plan.at_still (Plan.ren_still fo e), Plan.at_still (Plan.ren_still fo e)]
        linear_combination (NodeHiding.nat (bas.repr (q e')) j) * two0 (F := KK)
    refine formOk_ev (h3 _ (by rw [List.getD_eq_getElem _ _ l]; exact List.getElem_mem l)) p
      (Plan.agree (env := false) (Plan.at_fix s _) (Plan.at_fix s _) (fun m z => ?_) nofun p (fun c z => ?_) _)
    · obtain ⟨μ, y⟩ := Option.isSome_iff_exists.mp z
      have u := (Plan.masked ow y).1
      exact ⟨u, z, z, by simpa [z] using h2 m u⟩
    · have : P.still c = true := by
        rcases e : P.pad c with _ | ⟨e', j⟩
        · simp [Plan.still, e, (w c z).2]
        · have := (Plan.pad_some e).2.2.2.1; have := (w c z).2; omega
      rw [Plan.at_still this, Plan.at_still this, (w c z).1]
  have ch := Plan.shows_eq h1 (Plan.fix_wd (S := S) (M := M) (w := t) (D := D) o) (Plan.fix_wd (w := t') (D := D) o) (fun _ => ⟨Plan.src_dep, fun s _ => by
      rcases s with _ | ⟨b, e⟩ | _; rfl; swap; rfl
      funext y; simp only [Plan.src]
      exact congrArg (fun W => (hS _ 1 W _ _ e).coeff _) (funext fun _ => funext fun p => Finset.sum_congr rfl fun j m => by rw [wt j (Finset.mem_range.mp m)])⟩) (fun _ => rfl) fun c z => by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at z
    rcases z with (z | z) | z
    · rw [Plan.prog_free (w c z).2, Plan.prog_free (w c z).2, (w c z).1]
    · obtain ⟨⟨i, j⟩, z⟩ := Option.isSome_iff_exists.mp z
      rw [Plan.pad_word o z, Plan.pad_word o z]
    · simp only [Plan.drawsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, show P.n ≠ 0 by omega, false_or] at dr
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, -⟩, -⟩, -⟩, a⟩, -⟩, -⟩, -⟩ := dr
      obtain ⟨n, u, q⟩ := List.getElem_of_mem z
      have := a n (by simp only [List.length_append] at u; omega)
      rw [List.getD_eq_getElem _ 0 u, q] at this
      obtain ⟨m, x, y, z⟩ := Plan.by_some this
      have f := fun w => Plan.fix_wd (S := S) (M := M) (w := w) (D := D) o m x rfl _ y
      simp only [z, Plan.stepVal] at f; rw [f, f]
  obtain ⟨a, b, c, a', b', c', u, v, x, y, z, -⟩ := Plan.three fo l
  have g := fun c (m : c ∈ P.ch e) => ch c (List.mem_flatMap.mpr ⟨e, List.mem_range.mpr l, m⟩)
  simp only [Plan.point, Plan.pt, u, v, Files.ev_app, ev_tri, Plan.pad_word o x, Plan.pad_word o y, Plan.pad_word o z, g a' (by simp [v]), g b' (by simp [v]), g c' (by simp [v])]
/-- the fold ignores root, data and secret -/
theorem input_point (S : Setup KK FF) (f : okFile g.k (g.R.C i) P = true) (h : okFold g i P app a = true) (M D) {e} (l : e < P.n) :
    P.point (P.prog S (kr g.k) M (x.table g i app a) D) e = P.point (P.prog S (kr g.k) M (x'.table g i app a) D) e := by
  simp only [okFold, Bool.and_eq_true, decide_eq_true_eq, Plan.all_iff, List.all_eq_true] at h
  refine point_eq (okFile_ok f) (fun c q => ⟨?_, ?_⟩) h.1.1.2 h.1.2 h.2 l
  · rw [Input.table, Input.table, kid_word k h.1.1.1 q]
  · simp only [kidWord, Bool.and_eq_true, decide_eq_true_eq] at q; exact q.1.2
end StepInputs
#print axioms StepInputs.input_point
