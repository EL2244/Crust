import PolyMultipliers.LevelDefinitions
import PolyMultipliers.RandomOracleKnowledge
/-! The non-interactive argument with several trees. -/
open Finset
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {Pos Col Out Str Ans Lab Ext : Type}

lemma run_inv [Fintype Lab] [Fintype Ext] {Inp : Type} [Fintype Inp] {tag : Inp → Query Col Lab Str}
    {ε : ℝ} (hε : 0 ≤ ε) {Inv : Log Col Lab Ext Str → Prop}
    (again : ∀ log x a, Inv log → (x, a) ∈ log → Inv ((x, a) :: log))
    (fresh : ∀ log x, Inv log →
      Pr (fun a => ¬ Inv ((x, a) :: log)) ≤ ε + log.length * (3 / Fintype.card Lab))
    (adv : Prog Inp (Lab × Ext)) : ∀ (n : ℕ) (log : Log Col Lab Ext Str)
      (fix : (Inp → Lab × Ext) → Inp → Lab × Ext), adv.Bound n → Inv log →
      (∀ x, (∀ H, fix H x = H x) ∨ ∃ a, (tag x, a) ∈ log ∧ ∀ H, fix H x = a) →
      Pr (fun H => ¬ Inv (adv.run tag (fix H) log)) ≤
        n * ε + (n * log.length + n ^ 2 / 2) * (3 / Fintype.card Lab) := by
  have hu : (0 : ℝ) ≤ 3 / Fintype.card Lab := by positivity
  induction adv with
  | stop => exact fun n log fix _ h _ => (Pr_false fun _ => not_not.2 h).trans_le (by positivity)
  | ask x next ih =>
    rintro (_ | n) log fix hb h hf
    · exact hb.elim
    have h0 : (0 : ℝ) ≤ log.length * (3 / Fintype.card Lab) := by positivity
    rcases hf x with hx | ⟨a, ha, hx⟩
    · refine (Pr_update _ x).trans ((Pr_prod_le (Bad := fun a => ¬ Inv ((tag x, a) :: log))
        (q := n * ε + (n * (log.length + 1 : ℕ) + n ^ 2 / 2) * (3 / Fintype.card Lab)) zero_le_one
        (by positivity) (fun _ _ => Pr_le_one _) fun a ha => ?_).trans ?_)
      · simp only [Prog.run, hx, Function.update_self]
        refine ih a n _ (fun H => fix (Function.update H x a)) (hb a) (not_not.1 ha) fun y => ?_
        rcases hf y with hy | ⟨b, hb, hy⟩
        · by_cases e : y = x
          · exact Or.inr ⟨a, e ▸ List.mem_cons_self, fun H => by simp [hx, e]⟩
          · exact Or.inl fun H => by simp [hy, e]
        · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, fun H => hy _⟩
      · have := fresh log (tag x) h
        push_cast
        nlinarith
    · simp only [Prog.run, hx]
      refine (ih a n _ fix (hb a) (again _ _ _ h ha) fun y => (hf y).imp_right
        fun ⟨b, hb, hy⟩ => ⟨b, List.mem_cons_of_mem _ hb, hy⟩).trans ?_
      rw [List.length_cons]
      push_cast
      nlinarith

namespace Iop
section
variable {opens opens' : Lab → Pos → Col → Prop} {s : Str} {rt : Lab} {a : Ans}
  {p p' : Place Pos Col Out Str Ans Lab} {O : Lab → Pos → Col}

lemma step_mono {T : Lab → Prop} (h : ∀ l, T l → ∀ x c, opens l x c → opens' l x c) (hrt : T rt)
    (π : Iop Pos Col Out) (f : π.Format Str Ans) (rs : List Lab) (hrs : ∀ l ∈ rs, T l)
    (e : Step opens s rt a p π f rs) : Step opens' s rt a p π f rs ∧ ∀ l ∈ p.2.2, T l := by
  induction π generalizing rs with
  | done o => exact e.elim
  | send _ _ ih =>
    obtain ⟨m, e1, e⟩ := e
    exact ⟨⟨m, e1, (ih m _ _ hrs e).1⟩, (ih m _ _ hrs e).2⟩
  | coin _ _ _ _ =>
    obtain ⟨c, e1, rfl⟩ := e
    exact ⟨⟨c, e1, rfl⟩, hrs⟩
  | commit _ ih => exact ih f _ (by simpa [or_imp, forall_and] using ⟨hrs, hrt⟩) e
  | read j x _ ih =>
    obtain ⟨l, c, e1, e2, e⟩ := e
    exact ⟨⟨l, c, e1, h l (hrs l (List.mem_of_getElem? e1)) x c e2, (ih c _ _ hrs e).1⟩,
      (ih c _ _ hrs e).2⟩

lemma step_det (π : Iop Pos Col Out) (f : π.Format Str Ans) (rs : List Lab)
    (e : Step (fun l x c => c = O l x) s rt a p π f rs)
    (e' : Step (fun l x c => c = O l x) s rt a p' π f rs) : p = p' := by
  induction π generalizing rs with
  | done o => exact e.elim
  | send _ _ ih =>
    obtain ⟨m, e1, e⟩ := e
    obtain ⟨m', e1', e'⟩ := e'
    cases e1.symm.trans e1'
    exact ih m _ _ e e'
  | coin _ _ _ _ =>
    obtain ⟨c, e1, rfl⟩ := e
    obtain ⟨c', e1', rfl⟩ := e'
    cases e1.symm.trans e1'
    rfl
  | commit _ ih => exact ih f _ e e'
  | read j x _ ih =>
    obtain ⟨l, c, e1, rfl, e⟩ := e
    obtain ⟨l', c', e1', rfl, e'⟩ := e'
    cases e1.symm.trans e1'
    exact ih _ _ _ e e'

variable [Fintype Ans] {ε : ℝ}
lemma step_ground (π : Iop Pos Col Out) (f : π.Format Str Ans) (rs : List Lab) (h : π.Ground ε f)
    (e : Step opens s rt a p π f rs) : p.1.Ground ε p.2.1 := by
  induction π generalizing rs with
  | done o => exact e.elim
  | send _ _ ih => exact let ⟨m, _, e⟩ := e; ih m _ _ (h m) e
  | coin _ _ _ _ =>
    obtain ⟨c, -, rfl⟩ := e
    exact h.2 c
  | commit _ ih => exact ih f _ h e
  | read j x _ ih => exact let ⟨_, c, _, _, e⟩ := e; ih c _ _ (h c) e

variable [Inhabited Col] {good : Out × List (Pos → Col) → Prop}
lemma step_rbr (hε : 0 ≤ ε) (π : Iop Pos Col Out) (f : π.Format Str Ans) (rs : List Lab)
    (h : π.Ground ε f) (hr : (π.toProto (rs.map O)).RBR good) :
    Pr (fun a => ∃ p, Step (fun l x c => c = O l x) s rt a p π f rs ∧
      ¬ (p.1.toProto (p.2.2.map O)).RBR good) ≤ ε := by
  induction π generalizing rs with
  | done o => exact (Pr_false fun a ⟨_, e, _⟩ => e).trans_le hε
  | send _ _ ih =>
    cases e : f.1 s with
    | none => exact (Pr_false fun a ⟨_, ⟨_, e', _⟩, _⟩ => nomatch e.symm.trans e').trans_le hε
    | some m => simpa only [Step, e, Option.some_inj, exists_eq_left'] using ih m _ rs (h m) (hr m)
  | coin ε' Ch next _ =>
    obtain ⟨⟨γ, h1, h2⟩, -⟩ := h
    obtain ⟨bad, b1, b2⟩ := hr
    refine (Pr_mono fun a ha => ?_).trans ((Pr_union {c | bad c} _ fun c _ => h2 c).trans ?_)
    · obtain ⟨p, ⟨c, hc, rfl⟩, hp⟩ := ha
      exact ⟨c, mem_filter.2 ⟨mem_univ _, by_contra fun hb => hp (b2 c hb)⟩, hc⟩
    · rw [mul_div_left_comm]
      exact (mul_le_mul_of_nonneg_left b1 γ.2).trans h1
  | commit _ ih => exact ih f _ h (by simpa using hr (O rt))
  | read j x _ ih =>
    cases e : rs[j]? with
    | none => exact (Pr_false fun a ⟨_, ⟨_, _, e', _⟩, _⟩ => nomatch e.symm.trans e').trans_le hε
    | some l =>
      refine le_trans ?_ (ih (O l x) _ rs (h _) (by simpa [toProto, e] using hr))
      apply Pr_mono
      rintro a ⟨p, ⟨l', c, e', rfl, hs⟩, hp⟩
      cases e.symm.trans e'
      exact ⟨p, hs, hp⟩

lemma ends_good {o : Out} {rs : List Lab} (ho : ∀ l x c, opens l x c → c = O l x) (π : Iop Pos Col Out)
    (f : π.Format Str Ans) (e : Ends opens s rs o π f) (hr : (π.toProto (rs.map O)).RBR good) :
    good (o, rs.map O) := by
  induction π with
  | done o' => exact (show o' = o from e) ▸ hr
  | send _ _ ih => exact let ⟨m, _, e⟩ := e; ih m _ e (hr m)
  | coin _ _ _ _ => exact e.elim
  | commit _ _ => exact e.elim
  | read j x _ ih =>
    obtain ⟨l, c, e1, e2, e⟩ := e
    exact ih c _ e (by simpa [toProto, e1, ← ho l x c e2] using hr)
end

variable {log : Log Col Lab Ext (ℕ × Str)} {x : Query Col Lab (ℕ × Str)} {a : Lab × Ext}
  {start p p' : Place Pos Col Out Str (Lab × Ext) Lab} {l l' : Lab} {i i' : ℕ}
  {opens : Lab → Pos → Col → Prop} {O : Lab → Pos → Col}

lemma chain_roots (h0 : start.2.2 = []) (h : Chain opens log start i l p) :
    ∀ r ∈ p.2.2, r ∈ targets log := by
  induction h with
  | init _ => simp [h0]
  | step _ h s ih =>
    exact (step_mono (fun _ _ _ _ => id) (ptr_mem h (by simp [Query.ptrs])) _ _ _ ih s).2

lemma chain_det (hu : Distinct log) (h : Chain (fun l x c => c = O l x) log start i l p)
    (h' : Chain (fun l x c => c = O l x) log start i' l' p') (e : l = l') : p = p' := by
  induction h generalizing i' l' p' with
  | init h =>
    cases h' with
    | init _ => rfl
    | step _ h' _ => cases hu _ h _ h' e
  | step _ h s ih =>
    cases h' with
    | init h' => cases hu _ h _ h' e
    | step c h' s' =>
      cases hu _ h _ h' e
      cases ih c rfl
      exact step_det _ _ _ s s'

variable [Inhabited Col] {path : Pos → List Bool}
lemma chain_cons (h0 : start.2.2 = []) (ha : a.1 ∉ targets log)
    (h : Chain (fun l u c => c = descent ((x, a) :: log) path l u) ((x, a) :: log) start i l p') :
    Chain (fun l u c => c = descent log path l u) log start i l p' ∨ l = a.1 ∧ (x = .init ∧ p' = start ∨
      ∃ i' l' rt s p, i = i' + 1 ∧ x = .first l' rt (i', s) ∧
        Chain (fun l u c => c = descent log path l u) log start i' l' p ∧
        Step (fun l u c => c = descent log path l u) s rt a p' p.1 p.2.1 p.2.2) := by
  induction h with
  | init h =>
    rcases List.mem_cons.1 h with e | h
    · cases e
      exact Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl (.init h)
  | step _ h s ih =>
    rcases List.mem_cons.1 h with e | h
    · cases e
      refine Or.inr ⟨rfl, Or.inr ⟨_, _, _, _, _, rfl, rfl, ih.resolve_right ?_, (step_mono
        (T := fun _ => True) (fun l _ u c e => ?_) trivial _ _ _ (fun _ _ => trivial) s).1⟩⟩
      · rintro ⟨-, ⟨e, -⟩ | ⟨_, _, _, _, _, e1, e, -⟩⟩ <;> cases e
        omega
      · rwa [descent_cons path ha (Or.inr one_ne_zero)] at e
    · have hc := ih.resolve_right fun e => ha (e.1 ▸ ptr_mem h (by simp [Query.ptrs]))
      refine Or.inl (.step hc h (step_mono (fun l hl u c e => ?_) (ptr_mem h (by simp [Query.ptrs]))
        _ _ _ (chain_roots h0 hc) s).1)
      rwa [descent_cons path ha (Or.inl hl)] at e

theorem trees_sound [Fintype Lab] [Fintype Ext] {ε : ℝ} (hε : 0 ≤ ε) {π : Iop Pos Col Out}
    {good : Out × List (Pos → Col) → Prop} (h : (π.toProto []).RBR good)
    (fmt : π.Format Str (Lab × Ext)) (hg : π.Ground ε fmt) (path : Pos → List Bool) {Inp : Type}
    [Fintype Inp] (tag : Inp → Query Col Lab (ℕ × Str)) {n : ℕ} {adv : Prog Inp (Lab × Ext)}
    (hn : adv.Bound n) :
    Pr (fun H : Inp → Lab × Ext =>
      let log := adv.run tag H []
      let opens := fun root x c => Path log 0 root (path x) c
      ∃ i l p s o, Chain opens log ⟨π, fmt, []⟩ i l p ∧ Ends opens s p.2.2 o p.1 p.2.1 ∧
        ¬ good (o, p.2.2.map (descent log path))) ≤ n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) := by
  have := run_inv (tag := tag) hε (Inv := fun log => Distinct log ∧ ∀ i l p,
    Chain (fun l u c => c = descent log path l u) log ⟨π, fmt, []⟩ i l p →
      (p.1.toProto (p.2.2.map (descent log path))).RBR good) ?_ ?_ adv n [] id hn
    ⟨by simp [Distinct], fun _ _ _ hc => by cases hc <;> contradiction⟩ fun _ => Or.inl fun _ => rfl
  · refine le_trans ?_ (this.trans_eq (by simp; ring))
    apply Pr_mono
    rintro H ⟨i, l, p, s, o, h1, h2, hn⟩ ⟨hu, hc⟩
    have ho : ∀ l x c, Path (adv.run tag H []) 0 l (path x) c →
        c = descent (adv.run tag H []) path l x := fun l x c h => by
      have : ∃ c, Path (adv.run tag H []) 0 l (path x) c := ⟨_, h⟩
      rw [descent, dite_eq_left this]
      exact path_unique hu h this.choose_spec rfl
    refine hn (ends_good ho _ _ h2 (hc i l p ?_))
    clear h2 hn
    induction h1 with
    | init h => exact .init h
    | step _ h s ih => exact .step ih h (step_mono (T := fun _ => True) (fun l _ => ho l) trivial
        _ _ _ (fun _ _ => trivial) s).1
  · intro log x a h hx
    have m : ∀ {e}, e ∈ (x, a) :: log → e ∈ log := fun he => (List.mem_cons.1 he).elim (· ▸ hx) id
    have e : Path ((x, a) :: log) = Path log := by
      funext d l p c
      refine propext ⟨fun h => ?_, fun h => ?_⟩
      · induction h with
        | leaf h => exact .leaf (m h)
        | node h _ ih => exact .node (m h) ih
      · induction h with
        | leaf h => exact .leaf (List.mem_cons_of_mem _ h)
        | node h _ ih => exact .node (List.mem_cons_of_mem _ h) ih
    have e' : descent ((x, a) :: log) path = descent log path := by unfold descent; rw [e]
    refine ⟨fun e he e' he' => h.1 e (m he) e' (m he'), fun i l p hc => ?_⟩
    rw [e'] at hc ⊢
    refine h.2 i l p ?_
    induction hc with
    | init h => exact .init (m h)
    | step _ h s ih => exact .step ih (m h) s
  · intro log x hl
    refine le_trans ?_ ((Pr_or_le (fun a => ∃ i l rt s p, x = .first l rt (i, s) ∧
      Chain (fun l u c => c = descent log path l u) log ⟨π, fmt, []⟩ i l p ∧ ∃ p',
        Step (fun l u c => c = descent log path l u) s rt a p' p.1 p.2.1 p.2.2 ∧
        ¬ (p'.1.toProto (p'.2.2.map (descent log path))).RBR good) fun a => a.1 ∈ targets log).trans
      (add_le_add ?_ ((Pr_fst fun l => l ∈ targets log).trans ?_)))
    · apply Pr_mono
      refine fun a hn => by_contra fun ha => hn ?_
      rw [not_or] at ha
      refine ⟨fun e he e' he' h => ?_, fun i l p hc => ?_⟩
      · have ht : ∀ e ∈ log, e.2.1 ≠ a.1 := fun e he e' => ha.2
          (List.mem_flatMap.2 ⟨e, he, e' ▸ List.mem_cons_self⟩)
        rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
        exacts [rfl, (ht _ he' h.symm).elim, (ht _ he h).elim, hl.1 _ he _ he' h]
      · rcases chain_cons rfl ha.2 hc with hc | ⟨-, ⟨-, rfl⟩ | ⟨_, _, _, _, _, -, rfl, c, s⟩⟩
        · rw [List.map_congr_left fun r hr => descent_cons path ha.2 (Or.inl (chain_roots rfl hc r hr))]
          exact hl.2 _ _ _ hc
        · exact h
        · rw [List.map_congr_left fun r _ => descent_cons path ha.2 (Or.inr one_ne_zero)]
          exact by_contra fun hn => ha.1 ⟨_, _, _, _, _, rfl, c, _, s, hn⟩
    · by_cases hr : ∃ i l rt s p, x = .first l rt (i, s) ∧
        Chain (fun l u c => c = descent log path l u) log ⟨π, fmt, []⟩ i l p
      swap
      · exact (Pr_false fun a ⟨_, _, _, _, _, a, b, _⟩ => hr ⟨_, _, _, _, _, a, b⟩).trans_le hε
      obtain ⟨i, l, rt, s, p, rfl, hc⟩ := hr
      have hp : p.1.Ground ε p.2.1 := by
        induction hc with
        | init _ => exact hg
        | step _ _ s ih => exact step_ground _ _ _ ih s
      refine le_trans ?_ (step_rbr (s := s) (rt := rt) hε _ _ _ hp (hl.2 _ _ _ hc))
      apply Pr_mono
      rintro a ⟨_, _, _, _, _, e, hc', ha⟩
      cases e
      cases chain_det hl.1 hc hc' rfl
      exact ha
    · rw [mul_div_assoc', mul_comm]
      exact_mod_cast Pr_le_of_card (n := 3 * log.length) ((card_le_card fun l hl => by
        simpa using hl).trans ((List.toFinset_card_le (targets log)).trans (targets_length log)))
end Iop
end PolyMultLevels
