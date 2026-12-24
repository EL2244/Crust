import PolyMultipliers.ArgumentDefinitions
import PolyMultipliers.ListCorollary
/-! The non-interactive argument in the classical random oracle model. -/
open Polynomial Finset
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
section Oracle
variable {Tr Str Ans Col Lab Ext Pos : Type}

lemma step_ground [Fintype Ans] {ε : ℝ} {s : Str} {a : Ans} {p : Node Tr Str Ans} (π : Proto Tr)
    (f : π.Format Str Ans) (h : π.Ground ε f) (e : π.step s a f = some p) : p.1.Ground ε p.2 := by
  induction π with
  | done o => cases e
  | send _ _ ih =>
    obtain ⟨m, -, e⟩ := Option.bind_eq_some_iff.1 e
    exact ih m _ (h m) e
  | coin _ _ _ _ =>
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact h.2 c

lemma step_rbr [Fintype Ans] {ε : ℝ} (hε : 0 ≤ ε) {good : Tr → Prop} (s : Str) (π : Proto Tr)
    (f : π.Format Str Ans) (h : π.Ground ε f) (hr : π.RBR good) :
    Pr (fun a => ∃ p, π.step s a f = some p ∧ ¬ p.1.RBR good) ≤ ε := by
  induction π with
  | done o => exact (Pr_false fun a ⟨_, e, _⟩ => nomatch e).trans_le hε
  | send _ _ ih =>
    cases e : f.1 s with
    | none => exact (Pr_false fun a ⟨_, e', _⟩ => by simp [Proto.step, e] at e').trans_le hε
    | some m => simpa only [Proto.step, e, Option.bind_some] using ih m _ (h m) (hr m)
  | coin ε' Ch next _ =>
    obtain ⟨⟨γ, h1, h2⟩, -⟩ := h
    obtain ⟨bad, b1, b2⟩ := hr
    refine (Pr_mono fun a ha => ?_).trans ((Pr_union {c | bad c} _ fun c _ => h2 c).trans ?_)
    · obtain ⟨p, e, hp⟩ := ha
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨c, mem_filter.2 ⟨mem_univ _, by_contra fun hb => hp (b2 c hb)⟩, hc⟩
    · rw [mul_div_left_comm]
      exact (mul_le_mul_of_nonneg_left b1 γ.2).trans h1

/-- the labels inside a query -/
def Query.ptrs : Query Col Lab Str → List Lab
  | .node _ l r => [l, r]
  | .first l r _ => [l, r]
  | .chain _ l _ => [l]
  | _ => []

def Query.round : Query Col Lab Str → ℕ
  | .first _ _ _ => 1
  | .chain i _ _ => i + 1
  | _ => 0

/-- labels and pointers of the logged queries -/
def targets (log : Log Col Lab Ext Str) : List Lab := log.flatMap fun e => e.2.1 :: e.1.ptrs

variable {log : Log Col Lab Ext Str} {x : Query Col Lab Str} {a : Lab × Ext}

lemma targets_length (log : Log Col Lab Ext Str) : (targets log).length ≤ 3 * log.length := by
  induction log with
  | nil => simp [targets]
  | cons e log ih =>
    have : e.1.ptrs.length ≤ 2 := by cases e.1 <;> simp [Query.ptrs]
    simp only [targets, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

lemma ptr_mem {l : Lab} (h : (x, a) ∈ log) (hl : l ∈ x.ptrs) : l ∈ targets log :=
  List.mem_flatMap.2 ⟨_, h, List.mem_cons_of_mem _ hl⟩

lemma log_of_target {x' : Query Col Lab Str} {a' : Lab × Ext} (ha : a.1 ∉ targets log)
    (h : (x', a') ∈ (x, a) :: log) (ht : a'.1 ∈ targets log) : (x', a') ∈ log :=
  (List.mem_cons.1 h).resolve_left fun e => ha (by cases e; exact ht)

lemma path_cons {d : ℕ} {l : Lab} {p : List Bool} {c : Col} (ha : a.1 ∉ targets log)
    (hl : l ∈ targets log ∨ x.round ≠ 0) : Path ((x, a) :: log) d l p c ↔ Path log d l p c := by
  constructor
  · intro h
    have old : ∀ {x' a'}, (x', a') ∈ (x, a) :: log → x'.round = 0 →
        a'.1 ∈ targets log ∨ x.round ≠ 0 → (x', a') ∈ log := fun h h0 hl =>
      hl.elim (log_of_target ha h) fun hx => (List.mem_cons.1 h).resolve_left fun e => by
        cases e; exact hx h0
    induction h with
    | leaf h => exact .leaf (old h rfl hl)
    | @node d l r a b p c h _ ih =>
      exact .node (old h rfl hl) (ih (Or.inl (ptr_mem (old h rfl hl) (by cases b <;> simp [Query.ptrs]))))
  · intro h
    clear hl
    induction h with
    | leaf h => exact .leaf (List.mem_cons_of_mem _ h)
    | node h _ ih => exact .node (List.mem_cons_of_mem _ h) ih

lemma descent_cons [Inhabited Col] (path : Pos → List Bool) {l : Lab} (ha : a.1 ∉ targets log)
    (hl : l ∈ targets log ∨ x.round ≠ 0) : descent ((x, a) :: log) path l = descent log path l := by
  funext u
  have : Path ((x, a) :: log) 0 l (path u) = Path log 0 l (path u) :=
    funext fun _ => propext (path_cons ha hl)
  unfold descent
  rw [this]

/-- labels are distinct -/
def Distinct (log : Log Col Lab Ext Str) : Prop := ∀ e ∈ log, ∀ e' ∈ log, e.2.1 = e'.2.1 → e = e'

lemma path_unique (hu : Distinct log) {d : ℕ} {l l' : Lab} {p : List Bool} {c c' : Col}
    (h : Path log d l p c) (h' : Path log d l' p c') (e : l = l') : c = c' := by
  induction h generalizing l' with
  | leaf h =>
    cases h' with
    | leaf h' => cases hu _ h _ h' e; rfl
  | node h _ ih =>
    cases h' with
    | node h' hp => cases hu _ h _ h' e; exact ih hp rfl

variable {start p p' : Node Tr Str (Lab × Ext)} {root root' l l' : Lab} {i i' : ℕ}

lemma chain_unique (hu : Distinct log) (h : Chain log start root i l p)
    (h' : Chain log start root' i' l' p') (e : l = l') : root = root' ∧ p = p' := by
  induction h generalizing i' l' p' with
  | first _ h s =>
    cases h' with
    | first _ h' s' =>
      have := hu _ h _ h' e
      simp only [Prod.mk.injEq, Query.first.injEq] at this
      obtain ⟨⟨-, rfl, rfl⟩, rfl⟩ := this
      exact ⟨rfl, Option.some_inj.1 (s.symm.trans s')⟩
    | chain _ h' _ => cases hu _ h _ h' e
  | chain _ h s ih =>
    cases h' with
    | first _ h' _ => cases hu _ h _ h' e
    | chain c h' s' =>
      cases hu _ h _ h' e
      obtain ⟨rfl, rfl⟩ := ih c rfl
      exact ⟨rfl, Option.some_inj.1 (s.symm.trans s')⟩

lemma chain_root (h : Chain log start root i l p) : root ∈ targets log := by
  induction h with
  | first _ h _ => exact ptr_mem h (by simp [Query.ptrs])
  | chain _ _ _ ih => exact ih

/-- the query `x` is rooted in the log, at position `p` with string `s` -/
def Rooted (log : Log Col Lab Ext Str) (start : Node Tr Str (Lab × Ext)) (x : Query Col Lab Str)
    (root : Lab) (p : Node Tr Str (Lab × Ext)) (s : Str) : Prop :=
  (∃ l, x = .first l root s ∧ p = start) ∨ ∃ i l, x = .chain i l s ∧ Chain log start root i l p

lemma chain_cons (ha : a.1 ∉ targets log) (h : Chain ((x, a) :: log) start root i l p') :
    Chain log start root i l p' ∨ x.round = i ∧ i ≠ 0 ∧ l = a.1 ∧
      ∃ p s, Rooted log start x root p s ∧ p.1.step s a p.2 = some p' := by
  induction h with
  | first h0 h s =>
    rcases List.mem_cons.1 h with e | h
    · cases e
      exact Or.inr ⟨rfl, one_ne_zero, rfl, _, _, Or.inl ⟨_, rfl, rfl⟩, s⟩
    · exact Or.inl (.first (log_of_target ha h0 (ptr_mem h (by simp [Query.ptrs]))) h s)
  | chain _ h s ih =>
    rcases List.mem_cons.1 h with e | h
    · cases e
      exact Or.inr ⟨rfl, Nat.succ_ne_zero _, rfl, _, _, Or.inr ⟨_, _, rfl,
        ih.resolve_right fun e => by simpa [Query.round] using e.1⟩, s⟩
    · exact Or.inl (.chain (ih.resolve_right fun e => ha
        (e.2.2.1 ▸ ptr_mem h (by simp [Query.ptrs]))) h s)

variable [Fintype Lab] [Fintype Ext] [Inhabited Col] {ε : ℝ} {path : Pos → List Bool}
  {G : (Pos → Col) → Tr → Prop}

/-- labels are distinct, and every chain is at a safe position for the oracle under its root -/
def Safe (start : Node Tr Str (Lab × Ext)) (path : Pos → List Bool) (G : (Pos → Col) → Tr → Prop)
    (log : Log Col Lab Ext Str) : Prop := Distinct log ∧
  ∀ root i l p, Chain log start root i l p → p.1.RBR (G (descent log path root))

lemma Safe.again (h : Safe start path G log) (hx : (x, a) ∈ log) :
    Safe start path G ((x, a) :: log) := by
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
  refine ⟨fun e he e' he' => h.1 e (m he) e' (m he'), fun root i l p hc => ?_⟩
  unfold descent
  rw [e]
  refine h.2 root i l p ?_
  induction hc with
  | first h0 h s => exact .first (m h0) (m h) s
  | chain _ h s ih => exact .chain ih (m h) s

lemma Safe.fresh (hε : 0 ≤ ε) (hg : start.1.Ground ε start.2) (hG : ∀ U, start.1.RBR (G U))
    (h : Safe start path G log) (x : Query Col Lab Str) :
    Pr (fun a => ¬ Safe start path G ((x, a) :: log)) ≤ ε + log.length * (3 / Fintype.card Lab) := by
  refine le_trans ?_ ((Pr_or_le (fun a =>
    ∃ root p s, Rooted log start x root p s ∧ ∃ p', p.1.step s a p.2 = some p' ∧
      ¬ p'.1.RBR (G (descent log path root))) fun a => a.1 ∈ targets log).trans
    (add_le_add ?_ ((Pr_fst fun l => l ∈ targets log).trans ?_)))
  · apply Pr_mono
    refine fun a hn => by_contra fun ha => hn ?_
    rw [not_or] at ha
    refine ⟨fun e he e' he' hl => ?_, fun root i l p hc => ?_⟩
    · have ht : ∀ e ∈ log, e.2.1 ≠ a.1 := fun e he e' => ha.2
        (List.mem_flatMap.2 ⟨e, he, e' ▸ List.mem_cons_self⟩)
      rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
      exacts [rfl, (ht _ he' hl.symm).elim, (ht _ he hl).elim, h.1 _ he _ he' hl]
    · rcases chain_cons ha.2 hc with hc | ⟨e, h0, -, p₀, s, hr, hs⟩
      · rw [descent_cons path ha.2 (Or.inl (chain_root hc))]
        exact h.2 _ _ _ _ hc
      · rw [descent_cons path ha.2 (Or.inr (e ▸ h0))]
        exact by_contra fun hn => ha.1 ⟨_, _, _, hr, _, hs, hn⟩
  · by_cases hr : ∃ root p s, Rooted log start x root p s
    swap
    · exact (Pr_false fun a ⟨_, _, _, h, _⟩ => hr ⟨_, _, _, h⟩).trans_le hε
    obtain ⟨root, p, s, hr⟩ := hr
    have hp : p.1.Ground ε p.2 ∧ p.1.RBR (G (descent log path root)) := by
      rcases hr with ⟨_, -, rfl⟩ | ⟨i, l, -, hc⟩
      · exact ⟨hg, hG _⟩
      · refine ⟨?_, h.2 _ _ _ _ hc⟩
        induction hc with
        | first _ _ s => exact step_ground _ _ hg s
        | chain _ _ s ih => exact step_ground _ _ ih s
    refine (Pr_mono fun a ⟨root', p', s', hr', ha⟩ => ?_).trans (step_rbr hε s _ _ hp.1 hp.2)
    rcases hr with ⟨_, rfl, rfl⟩ | ⟨i, l, rfl, hc⟩ <;>
      rcases hr' with ⟨_, e, rfl⟩ | ⟨_, _, e, hc'⟩ <;> cases e
    · exact ha
    · obtain ⟨rfl, rfl⟩ := chain_unique h.1 hc hc' rfl
      exact ha
  · rw [mul_div_assoc', mul_comm]
    exact_mod_cast Pr_le_of_card (n := 3 * log.length) ((card_le_card fun l hl => by
      simpa using hl).trans ((List.toFinset_card_le (targets log)).trans (targets_length log)))

variable {Inp : Type} [Fintype Inp] {tag : Inp → Query Col Lab Str}

lemma Pr_update {A : Type} [Fintype A] (E : (Inp → A) → Prop) (x : Inp) :
    Pr E ≤ Pr fun c : A × (Inp → A) => E (Function.update c.2 x c.1) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · exact (Pr_false fun H => isEmptyElim (H x)).trans_le (Pr_nonneg _)
  have inv : Function.Involutive fun c : A × (Inp → A) => (c.2 x, Function.update c.2 x c.1) :=
    fun c => by simp
  refine le_of_eq (Eq.trans ?_ (Pr_equiv inv.toPerm fun c => E c.2).symm)
  have : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Pr_prod]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ this]

lemma run_safe (hε : 0 ≤ ε) (hg : start.1.Ground ε start.2) (hG : ∀ U, start.1.RBR (G U))
    (adv : Prog Inp (Lab × Ext)) : ∀ (n : ℕ) (log : Log Col Lab Ext Str)
      (fix : (Inp → Lab × Ext) → Inp → Lab × Ext), adv.Bound n → Safe start path G log →
      (∀ x, (∀ H, fix H x = H x) ∨ ∃ a, (tag x, a) ∈ log ∧ ∀ H, fix H x = a) →
      Pr (fun H => ¬ Safe start path G (adv.run tag (fix H) log)) ≤
        n * ε + (n * log.length + n ^ 2 / 2) * (3 / Fintype.card Lab) := by
  have hu : (0 : ℝ) ≤ 3 / Fintype.card Lab := by positivity
  induction adv with
  | stop => exact fun n log fix _ h _ => (Pr_false fun _ => not_not.2 h).trans_le (by positivity)
  | ask x next ih =>
    rintro (_ | n) log fix hb h hf
    · exact hb.elim
    have h0 : (0 : ℝ) ≤ log.length * (3 / Fintype.card Lab) := by positivity
    rcases hf x with hx | ⟨a, ha, hx⟩
    · refine (Pr_update _ x).trans ((Pr_prod_le (Bad := fun a => ¬ Safe start path G
        ((tag x, a) :: log)) (q := n * ε + (n * (log.length + 1 : ℕ) + n ^ 2 / 2) *
          (3 / Fintype.card Lab)) zero_le_one (by positivity) (fun _ _ => Pr_le_one _)
        fun a ha => ?_).trans ?_)
      · simp only [Prog.run, hx, Function.update_self]
        refine ih a n _ (fun H => fix (Function.update H x a)) (hb a) (not_not.1 ha) fun y => ?_
        rcases hf y with hy | ⟨b, hb, hy⟩
        · by_cases e : y = x
          · exact Or.inr ⟨a, e ▸ List.mem_cons_self, fun H => by simp [hx, e]⟩
          · exact Or.inl fun H => by simp [hy, e]
        · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, fun H => hy _⟩
      · have := h.fresh hε hg hG (tag x)
        push_cast
        nlinarith
    · simp only [Prog.run, hx]
      refine (ih a n _ fix (hb a) (h.again ha) fun y => (hf y).imp_right
        fun ⟨b, hb, hy⟩ => ⟨b, List.mem_cons_of_mem _ hb, hy⟩).trans ?_
      rw [List.length_cons]
      push_cast
      nlinarith

theorem oracle_knowledge {reads : Tr → Set Pos} {acc : Tr → (Pos → Col) → Prop}
    {good : (Pos → Col) → Tr → Prop} (hε : 0 ≤ ε) (hg : start.1.Ground ε start.2)
    (loc : ∀ tr U U', (∀ x ∈ reads tr, U x = U' x) → acc tr U → acc tr U')
    (h : ∀ U, start.1.RBR fun tr => acc tr U → good U tr) {n : ℕ} {adv : Prog Inp (Lab × Ext)}
    (hb : adv.Bound n) :
    Pr (fun H : Inp → Lab × Ext => ∃ root tr, Accepts (adv.run tag H []) start path reads acc root tr ∧
      ¬ good (descent (adv.run tag H []) path root) tr) ≤
      n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) := by
  have := run_safe (path := path) (tag := tag) hε hg h adv n [] id hb ⟨by simp [Distinct],
    fun _ _ _ _ hc => by simpa [targets] using chain_root hc⟩ fun _ => Or.inl fun _ => rfl
  refine le_trans ?_ (this.trans_eq (by simp; ring))
  apply Pr_mono
  rintro H ⟨root, tr, ⟨⟨i, l, h1⟩, cols, h2, h3⟩, hn⟩ ⟨hu, hc⟩
  refine hn (hc _ _ _ _ h1 (loc tr _ _ (fun x hx => ?_) h3))
  have : ∃ c, Path (adv.run tag H []) 0 root (path x) c := ⟨_, h2 x hx⟩
  rw [id, descent, dite_eq_left this]
  exact path_unique hu (h2 x hx) this.choose_spec rfl
end Oracle

variable {B K L W M Ch Q St Wit Col Lab Ext Str : Type} [Field B] [Field K] [Field L] [Algebra B K]
  [Algebra B L] [Fintype W] [Fintype M] [Fintype Ch] [Fintype Q] [Fintype Lab] [Fintype Ext]
  [Inhabited Col] {Dom : Finset B} {s N : ℕ} {Off : Set (Fin s → M → Dom → K)} {ε₁ εq : ℝ≥0} {ε : ℝ}
  {z : Ch → Fin s → W → K[X]} {π : Ch → St → Proto (Final (W × M) L)} {pts : Q → Set Dom}
  {ext : (W → M → Dom → B) → Finset Dom → Option Wit} {Rel : St → Wit → Prop}

theorem compile_oracle (h : (compile Off ε₁ z N π εq pts ext).Knowledge Rel)
    (off : Col → Fin s → M → K) (row : Col → W → M → B)
    (hOff : ∀ cols : Dom → Col, (fun a c x => off (cols x) a c) ∈ Off)
    (fmt : (clear K s N ε₁ π εq Q).Format Str (Lab × Ext)) (hε : Proto.Ground ε _ fmt)
    (path : Dom → List Bool) {Inp : Type} [Fintype Inp] (tag : Inp → Query Col Lab Str)
    {n : ℕ} {adv : Prog Inp (Lab × Ext)} (hn : adv.Bound n) :
    Pr (fun H : Inp → Lab × Ext =>
      let log := adv.run tag H []
      ∃ root tr, Accepts log ⟨_, fmt⟩ path (fun tr => pts tr.q)
          (fun tr cols => (tr.state z off row cols).accepts (pts tr.q)) root tr ∧
        let p := tr.state z off row (descent log path root)
        ¬ ∃ w ∈ ext p.U p.S, Rel p.st w) ≤ n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) := by
  refine oracle_knowledge (start := ⟨_, fmt⟩) (good := fun U tr => ∃ w ∈ ext (tr.state z off row U).U
    (tr.state z off row U).S, Rel tr.st w) ?_ hε ?_ ?_ hn
  · obtain ⟨⟨γ, h, -⟩, -⟩ := hε
    exact le_trans (by positivity) h
  · refine fun tr U U' e ha => ⟨ha.1, fun x hx => ?_⟩
    simpa only [Transcript.state, agree, mem_filter, e x hx] using ha.2 x hx
  · intro U
    obtain ⟨bad, b1, b2⟩ := h (⟨_, hOff U⟩, fun i c x => row (U x) i c)
    refine ⟨bad, b1, fun χ hχ g st => (Proto.rbr_bind _ _).2 ?_⟩
    have := (Proto.rbr_bind (π χ st) _).1 ((Proto.rbr_bind _ _).1 (b2 χ hχ g st))
    exact this
end PolyMultLevels
