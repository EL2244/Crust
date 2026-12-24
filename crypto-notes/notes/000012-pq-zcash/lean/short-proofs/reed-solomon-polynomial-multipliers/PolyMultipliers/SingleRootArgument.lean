import PolyMultipliers.MultiTreeDefinitions
import PolyMultipliers.RandomOracleKnowledge
/-! The non-interactive argument with one Merkle root a message. -/
open Finset
open scoped Classical NNReal
namespace PolyMultLevels
variable {Tr Tr' Str Ans Col Lab Ext Pos Word : Type}

theorem IOP.full_bind (π : IOP Tr) (f : Tr → IOP Tr') (Us : List Word) :
    (π.bind f).full Us = (π.full Us).bind fun o => (f o.1).full o.2 := by
  induction π generalizing Us with
  | done => rfl
  | send _ _ ih => simp only [bind, full, Proto.bind, ih]
  | coin b _ _ _ ih => cases b <;> simp only [bind, full, Proto.bind, ih]

theorem Proto.full_plain (π : Proto Tr) (Us : List Word) :
    π.plain.full Us = π.bind fun tr => .done (tr, Us) := by
  induction π <;> simp only [plain, IOP.full, bind, *]

theorem Proto.bind_done (π : Proto Tr) : (π.bind fun o => .done o) = π := by
  induction π <;> simp only [bind, *]

theorem Proto.clear_plain (π : Proto Tr) : π.plain.clear = π := by
  induction π <;> simp only [plain, IOP.clear, *]

lemma IOP.Ends.good {G : Tr × List Word → Prop} {tr : Tr} {Us : List Word} {π : IOP Tr}
    (h : π.Ends tr) (hr : (π.full Us).RBR G) : G (tr, Us) := by
  induction π with
  | done => cases h; exact hr
  | send _ _ ih => exact let ⟨m, h⟩ := h; ih m h (hr m)
  | coin => exact h.elim

variable {l₀ : Lab} {s : Str} {ρ : List Lab}
lemma IOP.step_spec [Fintype Ans] {ε : ℝ} {a : Ans} {p : Place Tr Str Ans Lab} (π : IOP Tr)
    (f : π.clear.Format Str Ans) (e : π.step l₀ s a ρ f = some p) :
    (π.clear.Ground ε f → p.π.clear.Ground ε p.fmt) ∧ ∀ l ∈ p.roots, l ∈ ρ ∨ l = l₀ := by
  induction π with
  | done o => cases e
  | send _ _ ih =>
    obtain ⟨m, -, e⟩ := Option.bind_eq_some_iff.1 e
    exact (ih m _ e).imp_left fun q h => q (h m)
  | coin b _ _ _ _ =>
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨fun h => h.2 c, by cases b <;> simp +contextual⟩

lemma IOP.step_rbr [Fintype Ans] {ε : ℝ} (hε : 0 ≤ ε) {G : Tr × List Word → Prop} (D : Lab → Word)
    (π : IOP Tr) (f : π.clear.Format Str Ans) (h : π.clear.Ground ε f)
    (hr : (π.full (ρ.map D)).RBR G) :
    Pr (fun a => ∃ p, π.step l₀ s a ρ f = some p ∧ ¬ (p.π.full (p.roots.map D)).RBR G) ≤ ε := by
  induction π with
  | done o => exact (Pr_false fun a ⟨_, e, _⟩ => nomatch e).trans_le hε
  | send _ _ ih =>
    cases e : f.1 s with
    | none => exact (Pr_false fun a ⟨_, e', _⟩ => by simp [IOP.step, e] at e').trans_le hε
    | some m => simpa only [IOP.step, e, Option.bind_some] using ih m _ (h m) (hr m)
  | coin b ε' Ch next _ =>
    obtain ⟨⟨γ, h1, h2⟩, -⟩ := h
    obtain ⟨bad, b1, b2⟩ : ∃ bad : Ch → Prop, Pr bad ≤ ε' ∧ ∀ c, ¬ bad c →
        ((next c).full ((bif b then ρ ++ [l₀] else ρ).map D)).RBR G := by
      cases b
      · exact hr
      · rw [Bool.cond_true, List.map_append]; exact hr (D l₀)
    refine (Pr_mono fun a ha => ?_).trans ((Pr_union {c | bad c} _ fun c _ => h2 c).trans ?_)
    · obtain ⟨p, e, hp⟩ := ha
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨c, mem_filter.2 ⟨mem_univ _, by_contra fun hb => hp (b2 c hb)⟩, hc⟩
    · rw [mul_div_left_comm]
      exact (mul_le_mul_of_nonneg_left b1 γ.2).trans h1

variable (root : Str → Lab)
/-- the labels inside a query -/
def Query.inside : Query Col Lab Str → List Lab
  | .node _ l r => [l, r]
  | .chain _ l s => [l, root s]
  | _ => []

/-- labels and pointers of the logged queries -/
def seen (log : Log Col Lab Ext Str) : List Lab := log.flatMap fun e => e.2.1 :: e.1.inside root

lemma seen_length (log : Log Col Lab Ext Str) : (seen root log).length ≤ 3 * log.length := by
  induction log with
  | nil => simp [seen]
  | cons e log ih =>
    have : (e.1.inside root).length ≤ 2 := by cases e.1 <;> simp [Query.inside]
    simp only [seen, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

variable {root} {log log' : Log Col Lab Ext Str} {x : Query Col Lab Str} {a : Lab × Ext}
  {start p p' : Place Tr Str (Lab × Ext) Lab} {l l' : Lab} {i i' : ℕ}
lemma inside_seen (h : (x, a) ∈ log) (hl : l ∈ x.inside root) : l ∈ seen root log :=
  List.mem_flatMap.2 ⟨_, h, List.mem_cons_of_mem _ hl⟩

lemma Path.mono (m : log ⊆ log') {d : ℕ} {q : List Bool} {c : Col} (h : Path log d l q c) :
    Path log' d l q c := by
  induction h with
  | leaf h => exact .leaf (m h)
  | node h _ ih => exact .node (m h) ih

lemma descent_new [Inhabited Col] (path : Pos → List Bool) (ha : a.1 ∉ seen root log)
    (hl : l ∈ seen root log ∨ x.round ≠ 0) : descent ((x, a) :: log) path l = descent log path l := by
  have : Path ((x, a) :: log) 0 l = Path log 0 l := funext₂ fun q c => propext ⟨fun h => by
    have old : ∀ {x' a'}, (x', a') ∈ (x, a) :: log → x'.round = 0 →
        a'.1 ∈ seen root log ∨ x.round ≠ 0 → (x', a') ∈ log := fun h h0 hl =>
      (List.mem_cons.1 h).resolve_left fun e => by cases e; exact hl.elim ha (· h0)
    generalize 0 = d at h ⊢
    induction h with
    | leaf h => exact .leaf (old h rfl hl)
    | @node d l r a b p c h _ ih => exact .node (old h rfl hl) (ih (Or.inl
      (inside_seen (old h rfl hl) (by cases b <;> simp [Query.inside])))),
    Path.mono (List.subset_cons_self _ _)⟩
  funext u
  unfold descent
  rw [this]

lemma links_unique (hu : Distinct log) (h : Links log root start i l p)
    (h' : Links log root start i' l' p') (e : l = l') : p = p' := by
  induction h generalizing i' l' p' with
  | init h =>
    cases h' with
    | init => rfl
    | round _ h' => cases hu _ h _ h' e
  | round _ h s ih =>
    cases h' with
    | init h' => cases hu _ h _ h' e
    | round c h' s' =>
      cases hu _ h _ h' e
      cases ih c rfl
      exact Option.some_inj.1 (s.symm.trans s')

lemma links_cons (ha : a.1 ∉ seen root log) (h : Links ((x, a) :: log) root start i l p') :
    Links log root start i l p' ∨ l = a.1 ∧ x.round = i ∧ (x = .init ∧ p' = start ∨ ∃ j l s p,
      x = .chain j l s ∧ Links log root start j l p ∧
        p.π.step (root s) s a p.roots p.fmt = some p') := by
  induction h with
  | init h =>
    rcases List.mem_cons.1 h with e | h
    · cases e; exact Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl (.init h)
  | round _ h s ih =>
    rcases List.mem_cons.1 h with e | h
    · cases e
      exact Or.inr ⟨rfl, rfl, Or.inr ⟨_, _, _, _, rfl,
        ih.resolve_right fun e => by simpa [Query.round] using e.2.1, s⟩⟩
    · exact Or.inl (.round (ih.resolve_right fun e => ha
        (e.1 ▸ inside_seen h (by simp [Query.inside]))) h s)

variable [Fintype Lab] [Fintype Ext] {ε : ℝ}
lemma links_spec (hg : start.π.clear.Ground ε start.fmt) (h0 : start.roots = [])
    (h : Links log root start i l p) :
    p.π.clear.Ground ε p.fmt ∧ ∀ l ∈ p.roots, l ∈ seen root log := by
  induction h with
  | init => exact ⟨hg, by simp [h0]⟩
  | round _ h s ih =>
    exact ⟨(IOP.step_spec _ _ s).1 ih.1, fun l hl => ((IOP.step_spec (ε := ε) _ _ s).2 l hl).elim
      (ih.2 l) fun e => inside_seen h (by simp [Query.inside, e])⟩

variable {Inp : Type} [Fintype Inp] {tag : Inp → Query Col Lab Str}
/-- an invariant of the log that a repeated query keeps and a fresh answer rarely breaks -/
lemma run_invariant {S : Log Col Lab Ext Str → Prop} {u : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u)
    (again : ∀ log e, S log → e ∈ log → S (e :: log))
    (fresh : ∀ log x, S log → Pr (fun a => ¬ S ((x, a) :: log)) ≤ ε + log.length * u)
    (adv : Prog Inp (Lab × Ext)) : ∀ (n : ℕ) (log : Log Col Lab Ext Str)
      (fix : (Inp → Lab × Ext) → Inp → Lab × Ext), adv.Bound n → S log →
      (∀ x, (∀ H, fix H x = H x) ∨ ∃ a, (tag x, a) ∈ log ∧ ∀ H, fix H x = a) →
      Pr (fun H => ¬ S (adv.run tag (fix H) log)) ≤ n * ε + (n * log.length + n ^ 2 / 2) * u := by
  induction adv with
  | stop => exact fun n log fix _ h _ => (Pr_false fun _ => not_not.2 h).trans_le (by positivity)
  | ask x next ih =>
    rintro (_ | n) log fix hb h hf
    · exact hb.elim
    have h0 : (0 : ℝ) ≤ log.length * u := by positivity
    rcases hf x with hx | ⟨a, ha, hx⟩
    · refine (Pr_update _ x).trans ((Pr_prod_le (Bad := fun a => ¬ S ((tag x, a) :: log))
        (q := n * ε + (n * (log.length + 1 : ℕ) + n ^ 2 / 2) * u) zero_le_one (by positivity)
        (fun _ _ => Pr_le_one _) fun a ha => ?_).trans ?_)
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
      refine (ih a n _ fix (hb a) (again _ _ h ha) fun y => (hf y).imp_right
        fun ⟨b, hb, hy⟩ => ⟨b, List.mem_cons_of_mem _ hb, hy⟩).trans ?_
      rw [List.length_cons]
      push_cast
      nlinarith

variable [Inhabited Col] {path : Pos → List Bool} {G : Tr × List (Pos → Col) → Prop}
/-- labels are distinct, and every chain is at a safe position for the words under its roots -/
def Sure (root : Str → Lab) (start : Place Tr Str (Lab × Ext) Lab) (path : Pos → List Bool)
    (G : Tr × List (Pos → Col) → Prop) (log : Log Col Lab Ext Str) : Prop := (Distinct log ∧
  ∀ i l p, Links log root start i l p → (p.π.full (p.roots.map (descent log path))).RBR G) ∧
  Settled log root path

lemma Sure.again {e} (h : Sure root start path G log) (hx : e ∈ log) :
    Sure root start path G (e :: log) := by
  have m : e :: log ⊆ log := List.cons_subset.2 ⟨hx, List.Subset.refl _⟩
  have : Path (e :: log) = Path log := by
    funext d l p c
    exact propext ⟨Path.mono m, Path.mono (List.subset_cons_self _ _)⟩
  have : descent (e :: log) path = descent log path := by unfold descent; rw [this]
  refine ⟨⟨fun e he e' he' => h.1.1 e (m he) e' (m he'), fun i l p hc => ?_⟩, fun j l s a old ho => ?_⟩
  · rw [this]
    refine h.1.2 i l p ?_
    induction hc with
    | init h => exact .init (m h)
    | round _ h s ih => exact .round ih (m h) s
  · rw [this]
    rcases List.suffix_cons_iff.1 ho with e | ho
    exacts [by cases e; rfl, h.2 _ _ _ _ _ ho]

lemma Sure.fresh (hε : 0 ≤ ε) (hg : start.π.clear.Ground ε start.fmt) (h0 : start.roots = [])
    (hG : (start.π.full []).RBR G) (h : Sure root start path G log) (x : Query Col Lab Str) :
    Pr (fun a => ¬ Sure root start path G ((x, a) :: log)) ≤
      ε + log.length * (3 / Fintype.card Lab) := by
  obtain ⟨h, hs⟩ := h
  refine le_trans ?_ ((Pr_or_le (fun a => ∃ j l s p, x = .chain j l s ∧ Links log root start j l p ∧
    ∃ p', p.π.step (root s) s a p.roots p.fmt = some p' ∧
      ¬ (p'.π.full (p'.roots.map (descent log path))).RBR G) fun a => a.1 ∈ seen root log).trans
    (add_le_add ?_ ((Pr_fst fun l => l ∈ seen root log).trans ?_)))
  · apply Pr_mono
    refine fun a hn => by_contra fun ha => hn ?_
    rw [not_or] at ha
    refine ⟨⟨fun e he e' he' hl => ?_, fun i l p hc => ?_⟩, fun j l s b old ho => ?_⟩
    · have ht : ∀ e ∈ log, e.2.1 ≠ a.1 := fun e he e' => ha.2
        (List.mem_flatMap.2 ⟨e, he, e' ▸ List.mem_cons_self⟩)
      rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
      exacts [rfl, (ht _ he' hl.symm).elim, (ht _ he hl).elim, h.1 _ he _ he' hl]
    · rcases links_cons ha.2 hc with hc | ⟨-, -, ⟨-, rfl⟩ | ⟨j, l, s, p₀, rfl, hr, hs⟩⟩
      · rw [List.map_congr_left fun l hl => descent_new path ha.2 (Or.inl ((links_spec hg h0 hc).2 l hl))]
        exact h.2 _ _ _ hc
      · rwa [h0]
      · rw [List.map_congr_left fun _ _ => descent_new (x := .chain j l s) path ha.2
          (Or.inr (Nat.succ_ne_zero j))]
        exact by_contra fun hn => ha.1 ⟨_, _, _, _, rfl, hr, _, hs, hn⟩
    · rcases List.suffix_cons_iff.1 ho with e | ho
      · cases e; exact descent_new path ha.2 (Or.inr (Nat.succ_ne_zero j))
      · rw [descent_new path ha.2 (Or.inl (inside_seen (ho.subset List.mem_cons_self)
          (by simp [Query.inside]))), hs _ _ _ _ _ ho]
  · by_cases hr : ∃ j l s p, x = .chain j l s ∧ Links log root start j l p
    swap
    · exact (Pr_false fun a ⟨_, _, _, _, e, h, _⟩ => hr ⟨_, _, _, _, e, h⟩).trans_le hε
    obtain ⟨j, l, s, p, rfl, hc⟩ := hr
    refine (Pr_mono fun a ⟨_, _, _, p', e, hc', ha⟩ => ?_).trans (IOP.step_rbr (l₀ := root s) (s := s)
      hε _ _ _ (links_spec hg h0 hc).1 (h.2 _ _ _ hc))
    cases e
    cases links_unique h.1 hc hc' rfl
    exact ha
  · rw [mul_div_assoc', mul_comm]
    exact_mod_cast Pr_le_of_card (n := 3 * log.length) ((card_le_card fun l hl => by
      simpa using hl).trans ((List.toFinset_card_le (seen root log)).trans (seen_length root log)))

theorem trees_knowledge {π : IOP Tr} {reads : Tr → Set (ℕ × Pos)} {acc : Tr → (ℕ → Pos → Col) → Prop}
    {good : Tr → List (Pos → Col) → Prop}
    (loc : ∀ tr U U', (∀ q ∈ reads tr, U q.1 q.2 = U' q.1 q.2) → acc tr U → acc tr U')
    (h : (π.full []).RBR fun o => acc o.1 (o.2.getD · default) → good o.1 o.2)
    (fmt : π.clear.Format Str (Lab × Ext)) (hε : 0 ≤ ε) (hg : π.clear.Ground ε fmt)
    (root : Str → Lab) (path : Pos → List Bool) (tag : Inp → Query Col Lab Str) {n : ℕ}
    {adv : Prog Inp (Lab × Ext)} (hb : adv.Bound n) :
    Pr (fun H : Inp → Lab × Ext => ¬ Settled (adv.run tag H []) root path ∨ ∃ roots tr,
      AcceptsTrees (adv.run tag H []) root ⟨π, fmt, []⟩ path reads acc roots tr ∧
      ¬ good tr (roots.map (descent (adv.run tag H []) path))) ≤
      n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) := by
  have := run_invariant (tag := tag) (S := Sure root ⟨π, fmt, []⟩ path _) hε (by positivity)
    (fun _ _ => Sure.again) (fun _ x q => q.fresh hε hg rfl h x) adv n [] id hb
    ⟨⟨by simp [Distinct], fun _ _ _ hc => by cases hc <;> contradiction⟩, by simp [Settled]⟩
    fun _ => Or.inl fun _ => rfl
  refine le_trans ?_ (this.trans_eq (by simp; ring))
  apply Pr_mono
  rintro H (hn | ⟨_, tr, ⟨⟨i, l, p, h1, he, rfl⟩, cols, h2, h3⟩, hn⟩) ⟨⟨hu, hc⟩, hs⟩
  · exact hn hs
  refine hn (he.good (hc _ _ _ h1) (loc tr _ _ (fun q hq => ?_) h3))
  obtain ⟨l, hl, hp⟩ := h2 q hq
  have : ∃ c, Path (adv.run tag H []) 0 l (path q.2) c := ⟨_, hp⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Option.mem_def.1 hl, Option.map_some,
    Option.getD_some, id, descent, dite_eq_left this]
  exact path_unique hu hp this.choose_spec rfl

section Verifier
omit [Fintype Lab] [Fintype Ext] [Inhabited Col] [Fintype Inp]
variable {Out Out' : Type} {H : Inp → Lab × Ext} {F : Log Col Lab Ext Str} {r : Out}
lemma Prog.sub_run (p : Prog Inp (Lab × Ext)) : ∀ log, log ⊆ p.run tag H log := by
  induction p with
  | stop => exact List.Subset.refl
  | ask x next ih => exact fun log => List.Subset.trans (List.subset_cons_self _ _) (ih _ _)

/-- some run of `p` ends with the log `F` and the output `r` -/
def Reach (tag : Inp → Query Col Lab Str) (H : Inp → Lab × Ext) (F : Log Col Lab Ext Str) (r : Out)
    (p : Alg Inp (Lab × Ext) (Option Out)) : Prop := (∃ log, p.prog.run tag H log = F) ∧ p.out H = some r

lemma Reach.bind {f : Out' → Alg Inp (Lab × Ext) (Option Out)} {p : Alg Inp (Lab × Ext) Out'}
    (h : Reach tag H F r (p.bind f)) : ∃ o, Reach tag H F r (f o) := by
  induction p with
  | stop o => exact ⟨o, h⟩
  | ask x next ih => exact let ⟨⟨_, e⟩, h⟩ := h; ih _ ⟨⟨_, e⟩, h⟩

lemma Reach.ite {c : Prop} [Decidable c] {p : Alg Inp (Lab × Ext) (Option Out)}
    (h : Reach tag H F r (if c then p else .stop none)) : c ∧ Reach tag H F r p := by
  split_ifs at h with hc
  exacts [⟨hc, h⟩, nomatch h.2]

lemma Reach.hash {k : Lab × Ext → Alg Inp (Lab × Ext) (Option Out)}
    (h : Reach tag H F r (hashThen tag x k)) : ∃ a, (x, a) ∈ F ∧ Reach tag H F r (k a) := by
  unfold hashThen at h
  split_ifs at h with hc
  · obtain ⟨⟨log, e⟩, h⟩ := h
    refine ⟨H hc.choose, ?_, ⟨_, e⟩, h⟩
    have := e ▸ Prog.sub_run (tag := tag) (H := H) (k (H hc.choose)).prog _ List.mem_cons_self
    rwa [hc.choose_spec] at this
  · exact nomatch h.2

lemma Reach.one {c : Col} : ∀ {bits sib d} {k : Lab → Alg Inp (Lab × Ext) (Option Out)},
    Reach tag H F r (checkPath tag c d bits sib k) → ∃ l, Path F d l bits c ∧ Reach tag H F r (k l)
  | [], _, _, _, h => let ⟨a, m, h⟩ := Reach.hash h; ⟨a.1, .leaf m, h⟩
  | _ :: _, [], _, _, h => nomatch h.2
  | b :: bits, l' :: sib, d, k, h => by
    rw [checkPath] at h
    obtain ⟨l, hl, h⟩ := Reach.one h
    obtain ⟨a, m, h⟩ := h.hash
    exact ⟨a.1, .node m (by cases b <;> exact hl), h⟩

lemma Reach.paths {pf : Argument Tr Str Col Lab Pos} {r : List Lab × Tr} : ∀ {qs},
    Reach tag H F r (checkPaths tag path pf ρ qs) → (ρ, pf.tr) = r ∧
      ∀ q ∈ qs, ∃ l ∈ ρ[q.1]?, Path F 0 l (path q.2) (pf.cols q.1 q.2)
  | [], h => ⟨Option.some_inj.1 h.2, by simp⟩
  | q :: qs, h => by
    rw [checkPaths] at h
    obtain ⟨l, hl, h⟩ := h.one
    exact (Reach.paths h.ite.2).imp_right fun t => List.forall_mem_cons.2 ⟨⟨l, h.ite.1, hl⟩, t⟩

lemma Reach.chain {k : Place Tr Str (Lab × Ext) Lab → Alg Inp (Lab × Ext) (Option Out)} :
    ∀ {strs i l p}, Links F root start i l p → Reach tag H F r (checkChain root tag k strs i l p) →
      ∃ i l p, Links F root start i l p ∧ Reach tag H F r (k p)
  | [], _, _, _, c, h => ⟨_, _, _, c, h⟩
  | s :: strs, i, l, p, c, h => by
    rw [checkChain] at h
    obtain ⟨a, m, h⟩ := h.hash
    cases e : p.π.step (root s) s a p.roots p.fmt <;> rw [e] at h
    exacts [(nomatch h.2), Reach.chain (.round c m e) h]

lemma Reach.accepts {reads : Tr → List (ℕ × Pos)} {acc : Tr → (ℕ → Pos → Col) → Prop} {tr : Tr}
    {pf : Argument Tr Str Col Lab Pos} (h : Reach tag H F (ρ, tr) (verify root start tag path reads acc pf)) :
    AcceptsTrees F root start path (fun tr => {q | q ∈ reads tr}) acc ρ tr := by
  obtain ⟨a, m, h⟩ := h.hash
  obtain ⟨i, l, p, c, h⟩ := Reach.chain (.init m) h
  obtain ⟨e, t⟩ := h.ite.2.paths
  cases e
  exact ⟨⟨i, l, p, c, h.ite.1.1, rfl⟩, pf.cols, t, h.ite.1.2⟩

section
variable (hF : ∀ e ∈ F, (∃ y, tag y = e.1) ∧ ∀ y, tag y = e.1 → H y = e.2)
include hF
lemma out_hash (m : (x, a) ∈ F) (k : Lab × Ext → Alg Inp (Lab × Ext) (Option Out)) :
    (hashThen tag x k).out H = (k a).out H := by
  rw [hashThen, dite_eq_left (hF _ m).1, Alg.out, (hF _ m).2 _ (hF _ m).1.choose_spec]

lemma out_path {d : ℕ} {bits : List Bool} {c : Col} (h : Path F d l bits c) : ∃ sib,
    ∀ k : Lab → Alg Inp (Lab × Ext) (Option Out), (checkPath tag c d bits sib k).out H = (k l).out H := by
  induction h with
  | leaf m => exact ⟨[], fun k => out_hash hF m _⟩
  | @node d l r a b p c m _ ih =>
    obtain ⟨sib, ih⟩ := ih
    exact ⟨(bif b then l else r) :: sib, fun k => (ih _).trans (by cases b <;> exact out_hash hF m _)⟩

lemma out_chain (h : Links F root start i l p) : ∃ strs, ∀ rest,
    ∀ k : _ → Alg Inp (Lab × Ext) (Option Out), (hashThen tag .init fun a =>
      checkChain root tag k (strs ++ rest) 0 a.1 start).out H = (checkChain root tag k rest i l p).out H := by
  induction h with
  | init m => exact ⟨[], fun _ _ => out_hash hF m _⟩
  | @round i l p s a p' _ m e ih =>
    obtain ⟨strs, ih⟩ := ih
    exact ⟨strs ++ [s], fun rest k => by
      rw [List.append_assoc, ih, List.singleton_append, checkChain, out_hash hF m, e]; rfl⟩

theorem verify_accepts {reads : Tr → List (ℕ × Pos)} {acc : Tr → (ℕ → Pos → Col) → Prop} {tr : Tr}
    (h : AcceptsTrees F root start path (fun tr => {q | q ∈ reads tr}) acc ρ tr) :
    ∃ pf, (verify root start tag path reads acc pf).out H = some (ρ, tr) := by
  obtain ⟨⟨i, l, p, c, he, rfl⟩, cols, h1, h2⟩ := h
  choose! sib hs using fun q (hq : q ∈ reads tr) => show ∃ sib, ∃ l ∈ p.roots[q.1]?, _ from
    let ⟨l, a, b⟩ := h1 q hq; let ⟨sib, b⟩ := out_path (Out := List Lab × Tr) hF b; ⟨sib, l, a, b⟩
  have key : ∀ strs, ∀ qs ⊆ reads tr,
      (checkPaths tag path ⟨strs, tr, cols, sib⟩ p.roots qs).out H = some (p.roots, tr) := fun strs qs => by
    induction qs with
    | nil => exact fun _ => rfl
    | cons q qs ih =>
      intro hq
      obtain ⟨l, a, b⟩ := hs q (hq List.mem_cons_self)
      rw [checkPaths, b, ite_eq_left (Option.mem_def.1 a)]
      exact ih (List.subset_of_cons_subset hq)
  obtain ⟨strs, e⟩ := out_chain (Out := List Lab × Tr) hF c
  exact ⟨⟨strs ++ [], tr, cols, sib⟩, (e _ _).trans ((congrArg (Alg.out H) (ite_eq_left ⟨he, h2⟩)).trans
    (key _ _ (List.Subset.refl _)))⟩
end
end Verifier

theorem program_knowledge {π : IOP Tr} {reads : Tr → List (ℕ × Pos)}
    {acc : Tr → (ℕ → Pos → Col) → Prop} {good : Tr → List (Pos → Col) → Prop}
    (loc : ∀ tr U U', (∀ q ∈ reads tr, U q.1 q.2 = U' q.1 q.2) → acc tr U → acc tr U')
    (h : (π.full []).RBR fun o => acc o.1 (o.2.getD · default) → good o.1 o.2)
    (fmt : π.clear.Format Str (Lab × Ext)) (hε : 0 ≤ ε) (hg : π.clear.Ground ε fmt)
    (root : Str → Lab) (path : Pos → List Bool) (tag : Inp → Query Col Lab Str) {n : ℕ}
    (adv : Alg Inp (Lab × Ext) (Argument Tr Str Col Lab Pos))
    (hb : (adv.bind (verify root ⟨π, fmt, []⟩ tag path reads acc)).prog.Bound n) :
    Pr (fun H : Inp → Lab × Ext => ∃ roots tr,
      (adv.bind (verify root ⟨π, fmt, []⟩ tag path reads acc)).out H = some (roots, tr) ∧ ¬ good tr
        (roots.map (descent ((adv.bind (verify root ⟨π, fmt, []⟩ tag path reads acc)).prog.run tag H [])
          path))) ≤ n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) := by
  refine le_trans (Pr_mono ?_) (trees_knowledge (reads := fun tr => {q | q ∈ reads tr}) loc h fmt hε
    hg root path tag hb)
  rintro H ⟨roots, tr, e, hn⟩
  obtain ⟨pf, h⟩ := Reach.bind ⟨⟨[], rfl⟩, e⟩
  exact Or.inr ⟨roots, tr, h.accepts, hn⟩

omit [Fintype Lab] [Fintype Ext] [Inhabited Col] [Fintype Inp] in
theorem rbr_last {Pa Ch : Type} [Fintype Ch] (past : IOP Pa) (ε : ℝ≥0) (last : Pa → Ch → Proto Tr)
    (Us : List Word) (G : Tr × List Word → Prop) :
    ((past.bind fun a => .coin true ε Ch fun c => (last a c).plain).full Us).RBR G ↔
      (past.full Us).RBR fun o => ∀ U, (Proto.coin ε Ch (last o.1)).RBR fun tr => G (tr, o.2 ++ [U]) := by
  simp only [IOP.full_bind, IOP.full, Proto.full_plain, Proto.rbr_bind, Proto.RBR]

omit [Fintype Lab] [Fintype Ext] [Inhabited Col] [Fintype Inp] in
theorem full_last {Pa Ch : Type} [Fintype Ch] (past : IOP Pa) (ε : ℝ≥0) (last : Pa → Ch → Proto Tr)
    (Us : List Word) : (past.bind fun a => .coin true ε Ch fun c => (last a c).plain).full Us =
      (past.full Us).bind fun o => .send Word fun U => .coin ε Ch fun c =>
        (last o.1 c).bind fun tr => .done (tr, o.2 ++ [U]) := by
  simp only [IOP.full_bind, IOP.full, Proto.full_plain]

open Polynomial in
theorem stacked_knowledge {n : ℕ} {B K L W M Ch Q St Wit Pa O : Type} [Field B] [Field K] [Field L]
    [Algebra B K] [Algebra B L] [Fintype W] [Fintype M] [Fintype Ch] [Fintype Q] {Dom : Finset B}
    {s N : ℕ} {Off : Set (Fin s → M → Dom → K)} {ε₁ εq : ℝ≥0} {z : Ch → Fin s → W → K[X]}
    {pts : Q → Set Dom} {ext : (W → M → Dom → B) → Finset Dom → Option Wit} {past : IOP Pa}
    {π : Pa → Ch → St → Proto O} {idx : Pa → ℕ} {old : Pa → O → List (ℕ × Pos)}
    {fin : Pa → O → (ℕ → Pos → Col) → Final (W × M) L} {Rel : Pa → List (Pos → Col) → St → Wit → Prop}
    (hold : ∀ a o, ∀ q ∈ old a o, q.1 < idx a)
    (loc : ∀ a o U U', (∀ q ∈ old a o, U q.1 q.2 = U' q.1 q.2) → fin a o U = fin a o U')
    (h : (past.full []).RBR fun p => p.2.length = idx p.1 ∧ (compile Off ε₁ z N (fun χ st =>
      (π p.1 χ st).bind fun o => .done (fin p.1 o (p.2.getD · default))) εq pts ext).Knowledge
        (Rel p.1 p.2))
    (off : Col → Fin s → M → K) (row : Col → W → M → B)
    (hOff : ∀ cols : Dom → Col, (fun a c x => off (cols x) a c) ∈ Off) (pos : Dom → Pos)
    {list : Q → List Dom} (hl : ∀ q, ∀ x ∈ pts q, x ∈ list q)
    (fmt : (stacked K M s N past ε₁ π εq Q).clear.Format Str (Lab × Ext)) (hε : 0 ≤ ε)
    (hg : Proto.Ground ε _ fmt) (root : Str → Lab) (path : Pos → List Bool)
    (tag : Inp → Query Col Lab Str) (adv : Alg Inp (Lab × Ext) (Argument _ Str Col Lab Pos)) :
    let game := adv.bind (verify root ⟨_, fmt, []⟩ tag path
      (fun tr => old tr.past tr.out ++ (list tr.q).map fun x => (idx tr.past, pos x))
      fun tr U => (tr.state z off row idx pos fin U).accepts (pts tr.q))
    game.prog.Bound n → Pr (fun H : Inp → Lab × Ext => ∃ roots tr, game.out H = some (roots, tr) ∧
      let Us := roots.map (descent (game.prog.run tag H []) path)
      let p := tr.state z off row idx pos fin (Us.getD · default)
      ¬ ∃ w ∈ ext p.U p.S, Rel tr.past Us.dropLast p.st w) ≤
      n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) := by
  intro game hb
  have := program_knowledge (π := stacked K M s N past ε₁ π εq Q)
    (reads := fun tr => old tr.past tr.out ++ (list tr.q).map fun x => (idx tr.past, pos x))
    (acc := fun tr U => (tr.state z off row idx pos fin U).accepts (pts tr.q))
    (good := fun tr Us => ∃ w ∈ ext (tr.state z off row idx pos fin (Us.getD · default)).U
      (tr.state z off row idx pos fin (Us.getD · default)).S, Rel tr.past Us.dropLast
        (tr.state z off row idx pos fin (Us.getD · default)).st w)
    (fun tr U U' e ha => ?_) ?_ fmt hε hg root path tag adv hb
  · exact this
  · rw [Record.state, ← loc _ _ U U' fun q hq => e q (List.mem_append_left _ hq)]
    refine ⟨ha.1, fun x hx => ?_⟩
    simpa only [Record.state, Transcript.state, agree, mem_filter,
      e _ (List.mem_append_right _ (List.mem_map_of_mem (hl _ x hx)))] using ha.2 x hx
  · rw [stacked, IOP.full_bind, Proto.rbr_bind]
    refine h.mono fun ⟨a, Us⟩ ⟨h1, h2⟩ U => ?_
    obtain ⟨bad, b1, b2⟩ := h2 (⟨_, hOff fun x => U (pos x)⟩, fun i c x => row (U (pos x)) i c)
    refine ⟨bad, b1, fun χ hχ g st => ?_⟩
    have := (Proto.rbr_bind _ _).1 ((Proto.rbr_bind _ _).1 ((Proto.rbr_bind _ _).1 (b2 χ hχ g st)))
    simp only [IOP.full_bind, Proto.full_plain, Proto.rbr_bind]
    refine this.mono fun o ⟨bad, c1, c2⟩ => ⟨bad, c1, fun q hq => ?_⟩
    have e1 : (Us ++ [U]).getD (idx a) default = U := by
      rw [← show Us.length = idx a from h1]; simp
    have e2 := loc a o ((Us ++ [U]).getD · default) (Us.getD · default) fun q hq => by
      rw [List.getD_append _ _ _ _ ((hold a o q hq).trans_eq (show Us.length = idx a from h1).symm)]
    simp only [IOP.full, Proto.RBR, Record.state, e1, e2, List.dropLast_concat]
    exact c2 q hq

/-- a query list that holds an accepted proof with two trees and a last message that is not hashed -/
example : AcceptsTrees (Col := ℕ) (Lab := ℕ) (Ext := Bool) (Str := ℕ)
    [(.chain 1 5 2, 6, true), (.chain 0 4 3, 5, false), (.init, 4, false),
      (.node 0 1 2, 3, false), (.leaf 20, 2, false), (.leaf 10, 1, false)] id
    ⟨.coin true 0 Bool fun _ => .coin true 0 Bool fun q => .send ℕ fun m => .done (q, m),
      (fun a => some a.2, fun _ => (fun a => some a.2, fun _ => (some, fun _ => ()))), []⟩
    (fun x : Option Bool => x.toList) (fun tr => {(0, some tr.1), (1, none)})
    (fun tr U => U 0 (some tr.1) = tr.2 ∧ U 1 none = tr.2) [3, 2] (true, 20) := by
  refine ⟨⟨2, 6, _, .round (a := (6, true)) (s := 2) (.round (a := (5, false)) (s := 3)
    (.init (a := (4, false)) (by simp)) (by simp) rfl) (by simp) rfl, ⟨20, rfl⟩, rfl⟩, fun _ _ => 20,
    ?_, rfl, rfl⟩
  rintro _ (rfl | rfl)
  · exact ⟨3, rfl, .node (a := (3, false)) (l := 1) (r := 2) (by simp) (.leaf (a := (2, false)) (by simp))⟩
  · exact ⟨2, rfl, .leaf (a := (2, false)) (by simp)⟩
end PolyMultLevels
