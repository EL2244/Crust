import VrfRefine.Raw.Proof.ChainTables
/-! # Chains: the real run against the ideal run that draws each head early -/
noncomputable section
namespace VrfRefine.Raw.Proof
open Classical Common Function Vrf.Core Vrf.Handles Vrf.Early
open scoped ENNReal
variable {S U P D B α : Type} {m n : ℕ} (β : PMF B)

theorem keeps_left {Q : Type} {R : Q → Type} (ν : (x : Q) → PMF (R x)) (x : Q) (Z : Strs S B) (M : Tab R) :
    under (ro ν) (keeps fun _ => β) (.inl x) (Z, M) = (ro ν x M).map fun r => (r.1, Z, r.2) :=
  ext_mean fun ψ => by simp only [mean_under, keeps, mean_lawWith_map, lawWith_call, mean_map]
theorem keeps_right {Q : Type} {R : Q → Type} (ν : (x : Q) → PMF (R x)) (s : S) (Z : Strs S B) (M : Tab R) :
    under (ro ν) (keeps fun _ => β) (.inr s) (Z, M) = (hash β s Z).map fun r => (r.1, r.2, M) := ext_mean fun ψ => by
  rw [mean_under, mean_map]
  rcases h : Z s with _ | v
  · rw [mean_ro_none _ h]; simp only [keeps, h, mean_lawWith_map, mean_lawWith_sample]; rfl
  · rw [mean_ro_some _ h]; simp only [keeps, h, mean_lawWith_pure]

variable (c : Chain S U P D B m)
abbrev Both := Two (fun _ : S => B) c.Ans
abbrev St := (D → Option U) × Strs S B × Tab c.Ans
abbrev model : Host c.Ans (Tab c.Ans) := ro (c.laws β)
def reply : (x : S ⊕ U ⊕ P) → Prog S (fun _ => B) (Both c x) | .inl s => call s | .inr x => (c.bridge β).read x
def serving : (x : S ⊕ U ⊕ P) → (D → Option U) → Prog _ (Two c.Ans fun _ : S => B) (Both c x × (D → Option U))
  | .inl s, t => (c.bridge β).back s t | .inr x, t => (·, t) <$> call (R := Two c.Ans fun _ : S => B) (.inl x)
/-- The host of the ideal run: noted seeds, the private table, and the model's table. -/
def late : Host (Both c) (St c) := under (under (model β c) (keeps fun _ => β)) (serving β c)
/-- The same, which draws the head of each seeded point that is called. -/
def early : Host (Both c) (St c)
  | .inr (.inl u), s => (hash β (c.head u) s.2.1).bind fun r => late β c (.inr (.inl u)) (s.1, r.2, s.2.2)
  | x, s => late β c x s
theorem real_eq (p : Prog _ (Both c) Prop) : (Env.random fun _ => β).Pr ((c.bridge β).real p) =
    (out (hash β) (p.via (reply β c)) (fun _ => none) ind).toReal := by
  rw [pr_eq_out]
  refine congrArg _ ((mean_pure _ _).trans (congrArg (fun h => out (hash β) (p.via h) _ ind) (funext fun x => ?_)))
  cases x <;> rfl
theorem chain_ideal_eq (p : Prog _ (Both c) Prop) : (Env.random (c.laws β)).Pr ((c.bridge β).ideal p) =
    (out (late β c) p (fun _ => none, fun _ => none, fun _ => none) ind).toReal := by
  rw [pr_eq_out]
  refine congrArg _ ((mean_pure _ _).trans ((out_serve _ _ _ _ _ _).trans ((out_serve _ _ _ _ _ _).trans
    (congrArg (fun h => out (under _ h) p _ ind) (funext fun x => ?_)))))
  cases x <;> rfl
theorem late_point (x K Z M) : late β c (.inr x) (K, Z, M) = (model β c x M).map fun r => (r.1, K, Z, r.2) :=
  ext_mean fun ψ => by simp only [late, mean_under, serving, mean_lawWith_map, lawWith_call, mean_map, keeps_left]
theorem late_string (s K) :
    (∃ y, c.plain y = s ∧ ∀ Z M, late β c (.inl s) (K, Z, M) = (model β c (.inr y) M).map fun r => (r.1, K, Z, r.2)) ∨
    (∃ u, c.head u = s ∧ ∀ Z M, late β c (.inl s) (K, Z, M) = (hash β s Z).map fun r =>
      (r.1, update K (c.seed r.1) ((K (c.seed r.1)).or (some u)), r.2, M)) ∨
    (∃ d i u, c.lane (d, i) = s ∧ K d = some u ∧
      ∀ Z M, late β c (.inl s) (K, Z, M) = (model β c (.inl u) M).map fun r => (r.1 i, K, Z, r.2)) ∨
    (∀ y, c.plain y ≠ s) ∧ (∀ u, c.head u ≠ s) ∧ (∀ d i u, c.lane (d, i) = s → K d ≠ some u) ∧
      ∀ Z M, late β c (.inl s) (K, Z, M) = (hash β s Z).map fun r => (r.1, K, r.2, M) := by
  by_cases h₁ : ∃ y, c.plain y = s
  · refine .inl ⟨_, h₁.choose_spec, fun Z M => ext_mean fun ψ => ?_⟩
    simp only [late, mean_under, serving, Chain.bridge, dif_pos h₁, mean_lawWith_map, lawWith_call, mean_map, keeps_left]
  by_cases h₂ : ∃ u, c.head u = s
  · refine .inr (.inl ⟨_, h₂.choose_spec, fun Z M => ext_mean fun ψ => ?_⟩)
    simp only [late, mean_under, serving, Chain.bridge, dif_neg h₁, dif_pos h₂, mean_lawWith_map, lawWith_call, mean_map, keeps_right]
  by_cases h₃ : ∃ y u, c.lane y = s ∧ K y.1 = some u
  · refine .inr (.inr (.inl ⟨_, h₃.choose.2, _, h₃.choose_spec.choose_spec.1, h₃.choose_spec.choose_spec.2,
      fun Z M => ext_mean fun ψ => ?_⟩))
    simp only [late, mean_under, serving, Chain.bridge, dif_neg h₁, dif_neg h₂, dif_pos h₃, mean_lawWith_map, lawWith_call, mean_map,
      keeps_left]
  · refine .inr (.inr (.inr ⟨fun y e => h₁ ⟨y, e⟩, fun u e => h₂ ⟨u, e⟩, fun d i u e k => h₃ ⟨_, u, e, k⟩,
      fun Z M => ext_mean fun ψ => ?_⟩))
    simp only [late, mean_under, serving, Chain.bridge, dif_neg h₁, dif_neg h₂, dif_neg h₃, mean_lawWith_map, lawWith_call, mean_map,
      keeps_right]
theorem early_bad (x s) (h : Bad c s.2.1) : ∀ r ∈ (early β c x s).support, Bad c r.2.2.1 := by
  obtain ⟨K, Z, M⟩ := s
  rcases x with s | u | y <;> simp only [early, late_point, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  · rcases late_string β c s K with ⟨_, -, e⟩ | ⟨_, -, e⟩ | ⟨_, _, _, -, -, e⟩ | ⟨-, -, -, e⟩ <;>
      simp only [e, PMF.mem_support_map_iff] <;> rintro _ ⟨r, hr, rfl⟩
    exacts [h, h.keeps hr, h, h.keeps hr]
  · rintro _ ⟨r, hr, _, -, rfl⟩; exact h.keeps hr
  · rintro _ ⟨r, -, rfl⟩; exact h

/-- The real table T is the private table, with plain strings and the lanes of heads read from the model's table. -/
structure Rel (K : D → Option U) (Z : Strs S B) (M : Tab c.Ans) (T : Strs S B) : Prop where
  good : ¬ Bad c Z
  plain : ∀ y, T (c.plain y) = M (.inr y)
  lane : ∀ u d i, Has c Z u d → T (c.lane (d, i)) = (M (.inl u)).map (· i)
  rest : ∀ s, (∀ y, c.plain y ≠ s) → (∀ u d i, Has c Z u d → c.lane (d, i) ≠ s) → T s = Z s
  unread : ∀ u, Z (c.head u) = none → M (.inl u) = none
  noted : ∀ d u, K d = some u → Has c Z u d
variable {β c} {K : D → Option U} {Z T : Strs S B} {M : Tab c.Ans} (R : Roles c) (h : Rel c K Z M T)
include R h
/-- A string that both runs draw alike. -/
theorem Rel.own {s : S} (np : ∀ y, c.plain y ≠ s) (nl : ∀ u d i, Has c Z u d → c.lane (d, i) ≠ s) {F G : B × Strs S B → ℝ≥0∞}
    (le : ∀ v Z' T', Z' s = some v → Bad c Z' ∨ Rel c K Z' M T' → F (v, T') ≤ G (v, Z')) :
    mean (hash β s T) F ≤ mean (hash β s Z) G := by
  have e := h.rest s np nl
  rcases o : Z s with _ | v
  swap; · rw [mean_ro_some _ o, mean_ro_some _ (e.trans o)]; exact le _ _ _ o (.inr h)
  rw [mean_ro_none _ o, mean_ro_none _ (e.trans o)]
  refine mean_mono _ fun v _ => le _ _ _ (setAt_self ..) (or_iff_not_imp_left.2 fun g => ⟨g, fun y => ?_, fun u d i k => ?_,
    fun s' a b => ?_, fun u k => h.unread u ?_, fun d u k => (h.noted d u k).keeps o⟩)
  · rw [setAt_ne _ _ (np y), h.plain]
  · rcases k.cases with ⟨rfl, -⟩ | k'
    · have no u' : ¬ Has c Z u' d := fun k' => g ⟨u, d, k, .inl ⟨u', by rintro rfl; obtain ⟨_, k', -⟩ := k'; simp [o] at k', k'.keeps o⟩⟩
      rw [setAt_ne _ _ (R.hl _ _).symm, h.unread u o, h.rest _ (fun y => (R.lp _ y).symm) fun u' d' i' k' e => by
        cases R.lane e; exact no u' k']
      rcases o' : Z (c.lane (d, i)) with _ | w; exacts [rfl, (g ⟨u, d, k, .inr (.keeps o ⟨i, w, o'⟩)⟩).elim]
    · rw [setAt_ne _ _ (nl u d i k'), h.lane u d i k']
  · by_cases e : s' = s
    · subst e; rw [setAt_self, setAt_self]
    · rw [setAt_ne _ _ e, setAt_ne _ _ e, h.rest s' a fun u d i k => b u d i (k.keeps o)]
  · by_cases e : c.head u = s
    · rw [e, setAt_self] at k; cases k
    · rwa [setAt_ne _ _ e] at k
theorem Rel.flat (y : P) {F : B × Strs S B → ℝ≥0∞} {G : B × Tab c.Ans → ℝ≥0∞}
    (le : ∀ v M' T', Rel c K Z M' T' → F (v, T') ≤ G (v, M')) : mean (hash β (c.plain y) T) F ≤ mean (model β c (.inr y) M) G := by
  have e := h.plain y
  rcases o : M (.inr y) with _ | v
  swap; · rw [mean_ro_some _ o, mean_ro_some _ (e.trans o)]; exact le _ _ _ h
  rw [mean_ro_none _ o, mean_ro_none _ (e.trans o)]
  refine mean_mono _ fun v _ => le _ _ _ ⟨h.good, fun y' => ?_, fun u d i k => ?_, fun s a b => ?_, fun u k => ?_, h.noted⟩
  · by_cases e : y' = y
    · subst e; rw [setAt_self, setAt_self]
    · rw [setAt_ne _ _ fun a => e (R.plain a), setAt_ne _ _ fun a => e (Sum.inr.inj a), h.plain]
  · rw [setAt_ne _ _ (R.lp _ _), setAt_ne _ _ Sum.inl_ne_inr, h.lane u d i k]
  · rw [setAt_ne _ _ (a y).symm, h.rest s a b]
  · rw [setAt_ne _ _ Sum.inl_ne_inr, h.unread u k]
/-- The lanes of a head's seed are the answer at its point. -/
theorem Rel.row {u d} (k : Has c Z u d) {F : (Fin m → B) × Strs S B → ℝ≥0∞} {G : (Fin m → B) × Tab c.Ans → ℝ≥0∞}
    (le : ∀ w M' T', Rel c K Z M' T' → M' (.inl u) = some w → F (w, T') ≤ G (w, M')) :
    mean (lawWith (hash β) (each m fun i => call (c.lane (d, i))) T) F ≤ mean (model β c (.inl u) M) G := by
  have e i := h.lane u d i k
  rcases o : M (.inl u) with _ | w <;> rw [o] at e
  swap; · rw [mean_ro_some _ o, row_old β e]; exact le _ _ _ h o
  rw [mean_ro_none _ o]
  refine row_new β (fun i j a => congrArg Prod.snd (R.lane a)) e fun w T' a b => le _ _ _
    ⟨h.good, fun y => ?_, fun u' d' i k' => ?_, fun s a' b' => ?_, fun u' k' => ?_, h.noted⟩ (setAt_self ..)
  · rw [setAt_ne _ _ Sum.inr_ne_inl, b _ fun i => R.lp _ _, h.plain]
  · by_cases e : u' = u
    · subst e; obtain ⟨v, k, rfl⟩ := k; obtain ⟨v', k', rfl⟩ := k'; cases k.symm.trans k'; rw [setAt_self, a]; rfl
    · rw [setAt_ne _ _ fun a => e (Sum.inl.inj a), b _ fun j a => ?_, h.lane u' d' i k']
      cases R.lane a; exact h.good ⟨u, d, k, .inl ⟨u', e, k'⟩⟩
  · rw [b s fun i => b' u d i k, h.rest s a' b']
  · rw [setAt_ne _ _ fun a => ?_, h.unread u' k']
    cases a; obtain ⟨_, k, -⟩ := k; simp [k] at k'
omit h in
/-- **Identical until bad.** -/
theorem until_bad {φ : α → ℝ≥0∞} (one : ∀ a, φ a ≤ 1) (p : Prog _ (Both c) α) : ∀ K Z M T, Bad c Z ∨ Rel c K Z M T →
    out (hash β) (p.via (reply β c)) T φ ≤ mean (lawWith (early β c) p (K, Z, M)) fun r => φ r.1 + ind (Bad c r.2.2.1) := by
  have bad (p : Prog _ (Both c) α) K Z M (h : Bad c Z) :
      1 ≤ mean (lawWith (early β c) p (K, Z, M)) fun r => φ r.1 + ind (Bad c r.2.2.1) :=
    le_mean _ fun r hr => (ind_pos (lawWith_inv (Inv := fun s : St c => Bad c s.2.1) (early_bad β c) p h r hr)).ge.trans le_add_self
  induction p with
  | ret a => intro K Z M T _; simp only [Prog.via, out_ret, lawWith, mean_pure]; exact le_self_add
  | draw l k ih => intro K Z M T h; simp only [Prog.via, out_draw, lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b _ _ _ _ h
  | ask x k ih =>
    rintro K Z M T (h | h); · exact (mean_le_one _ fun _ => one _).trans (bad _ _ _ _ h)
    simp only [Prog.via, ← Prog.bind_eq, lawWith, mean_bind]
    rcases x with s | u | y
    · simp only [reply, early]
      rcases late_string β c s K with ⟨y, rfl, e⟩ | ⟨u, rfl, e⟩ | ⟨d, i, u, rfl, n, e⟩ | ⟨np, nh, nl, e⟩ <;> rw [e, mean_map]
      · exact (out_call ..).trans_le (h.flat R y fun v M' T' h' => ih _ _ _ _ _ (.inr h'))
      · refine (out_call ..).trans_le (h.own R (fun y => (R.hp _ y).symm) (fun _ _ _ _ => (R.hl _ _).symm) fun v Z' T' o h' =>
          ih _ _ _ _ _ (h'.imp_right fun h' => { h' with noted := fun d u' k => ?_ }))
        by_cases e : d = c.seed v
        · subst e; rw [update_self] at k
          rcases o' : K (c.seed v) with _ | a <;> rw [o'] at k <;> cases k; exacts [⟨v, o, rfl⟩, h'.noted _ _ o']
        · exact h'.noted _ _ ((update_of_ne e ..).symm.trans k)
      · rw [← (commutes_ro _).silent (each m fun i => call (c.lane (d, i)))]
        refine h.row R (h.noted d u n) fun w M' T' h' o => ?_
        rw [out_call, mean_ro_some _ ((h'.lane u d i (h.noted d u n)).trans (by rw [o]; rfl))]
        exact ih _ _ _ _ _ (.inr h')
      · by_cases hit : ∃ u d i, Has c Z u d ∧ c.lane (d, i) = s
        · obtain ⟨u, d, i, a, rfl⟩ := hit
          refine (mean_le_one _ fun _ => one _).trans (le_mean _ fun r hr => bad _ _ _ _ ?_)
          rcases mem_hash β hr with ⟨e, o⟩ | ⟨e, o⟩ <;> rw [e]
          exacts [⟨u, d, a, .inr ⟨i, _, o⟩⟩, ⟨u, d, a.keeps o, .inr ⟨i, _, setAt_self ..⟩⟩]
        · exact (out_call ..).trans_le (h.own R np (fun u d i k e => hit ⟨u, d, i, k, e⟩) fun v Z' T' _ h' => ih _ _ _ _ _ h')
    · simp only [reply, early, Chain.bridge, LawfulMonad.bind_assoc, mean_bind, late_point, mean_map]
      refine (out_call ..).trans_le (h.own R (fun y => (R.hp _ y).symm) (fun _ _ _ _ => (R.hl _ _).symm) ?_)
      rintro v Z' T' o (h' | h')
      · exact (mean_le_one _ fun _ => one _).trans (le_mean _ fun r _ => bad _ _ _ _ h')
      · exact (out_seq ..).trans_le (h'.row R ⟨v, o, rfl⟩ fun w M' T' h' _ => ih _ _ _ _ _ (.inr h'))
    · simp only [reply, early, Chain.bridge, late_point, mean_map]
      exact (out_call ..).trans_le (h.flat R y fun v M' T' h' => ih _ _ _ _ _ (.inr h'))
end VrfRefine.Raw.Proof
