import Vrf.Math.Query.Redraw
/-! # The learner of likely points

A world `ω` has an oracle `H ω` and a set `X ω` of points, such as those that an honest party asked. The learner of Barak
and Mahmoody keeps asking a point that lies in `X` with chance at least `ε`, given what it knows. It makes at most
`E|X|/ε` calls on average, and after it every point that it has not asked lies in `X` with chance below `ε`. -/
noncomputable section
namespace Vrf.Bounds
open Classical Common Function
open scoped ENNReal
variable {Ω P C α : Type} {Y : P → Type} [Fintype P]

/-- The point is not in the table, and lies in `X` with chance at least `ε` given the table. -/
def Likely (μ : PMF Ω) (H : Ω → Oracle P Y) (X : Ω → P → Prop) (ε : ℝ) (D : Table P Y) (p : P) : Prop :=
  ¬ D.Has p ∧ ε ≤ chance (given μ fun ω => D.Fits (H ω)) fun ω => X ω p
/-- **The learner.** It starts from the table `D` and returns the table that it ends with. -/
def learner (μ : PMF Ω) (H : Ω → Oracle P Y) (X : Ω → P → Prop) (ε : ℝ) (D : Table P Y) : Tree P Y (Table P Y) :=
  if h : ∃ p, Likely μ H X ε D p then .node h.choose fun y => learner μ H X ε (update D h.choose (some y)) else .leaf D
termination_by (Finset.univ.filter fun p => ¬ D.Has p).card
decreasing_by
  refine Finset.card_lt_card ⟨fun p m => ?_, fun s => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Table.has_update] at m ⊢; exact fun c => m (.inr c)
  · have := s (x := h.choose) (by simpa using h.choose_spec.1)
    simp [Table.has_update] at this

variable (μ : PMF Ω) (H : Ω → Oracle P Y) (X : Ω → P → Prop) (ε : ℝ)
theorem learner_induction {M : Table P Y → Prop} (stop : ∀ D, (¬ ∃ p, Likely μ H X ε D p) → learner μ H X ε D = .leaf D → M D)
    (step : ∀ D p, Likely μ H X ε D p → learner μ H X ε D = .node p (fun y => learner μ H X ε (update D p (some y))) →
      (∀ y, M (update D p (some y))) → M D) (D : Table P Y) : M D := by
  induction D using learner.induct μ H X ε with
  | case1 D h ih => exact step D _ h.choose_spec (by rw [learner, dif_pos h]) ih
  | case2 D h => exact stop D h (by rw [learner, dif_neg h])
/-- After the learner no point is likely. -/
theorem learner_done (D : Table P Y) (G : Oracle P Y) (p : P) : ¬ Likely μ H X ε (Tree.run G (learner μ H X ε D)) p := by
  induction D using learner_induction μ H X ε with
  | stop D h e => rw [e]; exact fun c => h ⟨p, c⟩
  | step D q _ e ih => rw [e]; exact ih _
/-- The learner returns its first table with what it has seen. -/
theorem learner_run (D : Table P Y) (G : Oracle P Y) :
    Tree.run G (learner μ H X ε D) = D.union (Tree.seen G (learner μ H X ε D)) := by
  induction D using learner_induction μ H X ε with
  | stop D h e => rw [e]; funext p; rcases c : D p with _ | y <;> simp [Tree.run, Table.union, Tree.seen, Tree.asked, c]
  | step D q l e ih =>
    rw [e, Tree.run, ih]; funext p
    by_cases c : p = q
    · subst c; simp [Table.union, Tree.seen, Tree.asked, Table.not_has.1 l.1]
    · simp [Table.union, Tree.seen, Tree.asked, c]
theorem learner_run_empty (G : Oracle P Y) :
    Tree.run G (learner μ H X ε fun _ => none) = Tree.seen G (learner μ H X ε fun _ => none) := by
  rw [learner_run]; funext p; simp [Table.union]
/-- It never asks a point twice, nor one of its first table. -/
theorem learner_asked (D : Table P Y) (G : Oracle P Y) :
    (Tree.asked G (learner μ H X ε D)).Nodup ∧ ∀ p ∈ Tree.asked G (learner μ H X ε D), ¬ D.Has p := by
  induction D using learner_induction μ H X ε with
  | stop D h e => rw [e]; simp [Tree.asked]
  | step D q l e ih =>
    rw [e, Tree.asked]
    refine ⟨List.nodup_cons.2 ⟨fun m => (ih _).2 q m (Table.has_update.2 (.inl rfl)), (ih _).1⟩, fun p m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact l.1
    · exact fun c => (ih _).2 p m (Table.has_update.2 (.inr c))
omit [Fintype P] in
private theorem ind_split {D : Table P Y} {p : P} (n : ¬ D.Has p) (G : Oracle P Y) (φ : Y p → ℝ≥0∞) :
    ind (D.Fits G) * φ (G p) = ∑' y, ind (Table.Fits (update D p (some y)) G) * φ y := by
  rw [tsum_eq_single (G p) fun y c => by simp [Table.fits_update n, ind, Ne.symm c]]; simp [Table.fits_update n]
private theorem mean_tsum {ι : Type} (g : ι → Ω → ℝ≥0∞) : mean μ (fun ω => ∑' i, g i ω) = ∑' i, mean μ (g i) := by
  simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
/-- Each call is at a point of `X` with chance at least `ε`. -/
theorem learner_calls_aux (D : Table P Y) :
    .ofReal ε * mean μ (fun ω => ind (D.Fits (H ω)) * (Tree.asked (H ω) (learner μ H X ε D)).length) ≤
      mean μ fun ω => ind (D.Fits (H ω)) * ((Tree.asked (H ω) (learner μ H X ε D)).countP (X ω ·) : ℕ) := by
  induction D using learner_induction μ H X ε with
  | stop D h e => rw [e]; simp [Tree.asked]
  | step D q l e ih =>
    rw [e]
    simp only [Tree.asked, List.length_cons, List.countP_cons, Nat.cast_add, mul_add, mean_add, Nat.cast_one, mul_one]
    refine add_le_add ?_ ?_
    · rw [funext fun ω => ind_split l.1 (H ω) fun y => (Tree.asked (H ω) (learner μ H X ε (update D q (some y)))).length,
        funext fun ω => ind_split l.1 (H ω) fun y =>
          ((Tree.asked (H ω) (learner μ H X ε (update D q (some y)))).countP (X ω ·) : ℕ),
        mean_tsum, mean_tsum, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum ih
    · have := ENNReal.ofReal_le_ofReal l.2
      rw [ofReal_chance] at this
      refine (mul_le_mul_left this _).trans (le_of_eq ?_)
      rw [mul_comm, mul_mean_given']
      congr 1; funext ω; by_cases X ω q <;> simp [ind, *]
/-- **The learner's calls.** `ε` times their mean number is at most the mean number of points of `X` that it asks. -/
theorem learner_calls (D : Table P Y) (hD : ∀ ω ∈ μ.support, D.Fits (H ω)) :
    .ofReal ε * mean μ (fun ω => (Tree.asked (H ω) (learner μ H X ε D)).length) ≤
      mean μ fun ω => ((Finset.univ.filter fun p => X ω p ∧ ¬ D.Has p).card : ℕ) := by
  have := learner_calls_aux μ H X ε D
  rw [mean_congr μ (g' := fun ω => (Tree.asked (H ω) (learner μ H X ε D)).length) fun ω s => by simp [ind, hD ω s]] at this
  refine this.trans (mean_mono _ fun ω s => ?_)
  simp only [ind, hD ω s, if_true, one_mul, Nat.cast_le]
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((learner_asked μ H X ε D _).1.filter _)]
  refine Finset.card_le_card fun p m => ?_
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at m
  simpa using ⟨m.2, (learner_asked μ H X ε D _).2 p m.1⟩
/-- With at most `K` points in `X`, the mean number of calls is at most `K/ε`. -/
theorem learner_calls_le (D : Table P Y) (hD : ∀ ω ∈ μ.support, D.Fits (H ω)) {K : ℕ}
    (hK : ∀ ω ∈ μ.support, (Finset.univ.filter (X ω)).card ≤ K) (h0 : 0 < ε) :
    mean μ (fun ω => (Tree.asked (H ω) (learner μ H X ε D)).length) ≤ .ofReal (K / ε) := by
  have := (learner_calls μ H X ε D hD).trans (mean_le (c := K) _ fun ω s => by
    exact_mod_cast (Finset.card_le_card fun p m => by simp at m ⊢; exact m.1).trans (hK ω s))
  rw [ENNReal.ofReal_div_of_pos h0, ENNReal.ofReal_natCast,
    ENNReal.le_div_iff_mul_le (.inl (by simpa using h0)) (.inl ENNReal.ofReal_ne_top), mul_comm]
  exact this
/-- Given the learner's last table, the world is `μ` given that table. -/
theorem factors_learner (D : Table P Y) (hD : ∀ ω ∈ μ.support, D.Fits (H ω)) :
    Factors μ (fun ω => .pure (Tree.run (H ω) (learner μ H X ε D))) fun T ω => T.Fits (H ω) := fun T => by
  by_cases c : ∃ ω₀ ∈ μ.support, Tree.run (H ω₀) (learner μ H X ε D) = T
  · obtain ⟨ω₀, s₀, rfl⟩ := c
    refine ⟨1, fun ω s => ?_⟩
    have : Tree.run (H ω₀) (learner μ H X ε D) = Tree.run (H ω) (learner μ H X ε D) ↔
        (Tree.run (H ω₀) (learner μ H X ε D)).Fits (H ω) := by
      refine ⟨fun e => ?_, fun f => ?_⟩
      · rw [e, learner_run]; exact (hD ω s).union (Tree.seen_fits _ _)
      · rw [learner_run] at f; exact (Tree.run_of_fits (f.right (hD _ s₀) (Tree.seen_fits _ _))).symm
    simp only [PMF.pure_apply, this, ind, one_mul]
  · exact ⟨0, fun ω s => by rw [PMF.pure_apply, if_neg fun e => c ⟨ω, s, e.symm⟩, zero_mul]⟩
theorem learner_again (D : Table P Y) (hD : ∀ ω ∈ μ.support, D.Fits (H ω)) (φ : Ω → Table P Y → ℝ≥0∞) :
    mean μ (fun ω => φ ω (Tree.run (H ω) (learner μ H X ε D))) =
      mean μ fun ω => mean (given μ fun ω' => (Tree.run (H ω) (learner μ H X ε D)).Fits (H ω'))
        fun ω' => φ ω' (Tree.run (H ω) (learner μ H X ε D)) := by
  simpa using (factors_learner μ H X ε D hD).again φ
omit [Fintype P] in
theorem not_likely_mean {D : Table P Y} (h : ∀ p, ¬ Likely μ H X ε D p) (p : P) :
    mean (given μ fun ω => D.Fits (H ω)) (fun ω => ind (X ω p ∧ ¬ D.Has p)) ≤ .ofReal ε := by
  by_cases c : D.Has p
  · simp [ind, c]
  · simp only [c, not_false_iff, and_true]
    exact mean_le_of_chance _ (not_le.1 fun l => h p ⟨c, l⟩).le

variable [∀ p, Fintype (Y p)] [∀ p, Nonempty (Y p)]
/-- **Hidden points are rarely hit.** The coins `c` and the oracle give a party's table `S c H`. Take an event that this
table and a known table `T` decide, and given which no point outside `T` is in the party's table with chance above `ε`.
Then a program with `q` calls asks a point of the party's table outside `T` with chance at most `q ε`. -/
theorem hidden_hit_le (ν : PMF C) {S : C → Oracle P Y → Table P Y} (hS : ∀ c, Stopping (S c)) (T : Table P Y)
    {E : C × Oracle P Y → Prop} (hT : ∀ ω, E ω → T.Fits ω.2)
    (hE : ∀ c H H', (S c H).Fits H' → T.Fits H' → E (c, H) → E (c, H')) {ω₀ : C × Oracle P Y}
    (s : ω₀ ∈ (world ν P Y).support) (e : E ω₀) {ε : ℝ≥0∞}
    (hε : ∀ p, mean (given (world ν P Y) E) (fun ω => ind ((S ω.1 ω.2).Has p ∧ ¬ T.Has p)) ≤ ε)
    (A : Prog P Y α) {q : ℕ} (hA : A.Calls (fun _ => true) q) :
    mean (given (world ν P Y) E) (fun ω => mean (logged ω.2 A) fun r =>
      ind (∃ e ∈ r.2, (S ω.1 ω.2).Has e.1 ∧ ¬ T.Has e.1)) ≤ q * ε := by
  rw [given_world_known ν hS T hT hE s e]
  refine le_trans (le_of_eq (mean_congr _ fun ω m => ?_)) (hit_le (given (world ν P Y) E) (oracle P Y)
    (fun ω p => (S ω.1 ω.2).Has p ∧ ¬ T.Has p) hε (fun ω H' => T.onto ((S ω.1 ω.2).onto H')) T.onto
    (fun ω _ H' p n => ?_) (fun _ => A) fun _ => hA)
  · congr 1; funext H'
    have t := hT ω ((mem_given s e).1 m).2
    have k : S ω.1 (T.onto ((S ω.1 ω.2).onto H')) = S ω.1 ω.2 :=
      (hS ω.1).same ω.2 _ (((hS _).fits _).of_agree fun p h => by
        rw [t.onto_apply, ((hS _).fits _).onto_apply, if_pos h, ite_self])
    simp only [k]
  · by_cases c : T.Has p
    · obtain ⟨y, e⟩ := Table.has_iff.1 c; simp only [Table.onto_of_some e]
    · rw [Table.onto_of_not_has c, Table.onto_of_not_has c, Table.onto_of_not_has fun h => n ⟨h, c⟩]
end Vrf.Bounds
