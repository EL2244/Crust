import ApproximateObfuscation.Hiding.Tables
import Shared.Cryptography.Ideal.Games

/-!
# Executing instructions reveals nothing about the hidden strings (Lemma 5.1)

The symbolic experiment answers the calls to `Lab₁`, `Lab₂`, `Add` and `Hom` from tables that it fills with random rows. It uses
no secrets at all. Its tables are almost always clean, and the real experiment gives each clean outcome nearly as often.

The constant in the bound is 18, where the paper has 10.
-/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation.Hiding

open Complexity Cryptography Finset
open scoped Classical

variable {n Q : ℕ} {α : Type}

/-- A call to one of the four services that execute instructions. -/
inductive Call (n : ℕ)
  | lab₁ (v : Instruction n × Str n)
  | lab₂ (v : Instruction n × Str n)
  | add (u : Str n × Str n)
  | hom (v : Instruction n × Str n)

/-- The true answer: a string or a bit, beside a zero. -/
def execute (s : Secrets n) : Call n → Str n × F2
  | .lab₁ v => (s.π₁ (s.M.hash v), 0)
  | .lab₂ v => (s.π₂ (s.M.hash v), 0)
  | .add u => (s.π₃ (s.π₁.symm u.1 + s.π₂.symm u.2), 0)
  | .hom v => (0, s.H (s.π₃ (s.M.hash v)) + s.val v.1)

/-! ## The symbolic experiment -/

/-- The expression that has the label `u.2` in table `u.1`. If there is none, an indeterminate takes its place. -/
def meaning (T : Tables n) (u : Unknown n) : Expression n :=
  if h : ∃ row ∈ T, (row.1.1, row.2.1) = u then h.choose.1.2 else indeterminate u

/-- The entry that a call looks up. -/
def Call.entry (T : Tables n) : Call n → Entry n
  | lab₁ v => (0, v, 0)
  | lab₂ v => (1, v, 0)
  | add u => (2, meaning T (0, u.1) + meaning T (1, u.2))
  | hom v => (2, v, 0)

/-- `Hom` shows the masked bit of its row, and the other calls show the label. -/
def Call.read (c : Ciphertext n) : Call n → Str n × F2
  | hom _ => (0, c.2)
  | _ => (c.1, 0)

/-- Look up the entry of the call. If it is absent, add it with a uniform label and a uniform bit. -/
def symbolic : Game (Call n) (Str n × F2) (Tables n) := fun T x =>
  if h : ∃ c, (x.entry T, c) ∈ T then .pure (x.read h.choose, T) else law fun c => (x.read c, (x.entry T, c) :: T)

/-! ## Its tables are almost always clean -/

/-- The tables are clean, and only the third has indeterminates. -/
def Sound (T : Tables n) : Prop := Clean T ∧ ∀ row ∈ T, row.1.1 ≠ 2 → row.1.2.2 = 0

variable {T : Tables n}

theorem Sound.admissible (h : Sound T) (x : Call n) : Admissible T (x.entry T) := by
  have one {u u' : Unknown n} (early : u.1 ≠ 2) (occurs : (meaning T u).2 u' ≠ 0) :
      u' = u ∧ ∀ row ∈ T, (row.1.1, row.2.1) ≠ u := by
    unfold meaning at occurs
    split_ifs at occurs with found
    · exact (occurs (congrFun (h.2 _ found.choose_spec.1 (by rwa [← found.choose_spec.2] at early)) u')).elim
    · exact ⟨by simpa [indeterminate, Pi.single_apply] using occurs, fun row mem eq => found ⟨row, mem, eq⟩⟩
  have none (i : Fin 3) (v : Instruction n × Str n) : Admissible T (i, v, 0) := by simp [Admissible, unknowns]
  obtain v | v | ⟨u₁, u₂⟩ | v := x
  any_goals exact none _ v
  have two {u} (hu : u ∈ unknowns (meaning T (0, u₁) + meaning T (1, u₂))) :
      (u = (0, u₁) ∨ u = (1, u₂)) ∧ ∀ row ∈ T, (row.1.1, row.2.1) ≠ u := by
    by_cases first : (meaning T (0, u₁)).2 u = 0
    · obtain ⟨rfl, new⟩ := one (u := (1, u₂)) (u' := u) (by simp) (by simpa [first] using hu)
      exact ⟨.inr rfl, new⟩
    · obtain ⟨rfl, new⟩ := one (by simp) first
      exact ⟨.inl rfl, new⟩
  exact ⟨(card_le_card (t := {(0, u₁), (1, u₂)}) fun u hu => by simpa using (two hu).1).trans card_le_two,
    fun u hu => ⟨by obtain rfl | rfl := (two hu).1 <;> simp [Call.entry], (two hu).2⟩⟩

theorem Admissible.card_mentions_le {x : Entry n} (h : Admissible T x) : #(mentions x.2) ≤ 8 :=
  (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
    (card_image_le.trans h.1))

theorem Clean.card_seen_le (h : Clean T) : #(seen T) ≤ T.length * 9 :=
  (card_biUnion_le_card_mul _ _ 9 fun p hp => (card_insert_le _ _).trans
    (Nat.succ_le_succ (h.admissible p (List.mem_toFinset.1 hp)).card_mentions_le)).trans
      (Nat.mul_le_mul_right 9 T.toFinset_card_le)

/-- A new label has at most `9 Q` strings to avoid. -/
theorem pr_not_sound_le {A : QueryAlg (Call n) (Str n × F2) α} (hA : A.AtMost Q) :
    ((A.play symbolic []).pr fun p => ¬(Sound p.2 ∧ p.2.length ≤ Q)) ≤ Q * (9 * Q / 2 ^ n) := by
  refine hA.pr_play_bad_le (bad := fun T => ¬(Sound T ∧ T.length ≤ Q)) (I := fun left T => T.length + left ≤ Q) (by positivity)
    (by simp) (not_not.2 ⟨⟨trivial, nofun⟩, Nat.zero_le _⟩) fun left T x room good => ?_
  obtain ⟨sound, short⟩ := not_not.1 good
  unfold symbolic
  split_ifs with old
  · rw [Law.pr_pure, ite_eq_right good, Law.support_pure]
    exact ⟨by positivity, fun _ mem _ => by rw [mem_singleton.1 mem]; dsimp only; omega⟩
  constructor
  · have few : #(mentions (x.entry T).2 ∪ seen T) ≤ 9 * Q := (card_union_le _ _).trans <| by
      have := (sound.admissible x).card_mentions_le
      have := sound.1.card_seen_le
      omega
    calc _ ≤ (unif (Ciphertext n)).pr fun c => c.1 ∈ mentions (x.entry T).2 ∪ seen T :=
          (unif (Ciphertext n)).pr_mono fun c bad => by_contra fun fresh => bad
            ⟨⟨⟨sound.1, fun row mem eq => old ⟨row.2, (show row.1 = x.entry T from eq) ▸ mem⟩, sound.admissible x, fresh⟩,
              List.forall_mem_cons.2 ⟨by cases x <;> simp [Call.entry], sound.2⟩⟩, (by omega : T.length + 1 ≤ Q)⟩
      _ ≤ _ := by
          rw [pr_unif_fst (· ∈ mentions (x.entry T).2 ∪ seen T), pr_unif_mem, show (Fintype.card (Str n) : ℝ) = 2 ^ n by simp]
          exact div_le_div_of_nonneg_right (by exact_mod_cast few) (by positivity)
  · intro _ mem _
    obtain ⟨c, rfl⟩ := mem_support_law.1 mem
    exact (by omega : T.length + 1 + left ≤ Q)

/-! ## The real experiment is the symbolic one in which every new row happens to be true -/

section
variable (ω : Ideal n) (π₄ π₅ : Equiv.Perm (Str n))

/-- If the tables are true, then the true row of a call's entry holds the true answer. -/
theorem read_row (h : Agrees (ω.row π₄ π₅) T) (x : Call n) :
    x.read (ω.row π₄ π₅ (x.entry T)) = execute (ω.secrets π₄ π₅) x := by
  have value (u : Unknown n) : evaluate ω.1.1 (fun u => (ω.1.2 u.1).symm u.2) (meaning T u) = (ω.1.2 u.1).symm u.2 := by
    unfold meaning
    split_ifs with found
    · obtain ⟨mem, eq⟩ := found.choose_spec
      generalize found.choose = row at mem eq
      exact eq ▸ (Equiv.eq_symm_apply _).2 (congrArg Prod.fst (h row mem))
    · exact evaluate_indeterminate ..
  cases x with
  | add u => simp only [Call.read, Call.entry, Ideal.row, label, evaluate_add, value, execute, Ideal.secrets]
  | _ => simp [Call.read, Call.entry, Ideal.row, label, evaluate, execute, Ideal.secrets]

/-- Zero if the tables are false, and otherwise one over the chance of drawing their rows. -/
def weight (T : Tables n) : ℝ := if Agrees (ω.row π₄ π₅) T then (2 ^ n * 2) ^ T.length else 0

/-- Weighted in this way, a symbolic answer is the true answer. -/
theorem ex_symbolic_weight (T : Tables n) (x : Call n) (φ : Str n × F2 → ℝ) :
    ((symbolic T x).ex fun p => φ p.1 * weight ω π₄ π₅ p.2) = φ (execute (ω.secrets π₄ π₅) x) * weight ω π₄ π₅ T := by
  unfold symbolic
  by_cases h : Agrees (ω.row π₄ π₅) T
  · rw [← read_row ω π₄ π₅ h]
    split_ifs with old
    · rw [h _ old.choose_spec, Law.ex_pure]
    · rw [ex_law, ex_unif, sum_eq_single (ω.row π₄ π₅ (x.entry T)) (fun c _ ne => by simp [weight, ne.symm]) (by simp),
        show (Fintype.card (Ciphertext n) : ℝ) = 2 ^ n * 2 by simp]
      simp only [weight, agrees_cons, h, and_self, ite_true, List.length_cons, pow_succ]
      field_simp
  · split_ifs <;> simp [weight, h]

/-- So a weighted symbolic run is the true run. -/
theorem ex_play_weight (A : QueryAlg (Call n) (Str n × F2) α) (T : Tables n) (φ : α → ℝ) :
    ((A.play symbolic T).ex fun p => φ p.1 * weight ω π₄ π₅ p.2) = φ (A.run (execute (ω.secrets π₄ π₅))) * weight ω π₄ π₅ T := by
  induction A generalizing T with
  | ret a => rfl
  | ask x next ih =>
    simp only [QueryAlg.play_ask, Law.ex_bind, ih]
    exact ex_symbolic_weight ω π₄ π₅ T x fun y => φ ((next y).run _)

end

/-- **Lemma 5.1.** Let `H`, `π₁`, `π₂`, `π₃` and `M` be uniform. Whatever is computed with `Q` calls to `Lab₁`, `Lab₂`, `Add` and
`Hom` is close to a distribution `V` that does not depend on `π₄`. -/
theorem view_independent {view : (Call n → Str n × F2) → α} (few : HasQueries view Q) :
    ∃ V : Law α, ∀ π₄ π₅, Close (18 * Q ^ 2 / 2 ^ n) V (law fun ω : Ideal n => view (execute (ω.secrets π₄ π₅))) := by
  obtain ⟨A, hA, run⟩ := few
  refine ⟨(A.play symbolic []).map Prod.fst, fun π₄ π₅ => close_of_pr_le fun E => ?_⟩
  have mean (T : Tables n) :
      (unif (Ideal n)).ex (weight · π₄ π₅ T) = (2 ^ n * 2) ^ T.length * (unif (Ideal n)).pr fun ω => Agrees (ω.row π₄ π₅) T := by
    simp only [weight, Law.ex_ite, mul_zero, add_zero]
    exact mul_comm ..
  have real : (law fun ω : Ideal n => view (execute (ω.secrets π₄ π₅))).pr E =
      (A.play symbolic []).ex fun p => (if E p.1 then 1 else 0) * (unif (Ideal n)).ex (weight · π₄ π₅ p.2) := by
    simp only [← Law.ex_const_mul]
    rw [Law.ex_comm, pr_law, Law.pr_eq]
    refine Law.ex_congr _ fun ω => ?_
    rw [ex_play_weight ω π₄ π₅ A [] fun a => if E a then 1 else 0, run]
    simp [weight]
  have each (p : α × Tables n) : (if E p.1 then 1 else 0) ≤ (if E p.1 then 1 else 0) * (unif (Ideal n)).ex (weight · π₄ π₅ p.2) +
      (9 * Q ^ 2 / 2 ^ n + if ¬(Sound p.2 ∧ p.2.length ≤ Q) then 1 else 0) := by
    have nonneg : 0 ≤ (unif (Ideal n)).ex (weight · π₄ π₅ p.2) := mean _ ▸ mul_nonneg (by positivity) (Law.pr_nonneg _ _)
    have loss : (0 : ℝ) ≤ 9 * Q ^ 2 / 2 ^ n := by positivity
    by_cases good : Sound p.2 ∧ p.2.length ≤ Q
    · have large := (good.1.1.le_pr_agrees π₄ π₅).trans (mean _).ge
      have short : (9 * p.2.length ^ 2 / 2 ^ n : ℝ) ≤ 9 * Q ^ 2 / 2 ^ n := by gcongr; exact good.2
      split_ifs <;> linarith
    · split_ifs <;> linarith
  have total := (A.play symbolic []).ex_mono each
  rw [Law.ex_add, Law.ex_add, ← real, Law.ex_const, ← Law.pr_eq, ← Law.pr_eq] at total
  refine total.trans (add_le_add le_rfl ((add_le_add le_rfl (pr_not_sound_le hA)).trans_eq ?_))
  ring

end ApproximateObfuscation.Hiding
