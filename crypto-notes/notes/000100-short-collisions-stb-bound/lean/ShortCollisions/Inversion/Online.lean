import ShortCollisions.Inversion.Targets
import ShortCollisions.Selection.Functions

/-!
# The online run of an inverter

On the modified challenge, a new query hits one of the `D` values with probability at most `2 D / N`. Otherwise the preimage was queried offline,
and the inverter has pointed to a value that is an offline answer. That is what the selection lemma bounds.
-/

noncomputable section
namespace ShortCollisions.Inversion
open Real Fintype

variable {X V ι : Type} [Fintype X] [Fintype V] [Nonempty V] [Fintype ι] {S T : ℕ} {L : ℝ}

/-- **Exhaustive search**: a preimage that was not queried offline. -/
theorem pr_new_preimage_le (off : Offline (randomFunction X V) S T L) (sel : Selector X V ι) {y : (X → V) → ι → V}
    (known : off.runs.Determines y) :
    (off.law.pr fun F => ∃ x, (sel (y F)).Asks F T x ∧ ¬off.runs.Reveals F x ∧ ∃ i, F x = y F i) ≤ T * (2 * (card ι / card V)) := by
  classical
  refine le_trans (Law.pr_mono _ (E' := fun F => ∃ (t : Fin T) (y₀ : ι → V),
    off.runs.Online (sel y₀) F t ∧ y F = y₀ ∧ ∃ i, F ((sel y₀).query F t) = y₀ i) ?_) ?_
  · rintro F ⟨x, asked, new, hit⟩
    obtain ⟨t, lt, rfl, first⟩ := asked.first
    exact ⟨⟨t, lt⟩, y F, ⟨new, fun i hi same => first ⟨i, hi, ((Model.sameEdge_function F _ _).1 same).symm⟩⟩, rfl, hit⟩
  refine (Law.pr_exists_le_card_mul_const _ (p := 2 * (card ι / card V)) fun t => ?_).trans (by rw [card_fin])
  refine (Law.pr_exists_le _ _).trans ((Finset.sum_le_sum (g := fun y₀ => 2 * ((off.law.map y).mass y₀ * (card ι / card V)))
    fun y₀ _ => ?_).trans (by rw [← Finset.mul_sum, ← Finset.sum_mul, Law.sum_mass, one_mul]))
  refine (off.pr_online_le (t := t) (by simp) (sel y₀) (fun F v => y F = y₀ ∧ ∃ i, v = y₀ i)
    fun F F' same _ => by simp only [known F F' same]).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  simp only [← ex_ind (unif V), ind_and, Law.ex_const_mul, Law.ex_mul_const]
  refine mul_le_mul_of_nonneg_left ?_ (Law.mass_nonneg (off.law.map y) y₀)
  rw [ex_ind, pr_unif_eq_count]
  exact div_le_div_of_nonneg_right (count_le_card_of_surj y₀ fun _ h => h) (Nat.cast_nonneg _)

variable [Nonempty X]

open Classical in
/-- An offline answer is not much likelier to appear in the challenge as an image than as a target. -/
theorem one_image_le (U : X → Prop) (F : X → V) (few : 2 * count U ≤ card X) (P : V → Prop) :
    ((unif X).ex fun x => (unif V).ex fun v => ind (P (if U x then F x else v) ∧ ∃ x', U x' ∧ F x' = if U x then F x else v)) ≤
      2 * (1 / card X + 1 / card V) * card V *
        (unif X).ex fun x => (unif V).ex fun v => count fun x' => U x' ∧ P (if U x then F x else v) ∧ v = F x' := by
  have hX : (0 : ℝ) < card X := Nat.cast_pos.2 card_pos
  have hV : (0 : ℝ) < card V := Nat.cast_pos.2 card_pos
  -- If `c` offline edges have their head in `P`, the left side is at most `c / M + c / N`.
  let c := count fun x => U x ∧ P (F x)
  have target : ((unif V).ex fun v => count fun x' => U x' ∧ P v ∧ v = F x') = c / card V := by
    rw [ex_unif, sum_count_comm]
    refine congrArg (· / _) (Finset.sum_congr rfl fun x _ => ?_)
    rw [count, Finset.sum_eq_single (F x) (fun v _ ne => ind_of_not fun h => ne h.2.2) (by simp)]
    simp
  have nonneg : 0 ≤ c / card V := div_nonneg (count_nonneg _) hV.le
  calc _ ≤ (unif X).ex fun x => ind (U x ∧ P (F x)) + c / card V := Law.ex_mono _ fun x => by
        by_cases h : U x
        · simp only [ite_eq_left h, Law.ex_const]
          exact le_add_of_le_of_nonneg (ind_mono fun hP => ⟨h, hP.1⟩) nonneg
        · simp only [ite_eq_right h, ← target]
          exact le_add_of_nonneg_of_le (ind_nonneg _) (Law.ex_mono _ fun v =>
            ind_le (count_nonneg _) fun ⟨hP, x', hx, e⟩ => one_le_count (a := x') ⟨hx, hP, e.symm⟩)
    _ = 2 * (1 / card X + 1 / card V) * card V * (1 / 2 * (c / card V)) := by
        rw [Law.ex_add, Law.ex_const, ex_ind, pr_unif_eq_count]; simp only [c]; field_simp
    _ ≤ _ := by
        -- Half of the time the image is replaced by a target, so the mean on the right is at least `c / (2 N)`.
        have half : 1 / 2 ≤ (unif X).ex fun x => ind (¬U x) := by
          rw [ex_ind, Law.pr_not, pr_unif_eq_count]
          linarith [show count U / card X ≤ 1 / 2 from (div_le_iff₀ hX).2 (by linarith)]
        refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right half nonneg).trans ?_) (by positivity)
        rw [← Law.ex_mul_const]
        refine Law.ex_mono _ fun x => ?_
        by_cases h : U x
        · rw [ind_of_not (not_not.2 h), zero_mul]; exact Law.ex_nonneg _ _ fun _ => count_nonneg _
        · simp only [ite_eq_right h, target, ind_of h, one_mul, le_rfl]

/-- **A preimage that was queried offline.** The chance is bounded by the preferences of the selector that forms the modified
challenge from its targets. -/
theorem pr_old_preimage_le (sel : Selector X V ι) (U : X → Prop) (F : X → V) (few : 2 * count U ≤ card X) :
    ((unif (ι → X)).ex fun a => (unif (ι → V)).pr fun w =>
        ∃ i, (sel (mix U F a w)).result F T = some i ∧ ∃ x, U x ∧ F x = mix U F a w i) ≤
      2 * (1 / card X + 1 / card V) *
        (unif (ι → X)).ex fun a => ∑ x, ind (U x) * (randomFunction X V).preference (fun w => sel (mix U F a w)) T F (F x) := by
  classical
  calc _ ≤ ∑ i, (unif (ι → X)).ex fun a => (unif (ι → V)).pr fun w =>
          (sel (mix U F a w)).result F T = some i ∧ ∃ x, U x ∧ F x = mix U F a w i :=
        (Law.ex_mono _ fun a => Law.pr_exists_le _ _).trans (Law.ex_sum _ _ _).le
    _ ≤ ∑ i, 2 * (1 / card X + 1 / card V) * card V * (unif (ι → X)).ex fun a => (unif (ι → V)).ex fun w =>
          count fun x => U x ∧ (sel (mix U F a w)).result F T = some i ∧ w i = F x := Finset.sum_le_sum fun i _ => by
        rw [ex_mix_resample U F i fun _ v y => count fun x => U x ∧ (sel y).result F T = some i ∧ v = F x, ← Law.ex_const_mul]
        refine (ex_mix_resample U F i fun _ _ y => ind ((sel y).result F T = some i ∧ ∃ x, U x ∧ F x = y i)).le.trans
          (Law.ex_mono _ fun a => (Law.ex_mono _ fun w => ?_).trans (Law.ex_const_mul _ _ _).le)
        simpa only [Function.update_self] using
          one_image_le U F few fun v => (sel (Function.update (mix U F a w) i v)).result F T = some i
    _ ≤ _ := by
        rw [← Finset.mul_sum, mul_assoc, ← Law.ex_sum, ← Law.ex_const_mul]
        refine mul_le_mul_of_nonneg_left (Law.ex_mono _ fun a => ?_) (by positivity)
        simp only [Model.preference, mul_left_comm (ind _), ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        simp only [← ex_ind, ← Law.ex_const_mul, ← Law.ex_sum, ← ind_and]
        exact Law.ex_mono _ fun w => (sum_count_comm _).le.trans (Finset.sum_le_sum fun x _ =>
          count_le_ind (fun i j hi hj => Option.some.inj (hi.2.1.symm.trans hj.2.1)) fun i h => ⟨h.1, i, h.2⟩)

/-- **The chance of the online run.** The inverter points to an image only after it has queried a preimage. -/
theorem online_le (range : SelectionRange (card X) (card V) S T L) (hL : 1 ≤ L) (targets : card ι ≤ T)
    (small : card ι * card V ≤ exp L) (sparse : 2 * (S * T) ≤ card X) (off : Offline (randomFunction X V) S T L)
    {sel : Selector X V ι} (honest : ∀ F y i, (sel y).result F T = some i → ∃ x, (sel y).Asks F T x ∧ F x = y i) :
    (off.law.ex fun F => (unif (ι → X)).pr fun a => (sel fun i => F (a i)).result F T ≠ none) ≤
      2 ^ 62 * L ^ 5 * ((S + card ι) * T) * (1 / card X + 1 / card V) := by
  classical
  have hD : (0 : ℝ) ≤ card ι := Nat.cast_nonneg _
  have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have factor : 0 ≤ 2 ^ 59 * L ^ 4 * T := by positivity
  have few (F) : 2 * count (off.runs.Reveals F) ≤ card X := by
    have := count_le_card_of_surj (p := off.runs.Reveals F) (off.runs.query F) fun x h =>
      h.imp fun _ => (Model.sameEdge_function F _ _).1
    rw [card_prod, card_fin, card_fin] at this
    exact (mul_le_mul_of_nonneg_left this zero_le_two).trans (by exact_mod_cast sparse)
  -- Apply the selection lemma, with a hint that lists the images of the points that were queried offline.
  have selection (a : ι → X) : (off.law.ex fun F => ∑ x, ind (off.runs.Reveals F x) *
      (randomFunction X V).preference (fun w => sel (mix (off.runs.Reveals F) F a w)) T F (F x)) ≤
        2 ^ 60 * L ^ 5 * ((S + card ι) * T) := by
    let hint (F : X → V) (p : ι × V) : Prop := off.runs.Reveals F (a p.1) ∧ p.2 = F (a p.1)
    let challenge (τ : ι × V → Prop) (w : ι → V) (i : ι) : V := if h : ∃ v, τ (i, v) then h.choose else w i
    have decoded (F w) : challenge (hint F) w = mix (off.runs.Reveals F) F a w := funext fun i => by
      simp only [challenge, mix]
      by_cases h : off.runs.Reveals F (a i)
      · have listed : ∃ v, hint F (i, v) := ⟨F (a i), h, rfl⟩
        rw [dite_eq_left listed, ite_eq_left h]; exact listed.choose_spec.2
      · rw [dite_eq_right fun ⟨_, listed⟩ => h listed.1, ite_eq_right h]
    have short : (off.law.ex fun F => count (hint F)) ≤ card ι := Law.ex_le_const _ fun F =>
      count_le_card_of_surj (fun i => (i, F (a i))) fun p h => ⟨p.1, Prod.ext rfl h.2⟩
    have bound := offline_preferences_le range targets (by simpa using small) off.runs off.dense (fun τ w => sel (challenge τ w)) hint
    simp only [decoded] at bound
    calc _ ≤ 2 ^ 59 * L ^ 4 * T * (2 * L * (S + card ι)) := bound.trans (mul_le_mul_of_nonneg_left (by nlinarith) factor)
      _ = _ := by ring
  -- On the modified challenge, the preimage that is found was queried offline, or else it is new.
  have old := (off.law.ex_mono fun F => pr_old_preimage_le (T := T) sel (off.runs.Reveals F) F (few F)).trans
    ((Law.ex_const_mul _ _ _).le.trans (mul_le_mul_of_nonneg_left
      ((Law.ex_comm _ _ _).le.trans (Law.ex_le_const _ selection)) (by positivity)))
  have new := (Law.ex_comm off.law _ _).le.trans ((unif (ι → X)).ex_le_const fun a => (Law.ex_comm off.law _ _).le.trans
    ((unif (ι → V)).ex_le_const fun w => (ex_ind _ _).le.trans
      (pr_new_preimage_le off sel (y := fun F => mix (off.runs.Reveals F) F a w) fun F F' same => funext fun i => by
        simp only [mix, same.reveals_iff]
        split_ifs with h
        exacts [same.of_reveals h, rfl])))
  have either := le_trans (a := off.law.ex fun F => (unif (ι → X)).ex fun a => (unif (ι → V)).pr fun w =>
      (sel (mix (off.runs.Reveals F) F a w)).result F T ≠ none) (by
    rw [← Law.ex_add]
    refine Law.ex_mono _ fun F => (Law.ex_mono _ fun a => ?_).trans (Law.ex_add _ _ _).le
    refine (unif (ι → V)).pr_le_add fun w won => ?_
    obtain ⟨i, selected⟩ := Option.ne_none_iff_exists'.1 won
    obtain ⟨x, asked, preimage⟩ := honest _ _ _ selected
    exact (em (off.runs.Reveals F x)).imp (fun h => ⟨i, selected, x, h, preimage⟩) fun h => ⟨x, asked, h, i, preimage⟩)
    (add_le_add old new)
  -- The true challenge is little better.
  refine (images_to_targets off sel).trans ((add_le_add (add_le_add either le_rfl) le_rfl).trans ?_)
  have search : (card ι * T : ℝ) ≤ L ^ 5 * ((S + card ι) * T) :=
    le_trans (by gcongr; linarith) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL))
  have pairs : (card ι * card ι : ℝ) ≤ card ι * T := mul_le_mul_of_nonneg_left (Nat.cast_le.2 targets) hD
  have hX : (0 : ℝ) ≤ (card X : ℝ)⁻¹ := by positivity
  have hV : (0 : ℝ) ≤ (card V : ℝ)⁻¹ := by positivity
  have nonneg : (0 : ℝ) ≤ card ι * T := by positivity
  simp only [div_eq_mul_inv]
  linarith [mul_le_mul_of_nonneg_right search hX, mul_le_mul_of_nonneg_right search hV, mul_le_mul_of_nonneg_right pairs hX,
    mul_nonneg nonneg hX, mul_nonneg nonneg hV]

end ShortCollisions.Inversion
