import Proof.Game.Compose
import Proof.Game.Sanity
import Proof.Statistics

/-! # What the game forces

Lower bounds on the advantage: against every simulator, against the simulator of a sampler, and against
every simulator without memory. -/
namespace HashToGroup.Game
open Proof
open Function Finset
open scoped Classical
set_option linter.unusedSectionVars false

theorem pr_pure (b : Bool) : pr (PMF.pure b) = if b then 1 else 0 := by cases b <;> simp [pr]

theorem pr_bind_le_const {α} (p : PMF α) (u : α → PMF Bool) {e : ℝ} (he : 0 ≤ e) (h : ∀ a, pr (u a) ≤ e) :
    pr (p.bind u) ≤ e := by
  simpa [pr_pure] using pr_bind_le p u (fun _ => PMF.pure false) he (by simpa [pr_pure] using h)

/-- For numbers that add up to zero, the positive ones add up to half the sum of the absolute values. -/
theorem sum_pos_eq_half {ι : Type} [Fintype ι] (d : ι → ℝ) (h : ∑ i, d i = 0) :
    |∑ i, if 0 < d i then d i else 0| = (1 / 2) * ∑ i, |d i| := by
  have e (i) : |d i| = 2 * (if 0 < d i then d i else 0) - d i := by
    split_ifs with hi
    · rw [abs_of_pos hi]; ring
    · rw [abs_of_nonpos (not_lt.1 hi)]; ring
  rw [abs_of_nonneg (sum_nonneg fun i _ => by split_ifs with hi; exacts [hi.le, le_rfl])]
  simp only [e, sum_sub_distrib, h, ← mul_sum]; ring

variable {M X Y Ω : Type} [DecidableEq M] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  [Fintype Ω] [Nonempty Ω]

/-! ## One question to the construction -/

/-- Ask the construction and test whether the answer lies in B. -/
noncomputable def setTest (m : M) (B : Finset Y) : Distinguisher M X Y :=
  .ask (.inr m) fun y : Y => .ret (decide (y ∈ B))

theorem advantage_setTest (f : X → Y) (S : Simulator M X Y) (m : M) (B : Finset Y) :
    advantage f S (setTest m B) = |(#{x | f x ∈ B} : ℝ) / Fintype.card X - #B / Fintype.card Y| := by
  change |pr (Prog.out _ _ _) - pr (Prog.out _ _ _)| = _
  simp only [setTest, out_ask, out_ret, realWorld, idealWorld, ro_none (T := fun _ => none) rfl, PMF.bind_map,
    PMF.bind_bind, PMF.pure_bind, comp_def, pr_bind_uniform, pr_pure]
  simp [sum_boole]

/-- Against every simulator, one question achieves the distance of f from uniform. -/
theorem advantage_eq_tv (f : X → Y) (S : Simulator M X Y) (m : M) :
    (setTest (X := X) m {y | 1 / (Fintype.card Y : ℝ) < fibre f y / Fintype.card X}).Asks 1 ∧
      advantage f S (setTest m {y | 1 / (Fintype.card Y : ℝ) < fibre f y / Fintype.card X}) = tv f := by
  refine ⟨fun _ => trivial, ?_⟩
  have ha : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc (B : Finset Y) : #{x | f x ∈ B} = ∑ y ∈ B, fibre f y := by
    unfold fibre
    rw [card_eq_sum_card_fiberwise (s := {x | f x ∈ B}) (f := f) (t := B) fun x hx => (mem_filter.1 hx).2]
    refine sum_congr rfl fun y hy => congrArg _ ?_
    ext x; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩
  rw [advantage_setTest, tv, ← sum_pos_eq_half _ (by
    rw [sum_sub_distrib, ← sum_div, ← Nat.cast_sum, sum_fibre]; simp [ha, hb]), hc, ← sum_filter]
  simp only [sub_pos, sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.cast_sum, sum_div, mul_one_div]

/-- A map that misses half of its target is told apart with one question, whatever the simulator. -/
theorem half_distinguishable (f : X → Y) (S : Simulator M X Y) (m : M)
    (h : 2 * #(univ.image f) ≤ Fintype.card Y) :
    (setTest (X := X) m (univ.image f)).Asks 1 ∧ 1 / 2 ≤ advantage f S (setTest m (univ.image f)) := by
  refine ⟨fun _ => trivial, ?_⟩
  have ha : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hb : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have h' : (#(univ.image f) : ℝ) / Fintype.card Y ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hb two_pos]; exact_mod_cast (by omega)
  rw [advantage_setTest, filter_true_of_mem fun x _ => mem_image_of_mem f (mem_univ x), card_univ, div_self ha.ne']
  exact le_trans (by linarith) (le_abs_self _)

/-! ## One question to each interface -/

/-- Ask the primitive and the construction, and test whether the pair lies in B. -/
noncomputable def pairTest (m : M) (B : X × Y → Prop) : Distinguisher M X Y :=
  .ask (.inl m) fun x : X => .ask (.inr m) fun y : Y => .ret (decide (B (x, y)))

/-- The pairs that are more likely in the real world. -/
def heavier (f : X → Y) (S : Y → Ω → X) (u : X × Y) : Prop :=
  (#{ω | S u.2 ω = u.1} : ℝ) / (Fintype.card Y * Fintype.card Ω) < (if f u.1 = u.2 then 1 else 0) / Fintype.card X

/-- Against the simulator of a sampler, two questions achieve the distance of the joint laws. -/
theorem advantage_eq_jointDist (f : X → Y) (S : Y → Ω → X) (m : M) :
    (pairTest m (heavier f S)).Asks 2 ∧ advantage f (samplerSim S) (pairTest m (heavier f S)) = jointDist f S := by
  refine ⟨fun _ _ => trivial, ?_⟩
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  set d : X × Y → ℝ := fun u => (if f u.1 = u.2 then 1 else 0 : ℝ) / Fintype.card X
    - (#{ω | S u.2 ω = u.1} : ℝ) / (Fintype.card Y * Fintype.card Ω) with hd
  have key (H : X × Y → ℝ) : ∑ u, d u * H u
      = (∑ x, H (x, f x)) / Fintype.card X - (∑ y, (∑ ω, H (S y ω, y)) / Fintype.card Ω) / Fintype.card Y := by
    simp only [hd, sub_mul, sum_sub_distrib, Fintype.sum_prod_type]
    congr 1
    · rw [sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_eq_single (f x) (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
      simp [div_eq_inv_mul]
    · rw [sum_comm, sum_div]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_fiberwise (s := univ) (g := S y) (f := fun ω => H (S y ω, y)), sum_div, sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_congr rfl (g := fun _ => H (x, y)) fun ω hω => by rw [(mem_filter.1 hω).2], sum_const, nsmul_eq_mul]
      field_simp
  have zero : ∑ u, d u = 0 := by
    have := key fun _ => 1
    simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at this
    rw [this]; field_simp; ring
  have e : jointDist f S = (1 / 2) * ∑ u, |d u| := by rw [jointDist, Fintype.sum_prod_type]
  rw [e, ← sum_pos_eq_half d zero]
  change |pr (Prog.out _ _ _) - pr (Prog.out _ (I S) (fun _ => none, fun _ => none))| = _
  simp only [pairTest, out_ask, out_ret, realWorld, I_inr, I_inl_none S (s := fun _ => none) rfl,
    ro_none (T := fun _ => none) rfl, ro_some (update_self ..), PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def,
    pr_bind_uniform, pr_pure]
  rw [← key fun u => if decide (heavier f S u) = true then 1 else 0]
  refine congrArg _ (sum_congr rfl fun u _ => ?_)
  have : heavier f S u ↔ 0 < d u := sub_pos.symm
  by_cases h : 0 < d u <;> simp [this, h]

/-! ## The best simulator, if its cost is left aside -/

/-- A table with a preimage of every y that has one. -/
abbrev Sections (f : X → Y) := (y : Y) → {x // f x = y ∨ ∀ x', f x' ≠ y}

instance (f : X → Y) (y : Y) : Nonempty {x // f x = y ∨ ∀ x', f x' ≠ y} := by
  by_cases h : ∃ x, f x = y
  · exact ⟨⟨_, .inl h.choose_spec⟩⟩
  · exact ⟨⟨Classical.arbitrary X, .inr fun x e => h ⟨x, e⟩⟩⟩

theorem jointDist_sections (f : X → Y) : jointDist f (fun y (ω : Sections f) => (ω y).1) = tv f := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hΩ : (0 : ℝ) < Fintype.card (Sections f) := by exact_mod_cast Fintype.card_pos
  rw [jointDist, tv, sum_comm]
  refine congrArg _ (sum_congr rfl fun y _ => ?_)
  set n : ℝ := (Fintype.card {x // f x = y ∨ ∀ x', f x' ≠ y} : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have count (x : X) : (#{ω : Sections f | (ω y).1 = x} : ℝ) / (Fintype.card Y * Fintype.card (Sections f))
      = (if f x = y ∨ ∀ x', f x' ≠ y then 1 else 0) / (Fintype.card Y * n) := by
    split_ifs with hx
    · have h1 := Fintype.card_filter_piFinset_eq_of_mem
        (fun y => (univ : Finset {x // f x = y ∨ ∀ x', f x' ≠ y})) y (a := ⟨x, hx⟩) (mem_univ _)
      have h2 : Fintype.card (Sections f) = Fintype.card {x // f x = y ∨ ∀ x', f x' ≠ y}
          * #{ω : Sections f | (ω y).1 = x} := by
        rw [Fintype.card_pi, ← mul_prod_erase _ _ (mem_univ y)]
        congr 1
        simp only [card_univ] at h1
        rw [← h1, Fintype.piFinset_univ]
        congr 1; ext ω; simp [Subtype.ext_iff]
      have h3 : (Fintype.card (Sections f) : ℝ) = n * #{ω : Sections f | (ω y).1 = x} := by
        rw [hn]; exact_mod_cast h2
      rw [div_eq_div_iff (by positivity) (by positivity), h3]; ring
    · rw [filter_false_of_mem fun ω _ (e : (ω y).1 = x) => hx (e ▸ (ω y).2)]; simp
  simp only [count]
  by_cases h : ∃ x, f x = y
  · have iff (x) : (f x = y ∨ ∀ x', f x' ≠ y) ↔ f x = y :=
      or_iff_left fun e => e _ h.choose_spec
    have e : n = fibre f y := by rw [hn, Fintype.card_subtype, fibre]; simp only [iff]
    simp only [iff]
    rw [sum_congr rfl (g := fun x => if f x = y then |1 / (Fintype.card X : ℝ) - 1 / (Fintype.card Y * n)| else 0)
      fun x _ => by split_ifs <;> simp, ← sum_filter, sum_const, nsmul_eq_mul, ← e]
    change (fibre f y : ℝ) * _ = _
    rw [← e, ← abs_of_pos hn0, ← abs_mul, abs_of_pos hn0]
    congr 1; field_simp
  · have h' (x) : f x ≠ y := fun e => h ⟨x, e⟩
    have e : n = Fintype.card X := by rw [hn, Fintype.card_subtype]; simp [h']
    have z : fibre f y = 0 := by simp [fibre, h']
    simp only [h', e, z, false_or, if_false, ne_eq, not_false_eq_true, implies_true, if_true, zero_div, zero_sub,
      abs_neg, sum_const, card_univ, nsmul_eq_mul, Nat.cast_zero]
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]; field_simp

/-- If the cost of the simulator is left aside, indifferentiability says that f is near uniform and no more.
What a named simulator adds is that it is efficient. -/
theorem exists_simulator_iff [Nonempty M] (f : X → Y) (ε : ℝ) :
    (∃ S : Simulator M X Y, Indifferentiable f S ε) ↔ tv f ≤ ε := by
  refine ⟨fun ⟨S, h⟩ => ?_, fun h => ⟨_, indifferentiable_of_sampler _ f ((jointDist_sections f).trans_le h)⟩⟩
  obtain ⟨a, b⟩ := advantage_eq_tv f S (Classical.arbitrary M)
  simpa only [b, Nat.cast_one, one_mul] using h 1 _ a

/-! ## Simulators without memory -/

/-- Run the simulator on the construction, ask the primitive and compare. -/
noncomputable def rerunTest (S : Simulator M X Y) (m : M) : Distinguisher M X Y :=
  ((S.step m S.init).rename .inr fun _ y => y).bind fun r => .ask (.inl m) fun x : X => .ret (decide (r.1 = x))

/-- The construction alone, with the table of the primitive. -/
noncomputable def seen (f : X → Y) : Oracle M (fun _ => Y) (M → Option X) := fun m T =>
  (randomOracle m T).map fun r => (f r.1, r.2)

/-- The construction alone, with the table of its own answers. -/
noncomputable def seen' (f : X → Y) : Oracle M (fun _ => Y) (M → Option Y) := fun m T =>
  match T m with
  | some y => PMF.pure (y, T)
  | none => (PMF.uniformOfFintype X).bind fun x => PMF.pure (f x, update T m (some (f x)))

theorem map_update (f : X → Y) (T : M → Option X) (m x) :
    (fun m' => (update T m (some x) m').map f) = update (fun m' => (T m').map f) m (some (f x)) := by
  funext m'; by_cases e : m' = m
  · subst e; simp
  · simp [update_of_ne e]

theorem out_seen {α} (f : X → Y) (P : Prog M (fun _ => Y) α) (T : M → Option X) :
    P.out (seen' f) (fun m => (T m).map f) = P.out (seen f) T := by
  refine out_state _ _ (fun T : M → Option X => fun m => (T m).map f) (fun m T => ?_) P T
  cases e : T m with
  | some x => simp [seen, seen', e, ro_some e, PMF.pure_map]
  | none => simp only [seen, seen', e, ro_none e, Option.map_none, PMF.map_bind, PMF.pure_map, map_update]

/-- The program has guessed h m from the construction alone. -/
noncomputable def guessed (f : X → Y) (m : M) (P : Prog M (fun _ => Y) X) (T : M → Option X) : PMF Bool :=
  (P.run (seen f) T).bind fun r => (randomOracle m r.2).bind fun u => PMF.pure (decide (r.1 = u.1))

theorem guessed_some (f : X → Y) (m : M) (x : X) (P : Prog M (fun _ => Y) X) (T : M → Option X) (h : T m = some x) :
    guessed f m P T = (P.out (seen f) T).bind fun x' => PMF.pure (decide (x' = x)) := by
  induction P generalizing T with
  | ret a => simp [guessed, Prog.run, out_ret, ro_some h]
  | rand p k ih =>
    simp only [guessed, Prog.run, out_rand, PMF.bind_bind]
    exact congrArg _ (funext fun ω => ih ω T h)
  | ask m' k ih =>
    simp only [guessed, Prog.run, out_ask, PMF.bind_bind, seen, PMF.bind_map, comp_def]
    cases e : T m' with
    | some x' => simp only [ro_some e, PMF.pure_bind]; exact ih _ T h
    | none =>
      simp only [ro_none e, PMF.bind_bind, PMF.pure_bind]
      refine congrArg _ (funext fun x' => ih _ _ ?_)
      rw [update_of_ne, h]; rintro rfl; simp [h] at e

theorem sum_pr_eq (p : PMF X) : ∑ x, pr (p.bind fun x' => PMF.pure (decide (x' = x))) = 1 := by
  have e (x) : pr (p.bind fun x' => PMF.pure (decide (x' = x))) = (p x).toReal := by
    rw [pr, PMF.bind_apply, tsum_eq_single x fun y hy => by simp [hy]]; simp
  simp only [e]
  rw [← ENNReal.toReal_sum fun x _ => p.apply_ne_top x, ← tsum_fintype (L := .unconditional _), p.tsum_coe, ENNReal.toReal_one]

theorem guessed_le (f : X → Y) (m : M) (P : Prog M (fun _ => Y) X) (T : M → Option X) (h : T m = none) :
    pr (guessed f m P T) ≤ Fintype.card Y / Fintype.card X := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (1 : ℝ) ≤ Fintype.card Y := by exact_mod_cast Fintype.card_pos
  induction P generalizing T with
  | ret a =>
    simp only [guessed, Prog.run, ro_none h, PMF.bind_bind, PMF.pure_bind, pr_bind_uniform, pr_pure]
    exact div_le_div_of_nonneg_right (by simpa using hY) hX.le
  | rand p k ih =>
    simp only [guessed, Prog.run, PMF.bind_bind]
    exact pr_bind_le_const _ _ (by positivity) fun ω => ih ω T h
  | ask m' k ih =>
    simp only [guessed, Prog.run, PMF.bind_bind, seen, PMF.bind_map, comp_def]
    cases e : T m' with
    | some x' => simp only [ro_some e, PMF.pure_bind]; exact ih _ T h
    | none =>
      simp only [ro_none e, PMF.bind_bind, PMF.pure_bind]
      by_cases hm : m' = m
      · subst hm
        rw [pr_bind_uniform]
        refine div_le_div_of_nonneg_right ?_ hX.le
        let L (y : Y) : PMF X := (k y).out (seen' f) (update (fun m => (T m).map f) m' (some y))
        calc _ = ∑ x, pr ((L (f x)).bind fun x' => PMF.pure (decide (x' = x))) :=
              sum_congr rfl fun x _ => congrArg pr <| (guessed_some f m' x _ _ (update_self ..)).trans <| by
                rw [← out_seen, map_update]
          _ ≤ ∑ x, ∑ y, pr ((L y).bind fun x' => PMF.pure (decide (x' = x))) :=
              sum_le_sum fun x _ => single_le_sum
                (f := fun y => pr ((L y).bind fun x' => PMF.pure (decide (x' = x))))
                (fun _ _ => pr_nonneg _) (mem_univ _)
          _ = _ := by rw [sum_comm]; simp [sum_pr_eq]
      · exact pr_bind_le_const _ _ (by positivity) fun x => ih _ _ (by rw [update_of_ne (Ne.symm hm), h])

/-- The probability that two runs of the simulator on one question, from its first state and on one
oracle, give the same answer. -/
noncomputable def agree (S : Simulator M X Y) (m : M) : ℝ :=
  ((S.step m S.init).bind fun r => (S.step m S.init).bind fun r' => .ret (decide (r.1 = r'.1))).accept
    randomOracle fun _ => none

/-- A simulator without memory is caught by a repeated question as often as two of its answers differ. -/
theorem memoryless_repeat (f : X → Y) (S : Simulator M X Y) [Subsingleton S.State] (m : M) :
    advantage f S (repeatTest m) = 1 - agree S m := by
  have a : (repeatTest (X := X) (Y := Y) m).accept (realWorld f) (fun _ => none) = 1 := by
    simp [Prog.accept, repeatTest, Prog.run, realWorld, randomOracle, PMF.map, PMF.bind_bind, comp_def,
      PMF.bind_const]
  have b : (repeatTest (X := X) (Y := Y) m).accept (idealWorld S) (S.init, fun _ => none) = agree S m := by
    simp only [agree, Prog.accept, repeatTest, Prog.run, idealWorld, run_bind, PMF.bind_map, PMF.map_bind,
      PMF.pure_map, comp_def, Subsingleton.elim (_ : S.State) S.init]
  rw [advantage, a, b]
  exact abs_of_nonneg (sub_nonneg.2 (accept_mem _ _ _).2.1)

theorem memoryless_rerun (f : X → Y) (S : Simulator M X Y) (m : M) :
    agree S m - Fintype.card Y / Fintype.card X ≤ advantage f S (rerunTest S m) := by
  have a : (rerunTest S m).accept (realWorld f) (fun _ => none) ≤ Fintype.card Y / Fintype.card X := by
    refine le_of_eq_of_le ?_ (guessed_le f m ((S.step m S.init).bind fun r => .ret r.1) (fun _ => none) rfl)
    have e : (fun q s => (realWorld f (.inr q) s).map fun r => (r.1, r.2)) = seen (M := M) f :=
      funext₂ fun _ _ => PMF.map_id _
    simp only [Prog.accept, pr, guessed, rerunTest, run_bind, run_rename, e, Prog.run, PMF.map_bind, PMF.pure_map,
      PMF.bind_bind, PMF.pure_bind]
    rfl
  have b : (rerunTest S m).accept (idealWorld S) (S.init, fun _ => none) = agree S m := by
    have e := run_state randomOracle (fun q s => (idealWorld S (.inr q) s).map fun r => (r.1, r.2))
      (fun T : M → Option Y => (S.init, T)) (fun _ _ => PMF.map_id _) (S.step m S.init) fun _ => none
    simp only [agree, Prog.accept, rerunTest, run_bind, run_rename, e, Prog.run, PMF.bind_map, PMF.map_bind,
      PMF.pure_map, comp_def]
    simp only [idealWorld, PMF.bind_map, comp_def]
  rw [advantage, b, abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

/-- With no memory and at most c questions a step, a simulator's
error is at least (1 - |Y| / |X|) / (c + 3). -/
theorem memoryless_loses {f : X → Y} {S : Simulator M X Y} [Subsingleton S.State] (m : M) {c : ℕ} {ε : ℝ}
    (hc : (S.step m S.init).Asks c) (h : Indifferentiable f S ε) :
    1 - (Fintype.card Y : ℝ) / Fintype.card X ≤ (c + 3) * ε := by
  have a := h 2 (repeatTest m) fun _ _ => trivial
  have b := h (c + 1) (rerunTest S m) ((asks_iff_cost _ _).2
    ((((asks_iff_cost _ _).1 hc).rename (e := Sum.inr) _ fun _ => rfl).bind fun _ => ⟨le_rfl, fun _ => trivial⟩))
  rw [memoryless_repeat] at a
  have := memoryless_rerun f S m
  push_cast at a b; linarith

end HashToGroup.Game
