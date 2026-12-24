import Vrf.Core.Witness.Secret
import Vrf.Core.Main
import Vrf.Qrom.Hide
import Vrf.Qrom.Proof.Normal.LateTop
/-! # The table under quantum queries -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins Common.Hop Vrf.Qrom
open Quantum (Attacker)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {N : ℕ} {K C Y α : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]
variable (c : Fin N → C) (T : Fin 1 × Fin N → Y) (g : (z : Point N K C) → Answer N K C Y z)

/-- The two worlds as games whose seeds are cells of a random oracle. -/
def games : Games (Two (Answer N K C Y) (user N K C Y).Reply) fun _ : Option (Fin N) => K := ⟨Log N K C Y, pure [], fun
  | b, .inl z, l => (·, l) <$> if b ∨ Seen l (spot z).1 then (fun k => orc c T g b (Seen l) (fun _ => k) z) <$> call (some (spot z).1)
      else pure (g z)
  | _, .inr (.output e), l => pure (some (T e), ⟨.output e, some (T e)⟩ :: l)
  | _, .inr (.act (.prove i x a)), l => (fun k => ((some k, ()), ⟨.act (.prove i x a), (some k, ())⟩ :: l)) <$> call (some x)
  | _, .inr (.act (.corrupt i)), l => (fun s => (some s, ⟨.act (.corrupt i), some s⟩ :: l)) <$> each N fun x => call (some x)
  | _, .inr (.peek p), _ => p.elim, fun l => fun
  | .inl z => if Seen l (spot z).1 then pure False else (· = (spot z).2) <$> call (some (spot z).1)
  | .inr _ => pure False⟩
omit [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y] in
theorem orc_spot (b O s z) : orc c T g b O (fun _ => s (spot z).1) z = orc c T g b O s z := by rcases z with ⟨x, k⟩ | ⟨⟨c', x⟩, k⟩ <;> rfl
omit [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y] in
theorem orc_off {b : Bool} {O s z} (h : ¬ (b ∨ O (spot z).1) ∨ s (spot z).1 ≠ (spot z).2) : orc c T g b O s z = g z := by
  rcases z with ⟨x, k⟩ | ⟨⟨c', x⟩, k⟩ <;> simp only [orc, tied, spot] at h ⊢ <;> split_ifs <;> simp_all
theorem games_at (b) (s : Option (Fin N) → K) (x l) : fixed s ((games c T g).host b x l) = .pure (world c T g b (s ∘ some) x l) := by
  rcases x with z | e | (⟨i, x, a⟩ | i) | p
  · simp only [games, world]
    split_ifs with h
    · exact congrArg (fun y => PMF.pure (y, l)) (orc_spot c T g b _ (s ∘ some) z)
    · exact congrArg (fun y => PMF.pure (y, l)) (orc_off c T g (.inl h)).symm
  · rfl
  · rfl
  · refine (fixed_eval s (noDraw_map _ (noDraw_each fun x => noDraw_call (some x)))).trans ?_
    erw [eval_map, eval_each]; rfl
  · exact p.elim
theorem games_chance (b) (p : Prog _ (Two (Answer N K C Y) (user N K C Y).Reply) Prop) :
    (games c T g).chance (.random fun _ => unif K) b p (fun a _ => pure a) =
      (mean (unif _) fun s => val c T g b s p [] fun r => ind r.1).toReal := by
  rw [Games.chance, Env.Pr, random_whole (π := unif (Option (Fin N) → K)) fun z F => redraw z F,
    plant (e := some) (Option.some_injective _)]
  refine congrArg _ (mean_congr _ fun s _ => .trans (mean_congr _ fun s' _ => ?_) (mean_const ..))
  rw [← mean_ind_true]
  refine (congrArg (mean · _) (fixed_seq _ (p.serve _ []) _)).trans ((mean_bind ..).trans ?_)
  refine (fixed_serve _ id (games_at c T g b _) _ [] _).trans ?_
  rw [extend_comp (Option.some_injective _)]
  exact mean_congr _ fun _ _ => mean_pure ..
theorem games_ok : (games c T g).Ok Sum.isLeft Sum.isLeft := by
  refine ⟨?_, ?_, fun s x l h => ?_⟩
  · rintro b (z | _) l h
    · exact ⟨_, by split_ifs; exacts [fun _ => trivial, trivial], rfl⟩
    · cases h
  · rintro l (z | _)
    · simp only [games]; split_ifs; exacts [trivial, fun _ => trivial]
    · trivial
  · rw [games_at, games_at]
    rcases x with z | e | a | p
    · refine congrArg (fun y => PMF.pure (y, l)) ?_
      by_cases o : Seen l (spot z).1
      · simp only [orc]
        rcases z with ⟨x, k⟩ | ⟨⟨c', x⟩, k⟩ <;> simp only [tied, spot] at o ⊢ <;> split_ifs <;> simp_all
      · have : (s ∘ some) (spot z).1 ≠ (spot z).2 := fun e => by
          have h := h.resolve_left (by simp)
          simp only [games, if_neg o] at h
          exact cast ((PMF.mem_support_pure_iff _ _).1 (h ▸ (PMF.mem_support_pure_iff _ _).2 rfl)) e
        rw [orc_off c T g (.inr this), orc_off c T g (.inr this)]
    · rfl
    · rfl
    · exact p.elim
theorem games_hidden : (games c T g).Hidden (.random fun _ => unif K) Sum.isLeft Sum.isLeft (1 / Fintype.card K) := by
  have grow (l : Log N K C Y) (a y) (x : Option (Fin N)) (h : ∀ u ∈ x, Seen l u) : ∀ u ∈ x, Seen (⟨.act a, y⟩ :: l) u :=
    fun u hu => let ⟨l', s, o⟩ := h u hu; ⟨l', s.trans (List.suffix_cons _ _), o⟩
  refine cells _ _ _ _ _ _ (Sum.elim (fun z => some (spot z).1) fun _ => none) (fun l x => ∀ u ∈ x, Seen l u) _ _ _ (by positivity)
    (games_ok c T g).2.1 (fun _ h => by cases h) ?_ ?_ ?_
  · rintro (z | e | (⟨i, x, a⟩ | i) | p) l
    · by_cases h : Seen l (spot z).1
      · simp only [games, h, or_true, if_true]
        exact fun k y hy => hy.elim (fun m u hu => by
          obtain rfl := Option.some.inj ((List.mem_singleton.1 m).symm.trans hu); exact h) id
      · simp only [games, h, or_false, Bool.false_eq_true, if_false]
        exact fun y hy => hy.elim (fun m => by cases m) id
    · exact fun y hy => hy.elim (fun m => by cases m) id
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact fun k y hy => hy.elim (fun m u hu => by
        obtain rfl := Option.some.inj ((List.mem_singleton.1 m).symm.trans hu)
        exact ⟨_, List.suffix_rfl, .inr ⟨x, a, .head _, .inl rfl⟩⟩) (grow l _ _ _)
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact logged_bind _ _ ▸ Hop.leaves_bind (Hop.leaves_true _) fun r _ y _ u _ => ⟨_, List.suffix_rfl, .inl ⟨_, List.suffix_rfl, trivial⟩⟩
    · exact p.elim
  · rintro s l (z | _) h - o
    · simp only [games, if_pos (o _ rfl)]; rfl
    · cases h
  · rintro s l (z | _) h -
    · simp only [games]
      split_ifs
      · simp [fixed]
      · refine le_of_eq ((mean_congr _ fun v _ => ?_).trans ((mean_ind_eq _ (spot z).2).trans ?_))
        · change PMF.pure _ True = _
          rw [← mean_ind_true, mean_pure]; exact congrArg (ind <| · = _) (@update_self _ _ (_) _ _ _)
        · rw [unif_apply, one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]
    · cases h
theorem games_event (p : Prog _ (Two (Answer N K C Y) (user N K C Y).Reply) α) :
    (games c T g).event (.random fun _ => unif K) Sum.isLeft p = 0 := by
  rw [Games.event, Env.Pr, random_whole (π := unif (Option (Fin N) → K)) fun z F => redraw z F]
  refine (congrArg _ ((mean_congr _ fun s _ => Holds.zero ?_).trans (mean_const ..))).trans rfl
  refine (Holds.serve (I := fun u => ¬ u.2) (fun x u hu => ?_) p (s := ([], False)) id).bind fun r u => .pure u
  cases x <;> exact (Holds.pure (P := Not) id).bind fun e he => (Holds.any _).bind fun r _ => .pure fun w => Or.elim w hu he
variable {c T g}
theorem delta_quantum {A : Attacker _ _ _ Prop} {q d h : ℕ} (hA : A.Caps Sum.isLeft 1 q d h) :
    (sim N K C Y).delta (rom N K C Y) (fun _ => unif Y) A.shadow ≤ √(work q d h / Fintype.card K) := by
  have key (c T g) := (hide _ _ _ _ _ (games c T g) _ (A.shadow fun _ => c) (fun a _ => pure a) _ _ 1 q d h _ (by positivity)
    (Quantum.Lifting.tabled_random _ _) (games_ok c T g) (games_hidden c T g)
    ((enters _ _ _ _ A _ _ _ _ _ hA).1 _ _ _ (fun _ => id) fun _ => id)).2
  simp only [games_chance, games_event, add_zero, Nat.cast_one, one_mul, mul_one_div] at key
  have top (b c T g) : (mean (unif _) fun s => val c T g b s (A.shadow fun _ => c) [] fun r => ind r.1) ≠ ⊤ :=
    mean_ne_top _ fun _ => mean_ind_le_one _ _
  refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 ?_, sub_le_iff_le_add'.2 ?_⟩ <;>
    refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by positivity) ?_ <;> rw [real_eq, ideal_eq] <;>
    refine allOf_le fun c T g => ?_ <;>
    rw [← ENNReal.ofReal_toReal (top true c T g), ← ENNReal.ofReal_toReal (top false c T g),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (Real.sqrt_nonneg _)] <;> refine ENNReal.ofReal_le_ofReal ?_ <;>
    linarith [abs_sub_le_iff.1 (key c T g)]
theorem pseudorandom_quantum {A : Attacker _ _ (user N K C Y).Tests Prop} {q d h : ℕ} (hA : A.Caps Sum.isLeft 1 q d h) :
    |(user N K C Y).pseudorandom (rom N K C Y) (fun _ => unif Y) A.shadow| ≤ 2 * √(work q d h / Fintype.card K) := by
  have one (b) : (sim N K C Y).delta (rom N K C Y) (fun _ => unif Y) (((user N K C Y).answers (fun _ => unif Y) b).run A.shadow) ≤
      √(work q d h / Fintype.card K) := by
    obtain ⟨u, same⟩ := ((plays _ _ _ _ _ _ _ _ _).2.2.1 _ _ _ A q d h (((deltaHides _ _ _ _).2 b).2.2 A).2 hA).2 False
    have P := (plays _ Unit _ _ _ Prop _ (Answer N K C Y) Sum.isLeft).2.2.2.2 _ _ same
    rw [System.Sim.delta, System.real, Prog.Same.pr (P.1 _ ()), Prog.Same.pr (P.2 _ ())]
    exact (delta_quantum u).trans (by rw [Nat.zero_add])
  linarith [(deltaHides _ _ (user N K C Y) fun _ => unif Y).1 (sim N K C Y) (rom N K C Y) A.shadow, one true, one false]
omit [Fintype K] [Nonempty K] in
theorem law (p : Prog _ (Answer N K C Y) Prop) : (Normal.world (.random fun _ => unif C) _ (unif Y)).Pr p = (rom N K C Y).Pr p := by
  have : Proof.twoLaws (fun _ => unif C) (fun _ => unif Y) = coins N K C Y := by funext z; cases z <;> rfl
  rw [Env.Pr, Normal.world, Proof.law_random_two, this, Env.Pr]
theorem seeds_wrong (B) : (seeds N K C).wrong (.random fun _ => unif C)
    ⟨fun c x => first N K C c x Finset.univ.toList, fun c x => first_plain N K C c x _⟩ B ≤ clash N K C := by
  have lift (p : Prog (Fin N × K) (fun _ => C) Prop) (H : ∀ h, Apart h → Holds h Not p) : (Env.random fun _ => unif C).Pr p ≤ clash N K C := by
    rw [Env.Pr, ← ((sides _ _ _ _ _ _).1 (.random fun _ : ((Fin N → C) × Fin N) × K => unif C)).1]
    refine (law (left p)).le.trans (le_clash fun h h' ap a ha => H h ap a ?_)
    rwa [left, Proof.fixed_via _ fun _ => noDraw_call _] at ha
  refine lift _ fun h ap => (Holds.any _).bind fun l _ => .anyOf fun c =>
    .plain (noDraw_bind (fun _ => trivial) fun _ => noDraw_bind (first_plain ..) fun _ => trivial) ?_
  simp only [eval_bind, eval_map, eval_call, eval_pure]
  by_cases e : h (c.2.1, c.2.2) = c.1 c.2.1
  · simp [e, first_at ap e]
  · simp [e]
theorem late_quantum {q d h m M χ want ε} (A : Attacker Unit _ ((vrf N K C Y).Fixes m M) _) (e0 : 0 ≤ ε)
    (sh : ∀ x, mass χ {xs | ∃ i, xs i = x} ≤ ε) (hA : A.Caps Sum.isLeft 1 q d h) : (vrf N K C Y).steers (rom N K C Y) χ want A.shadow ≤
      (vrf N K C Y).allowed (rom N K C Y) χ want A.shadow (unif Y) + clash N K C + √(work q d h * ε) := by
  have := Normal.late _ _ _ _ (seeds N K C).toVerifier (.random fun _ => unif C) (unif Y)
    ⟨fun c x => first N K C c x Finset.univ.toList, fun c x => first_plain N K C c x _⟩ m χ want A.shadow ε 1 q d h
    (Quantum.Lifting.tabled_random _ _) e0 sh ((enters _ _ _ _ A _ _ _ _ _ hA).1 _ _ _ (fun _ => id) (by rintro ((_ | _) | _) <;> simp [Normal.onHash]))
  simp only [Verifier.steers, Verifier.allowed, law, Nat.cast_one, one_mul] at this
  exact this.trans (add_le_add_left (add_le_add_right (seeds_wrong _) _) _)
theorem superposed : Superposed N K C Y := fun q d h => by
  refine ⟨fun _ => delta_quantum, fun _ => pseudorandom_quantum, fun n A hA => ?_, fun _ _ _ _ _ => late_quantum⟩
  · obtain ⟨u, same⟩ := ((plays _ _ _ _ _ _ _ _ _).2.2.1 _ _ _ A q d h ((hiddenIsUnpredictable _ _ _ n).2.2 A).2 hA).2 False
    have P := (plays _ Unit _ _ _ Prop _ (Answer N K C Y) Sum.isLeft).2.2.2.2 _ _ same
    have a := (hiddenIsUnpredictable _ _ (user N K C Y) n).1 (fun _ => unif Y) (1 / Fintype.card Y) (rom N K C Y) A.shadow (by positivity)
      fun _ y => by simp
    have b := (pseudorandom_quantum u).trans (le_of_eq (by rw [Nat.zero_add]))
    rw [System.pseudorandom, Prog.Same.pr (P.1 _ ()), Prog.Same.pr (P.1 _ ()), mul_one_div] at a
    exact a.trans (add_le_add_left ((le_abs_self _).trans b) _)
theorem needs : Needs := by
  refine ⟨fun N C Y _ _ _ _ x => ?_, ?_⟩
  · refine eq_of_sub_eq_zero ((sub_eq_zero.2 ?_).trans rfl)
    have := Env.pr_not (rom N Unit C Y) (((user N Unit C Y).game ((user N Unit C Y).predicts 1)).run
      (fun c => (fun y => [((0, x), y)]) <$> left (right (call ((c 0, x), ())))) ())
    rw [eq_zero fun h h' => ?_] at this
    · exact (sub_eq_zero.1 this.symm).symm
    · refine Holds.map (P := id) (((Holds.any _).map (P' := fun y => y.2.1 = y.1 ∧ y.2.2.2 = []) fun _ _ => ⟨rfl, rfl⟩).bind ?_)
        fun _ u => not_not.2 u
      rintro ⟨k, k', s, l⟩ ⟨e, e'⟩
      obtain rfl : k' = k := e
      obtain rfl : l = [] := e'
      exact .plain (fun _ _ => trivial) (.inl ⟨⟨by simp [System.Opened, System.acts], by simp⟩, rfl⟩)
  · let z (k : Bool) : ((Fin 1 → Unit) × Fin 1) × Bool := ((fun _ => (), 0), k)
    rw [Verifier.forks, Env.Pr, rom_whole, mean_congr (g' := fun _ => 2⁻¹) _ fun h _ => ?_, mean_const]; · simp
    refine (mean_congr (g' := fun h' => ind (h' (z false) ≠ h' (z true))) _ fun h' _ => ?_).trans ?_
    · have H : Holds (join h h') (· = (h' (z false) ≠ h' (z true))) _ := (verify_at (fun _ => ()) 0 false).bind fun v hv =>
        (verify_at (fun _ => ()) 0 true).bind fun w hw => .pure (a := v ≠ none ∧ w ≠ none ∧ v ≠ w) (by simp [hv, hw, z])
      exact (mean_ind_true _).symm.trans ((mean_congr _ fun a ha => congrArg ind (H a ha)).trans (mean_const ..))
    refine (@redraw _ _ _ inferInstance _ (z false) _).trans ((mean_comm ..).trans ((mean_congr _ fun h' _ => ?_).trans (mean_const ..)))
    simp only [update_apply, z]
    cases h' ((fun _ => (), 0), true) <;> simp [mean_unif, ind]
theorem claim : Claim := ⟨fun _ _ _ _ _ _ _ _ _ _ => ⟨unique, graded, fair, secret, superposed⟩, sizes, needs⟩
end Vrf.Core.Table
