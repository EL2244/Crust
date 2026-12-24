import Vrf.Core.Witness.Hop
import Vrf.Core.Witness.Fair
/-! # The table: the real and the ideal game -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins Common.Hop
open scoped ENNReal
section
variable {Z Q α β σ τ : Type} {V : Z → Type} {R : Q → Type} (g : (z : Z) → V z)
theorem fixed_seq (p : Prog Z V α) (f : α → Prog Z V β) : fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
theorem fixed_serve {H : (x : Q) → σ → Prog Z V (R x × σ)} {w : (x : Q) → τ → R x × τ} (abs : τ → σ)
    (h : ∀ x l, fixed g (H x (abs l)) = .pure ((w x l).1, abs (w x l).2)) (p : Prog Q R α) (l) (φ) :
    mean (fixed g (p.serve H (abs l))) φ = mean (lawWith (fun x l => .pure (w x l)) p l) fun r => φ (r.1, abs r.2) := by
  induction p generalizing l with
  | ret a => simp only [Prog.serve, fixed, lawWith, mean_pure]
  | draw d k ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b l).trans (mean_bind ..).symm)
  | ask x k ih =>
    refine (congrArg (mean · φ) (fixed_seq g _ _)).trans ?_
    rw [h, PMF.pure_bind, ih]; simp only [lawWith, PMF.pure_bind]
end
variable {N : ℕ} {K C Y α : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]

/-- The mean over hashes, outputs and tables. -/
def allOf (G : (Fin N → C) → (Fin 1 × Fin N → Y) → ((z : Point N K C) → Answer N K C Y z) → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif _) fun c => mean (unif _) fun h => mean (unif _) fun T => mean (unif (Outs N K C Y)) fun h' => G c T (join h h')
theorem allOf_le {G G' : (Fin N → C) → (Fin 1 × Fin N → Y) → ((z : Point N K C) → Answer N K C Y z) → ℝ≥0∞} {e}
    (h : ∀ c T g, G c T g ≤ G' c T g + e) : allOf G ≤ allOf G' + e := by
  simp only [allOf, ← mean_add_const]
  exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => h ..
abbrev tiedAll (c : Fin N → C) (T : Fin 1 × Fin N → Y) (g) (s : Fin N → K) := orc c T g true (fun _ => True) s
omit [Fintype K] [Nonempty K] [Fintype C] [Fintype Y] in
theorem planted (c : Fin N → C) (T : Fin 1 × Fin N → Y) (h h') (s : Fin N → K) :
    join (extend (fun x => (x, s x)) c h) (extend (fun e : Fin 1 × Fin N => ((c, e.2), s e.2)) T h') = tiedAll c T (join h h') s := by
  funext z
  rcases z with ⟨x, k⟩ | ⟨⟨c', x⟩, k⟩ <;> simp only [join, tiedAll, orc, tied, or_true, if_true] <;> split_ifs with e
  · subst e; exact Injective.extend_apply (f := fun x => (x, s x)) (fun _ _ e => (Prod.mk.inj e).1) _ _ x
  · exact extend_apply' _ _ _ fun ⟨y, u⟩ => e (by cases u; rfl)
  · obtain ⟨rfl, rfl⟩ := e
    exact Injective.extend_apply (f := fun e : Fin 1 × Fin N => ((c', e.2), s e.2))
      (fun _ _ e => Prod.ext (Subsingleton.elim _ _) (Prod.mk.inj (Prod.mk.inj e).1).2) _ _ (0, x)
  · exact extend_apply' _ _ _ fun ⟨y, u⟩ => e (by cases u; exact ⟨rfl, rfl⟩)
theorem plant_all (Φ : ((z : Point N K C) → Answer N K C Y z) → (Fin N → C) → (Fin N → K) → ℝ≥0∞) :
    (mean (unif (Fin N × K → C)) fun h => mean (unif (Outs N K C Y)) fun h' => mean (unif (Fin N → K)) fun s =>
      Φ (join h h') (fun x => h (x, s x)) s) = allOf fun c T g => mean (unif _) fun s => Φ (tiedAll c T g s) c s := by
  simp only [allOf, mean_comm _ (unif (Fin N → K))]
  refine mean_congr _ fun s _ => ?_
  have i : Injective fun x => (x, s x) := fun _ _ e => (Prod.mk.inj e).1
  refine (plant i _).trans (mean_congr _ fun c _ => mean_congr _ fun h _ => ?_)
  refine (plant (e := fun e : Fin 1 × Fin N => ((c, e.2), s e.2))
    (fun _ _ e => Prod.ext (Subsingleton.elim _ _) (Prod.mk.inj (Prod.mk.inj e).1).2) _).trans (mean_congr _ fun T _ => ?_)
  simp only [planted, i.extend_apply]
/-- After key generation, the oracles are uniform tables tied to independent seeds, hashes and outputs. -/
theorem real_law (B : (user N K C Y).Pub × (user N K C Y).σ → Prog _ (Answer N K C Y) Prop) :
    (rom N K C Y).law ((user N K C Y).start >>= B) True = allOf fun c T g => mean (unif _) fun s =>
      fixed (tiedAll c T g s) (B (fun _ => c, fun _ => (s, s))) True := by
  have st : (user N K C Y).start = (fun k => (fun _ => k.1, fun _ => (k.2, k.2))) <$> (vrf N K C Y).keygen :=
    (Law.bind_assoc ..).trans (congrArg _ (funext fun k => congrArg Prog.ret
      (Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]; rfl) (funext fun i => by rw [Subsingleton.elim i 0]; rfl))))
  rw [rom_whole, ← plant_all fun G c s => fixed G (B (fun _ => c, fun _ => (s, s))) True]
  refine mean_congr _ fun h _ => mean_congr _ fun h' _ => ?_
  rw [st, keygen_eq, bind_map_left, LawfulMonad.bind_assoc, ← mean_ind_true]
  refine (mean_bind ..).trans (mean_congr _ fun s _ => ?_)
  change mean (fixed _ ((_ <$> each N _) >>= _)) _ = _
  rw [bind_map_left, fixed_seq, fixed_eval _ (noDraw_each fun x => noDraw_call (V := Answer N K C Y) (.inl (x, s x))), PMF.pure_bind, eval_each, mean_ind_true]
  rfl
variable (c : Fin N → C) (T : Fin 1 × Fin N → Y) (g : (z : Point N K C) → Answer N K C Y z) (s : Fin N → K)
theorem output_at (e) : fixed (tiedAll c T g s) ((user N K C Y).output (fun _ => c) e fun _ => (s, s)) = .pure (some (T e)) := by
  obtain ⟨i, x⟩ := e; obtain rfl : i = 0 := Subsingleton.elim _ _
  change PMF.pure (some (tiedAll c T g s (.inr ((c, x), s x)))) = _
  simp [orc, tied]
theorem game_at (x l) : fixed (tiedAll c T g s) ((user N K C Y).host x (fun _ => c, fun _ => (s, s), l)) =
    .pure ((world c T g true s x l).1, fun _ => c, fun _ => (s, s), (world c T g true s x l).2) := by
  rcases x with z | e | (⟨i, x, a⟩ | i) | p
  · change PMF.pure _ = _; simp [world, orc]
  · exact (fixed_seq ..).trans (by rw [output_at, PMF.pure_bind]; rfl)
  · change PMF.pure _ = _; simp [world, said]
  · rfl
  · exact p.elim
theorem bare_at (x l) : fixed (tiedAll c T g s) ((user N K C Y).bare.host x (fun _ => c, fun _ => (s, s))) =
    .pure ((world c T g true s x l).1, fun _ => c, fun _ => (s, s)) := by
  rcases x with z | e | (⟨i, x, a⟩ | i) | p
  · change PMF.pure _ = _; simp [world, orc]; rfl
  · exact (fixed_seq ..).trans (by rw [output_at, PMF.pure_bind]; rfl)
  · change PMF.pure _ = _; simp [world, said]; rfl
  · rfl
  · exact p.elim
theorem ideal_at (u : Empty → Unit) (x l) :
    fixed g ((mh (sim N K C Y) (fun _ => unif Y) x ((c, s), System.acts l)).via (fixer (join u T))) =
      .pure ((world c T g false s x l).1, (c, s), System.acts (world c T g false s x l).2) := by
  rcases x with z | e | (⟨i, x, a⟩ | i) | p
  · simp only [mh_inl, world, orc]
    cases tied N K C Y (c, s) z with
    | none => rfl
    | some u =>
      by_cases o : Seen l u.1
      · simp [System.Sim.under, o, fixer, join]; rfl
      · simp [System.Sim.under, o, fixer, join]; rfl
  · rfl
  · rfl
  · rfl
  · exact p.elim
theorem merge_nil (s₀ : Fin N → K) : merge (Seen ([] : Log N K C Y)) s₀ s = s :=
  funext fun x => if_neg (by simp [System.Opened, System.acts])
variable {c T g s}
theorem real_eq (A : (user N K C Y).Player Prop) : (rom N K C Y).law ((user N K C Y).bare.run A ()) True =
    allOf fun c T g => mean (unif _) fun s => val c T g true s (A fun _ => c) [] fun r => ind r.1 := by
  refine (congrArg (fun p => (rom N K C Y).law p True) (bind_map_left _ _ _)).trans ((real_law _).trans ?_)
  congr 1; funext c T g; congr 1; funext s
  rw [← mean_ind_true, fixed_seq, mean_bind]
  exact (fixed_serve _ (fun _ => (fun _ => c, fun _ => (s, s))) (bare_at c T g s) _ [] _).trans (mean_congr _ fun _ _ => mean_pure ..)
theorem ideal_eq (A : (user N K C Y).Player Prop) : (rom N K C Y).law (((sim N K C Y).game fun _ => unif Y).run A ()) True =
    allOf fun c T g => mean (unif _) fun s => val c T g false s (A fun _ => c) [] fun r => ind r.1 := by
  have r : Redraw (nu (sim N K C Y) fun _ => unif Y) ((unif (Empty → Unit)).bind fun u => (unif (Fin 1 × Fin N → Y)).map (join u)) :=
    @redraw_join _ _ Unit _ _ _ inferInstance _ _ _ _ (fun e => Empty.elim e) fun _ => rfl
  have e (g u T) : fixed g (((sim N K C Y).under [] (sim N K C Y).start >>= fun y =>
      Prod.fst <$> (A y.1).serve (mh _ fun _ => unif Y) (y.2, [])).via (fixer (join u T))) True =
      mean (unif _) fun c => mean (unif _) fun s => val c T g false s (A fun _ => c) [] fun r => ind r.1 := by
    rw [← mean_ind_true, ← mean_unif_prod fun t : (Fin N → C) × (Fin N → K) => val t.1 T g false t.2 (A fun _ => t.1) [] fun r => ind r.1]
    refine (mean_bind ..).trans (mean_congr _ fun t _ => ?_)
    change mean (fixed g ((Prod.fst <$> (A fun _ => t.1).serve _ (t, [])).via _)) _ = _
    rw [via_map, via_serve, ← bind_pure_comp, fixed_seq, mean_bind]
    exact (fixed_serve _ (fun l => (t, System.acts l)) (ideal_at t.1 T g t.2 u) _ [] _).trans (mean_congr _ fun _ _ => mean_pure ..)
  rw [game_run, rom_whole, allOf, mean_comm (unif (Fin N → C))]
  refine mean_congr _ fun h _ => .trans (mean_congr _ fun h' _ => (fixed_aside r _ _).trans ?_)
    ((mean_comm ..).trans (mean_congr _ fun c _ => mean_comm ..))
  refine (mean_bind ..).trans ((mean_congr _ fun u _ => (mean_map ..).trans (mean_congr _ fun T _ => e (join h h') u T)).trans ?_)
  exact (mean_const ..).trans (mean_comm ..)
theorem worlds (b) {A : (user N K C Y).Player Prop} {q : ℕ} (hA : ∀ c, Law.Calls Sum.isLeft (A c) q) :
    (allOf fun c T g => mean (unif _) fun s => val c T g b s (A fun _ => c) [] fun r => ind r.1) ≤
      (allOf fun c T g => mean (unif _) fun s => val c T g (!b) s (A fun _ => c) [] fun r => ind r.1) + .ofReal (q / Fintype.card K) := by
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos)]
  refine allOf_le fun c T g => ?_
  simpa [merge_nil, div_eq_mul_inv] using hop c T g b (F := fun _ r => ind r.1) (F' := fun _ r => ind r.1) (ε := 0)
    (fun _ _ => ind_le_one _) (fun _ _ => ind_le_one _) (fun _ _ => le_self_add) (hA fun _ => c) [] fun _ => Classical.arbitrary K
theorem delta_le {A : (user N K C Y).Player Prop} {q : ℕ} (hA : ∀ c, Law.Calls Sum.isLeft (A c) q) :
    (sim N K C Y).delta (rom N K C Y) (fun _ => unif Y) A ≤ q / Fintype.card K := by
  refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 ?_, sub_le_iff_le_add'.2 ?_⟩ <;>
    refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by positivity) ?_ <;> rw [real_eq, ideal_eq]
  exacts [worlds true hA, worlds false hA]
theorem still : (sim N K C Y).Still (fun _ => unif Y) 2 := by
  rintro (z | _ | _ | p) s hx
  · refine ⟨(sim N K C Y).under s.2 ((tied N K C Y s.1 z).elim (left (left (call z))) fun u => do
      (← right (call (0, u.1))).elim (left (left (call z))) fun y => pure (u.2 y)), ?_, ?_⟩
    · cases tied N K C Y s.1 z with
      | none => exact ⟨rfl, two_pos, fun _ => trivial⟩
      | some u =>
        simp only [System.Sim.under, Option.elim_some, via_bind, right_call, via_call]
        split_ifs
        · exact ⟨rfl, two_pos, fun _ => trivial⟩
        · exact ⟨rfl, two_pos, fun _ => trivial⟩
    · exact (mh_inl ..).trans ((congrArg _ (via_map ..)).trans (Functor.map_map ..))
  · cases hx
  · cases hx
  · exact p.elim
/-- The last word names the seed of an input that is not open. -/
def found (s : Fin N → K) (r : (Fin 1 × Fin N × K) × Log N K C Y) := ind (s r.1.2.1 = r.1.2.2 ∧ ¬ Seen r.2 r.1.2.1)
theorem found_le (r : (Fin 1 × Fin N × K) × Log N K C Y) (s₀) :
    mean (unif _) (fun s => found (merge (Seen r.2) s₀ s) r) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ :=
  (mean_ind_mono _ fun s _ w => (if_neg w.2).symm.trans w.1).trans (guess_le ..)
theorem mauls_of {A : (user N K C Y).Player _} {ε : ℝ} (e0 : 0 ≤ ε)
    (hA : ∀ c T g, mean (unif _) (fun s => val c T g true s (A fun _ => c) [] (found s)) ≤ .ofReal ε) :
    (user N K C Y).chance (rom N K C Y) (Scheme.mauls _) A ≤ ε + clash N K C := by
  refine Env.pr_le_ofReal _ (add_nonneg e0 clash_nonneg) ?_
  refine (congrArg (fun p => (rom N K C Y).law p True) (bind_map_left _ _ _)).le.trans ((real_law _).le.trans ?_)
  refine (allOf_le (G' := fun c T g => mean (unif _) fun s => ind (¬ Apart fun z => tiedAll c T g s (.inl z)))
    (e := .ofReal ε) fun c T g => ?_).trans ?_
  · refine le_trans ?_ (add_le_add_right (hA c T g) _)
    simp only [val, found]
    rw [← mean_add]
    refine mean_mono _ fun s _ => ?_
    rw [← mean_ind_true, fixed_seq, mean_bind, ← mean_const (lawWith _ _ _) (ind _), ← mean_add]
    refine (fixed_serve _ (fun l => (fun _ => c, fun _ => (s, s), l)) (game_at c T g s) _ [] _).le.trans (mean_mono _ fun r hr => ?_)
    have inv := lawWith_inv (Inv := fun l : Log N K C Y => ∀ a y, ⟨.act a, y⟩ ∈ l → y = said s a) (fun x l i r hr => ?_) _
      (fun _ _ h => by cases h) r hr
    · obtain ⟨⟨i, x, k⟩, l⟩ := r
      obtain rfl : i = 0 := Subsingleton.elim _ _
      refine le_trans (mean_le _ fun v hv => ?_) (ind_or_le ..)
      erw [fixed_seq, PMF.mem_support_bind_iff, verify_eq] at hv
      obtain ⟨y, hy, hv⟩ := hv
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hv
      refine ind_mono fun w => or_iff_not_imp_left.2 fun ap => ?_
      have e : tiedAll c T g s (.inl (x, k)) = c x := by_contra fun n => w.1 (by
        change y ∈ (fixed _ (if tiedAll c T g s (.inl (x, k)) = c x then _ else _)).support at hy
        rw [if_neg n] at hy; exact (PMF.mem_support_pure_iff _ _).1 hy)
      obtain rfl : s x = k := not_not.1 ap x _ _ (Eq.trans (by simp [orc, tied]) e.symm)
      refine ⟨rfl, fun ⟨l', hl, o⟩ => o.elim (fun ⟨l'', h, _⟩ => w.2.2.1 ((h.trans hl).subset (.head _))) fun ⟨x', a, h, e'⟩ => ?_⟩
      obtain rfl : x' = x := e'.resolve_right id
      obtain ⟨⟨_ | b | _, y⟩, hm, u⟩ := List.mem_filterMap.1 (hl.subset h)
      · cases u
      · obtain rfl := (Prod.mk.inj (Option.some.inj u)).1
        obtain rfl := inv _ _ hm
        exact w.2.1 a () hm
      · cases u
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      rcases x with z | e | a | p
      · exact i
      · exact fun a y h => i a y ((List.mem_cons.1 h).resolve_left (by simp))
      · exact fun a y h => (List.mem_cons.1 h).elim (fun e => by cases e; rfl) (i a y)
      · exact p.elim
  · rw [← plant_all fun G _ _ => ind (¬ Apart fun z => G (.inl z)), add_comm, ENNReal.ofReal_add e0 clash_nonneg]
    simp only [mean_const]
    exact add_le_add le_rfl ((mean_mono _ fun h _ => (mean_const _ (ind (¬ Apart h))).le).trans clash_mean)
theorem mauls_le {A : (user N K C Y).Player _} {q : ℕ} (hA : ∀ c, Law.Calls Sum.isLeft (A c) q) :
    (user N K C Y).chance (rom N K C Y) (Scheme.mauls _) A ≤ (q + 1) / Fintype.card K + clash N K C := by
  have pos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  refine mauls_of (by positivity) fun c T g => ?_
  have := hop c T g true (F := found) (F' := fun _ _ => 0) (ε := (Fintype.card K : ℝ≥0∞)⁻¹) (fun _ _ => ind_le_one _) (fun _ _ => zero_le_one)
    (fun r s₀ => (found_le r s₀).trans le_add_self) (hA fun _ => c) [] fun _ => Classical.arbitrary K
  simp only [merge_nil, val, mean_const, zero_add] at this
  refine this.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos pos, ← Nat.cast_succ, ENNReal.ofReal_natCast]; simp [div_eq_mul_inv, add_mul, add_comm]
theorem secret : Secret N K C Y := ⟨still, fun _ => ⟨fun _ => delta_le, fun _ => mauls_le⟩⟩
set_option exponentiation.threshold 600 in
theorem sizes : Sizes := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [clash, Fintype.card_fin] <;> push_cast <;> norm_num
end Vrf.Core.Table
