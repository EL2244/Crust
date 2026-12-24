import Vrf.Core.Witness.LedgerHop
/-! # The ledger: the real and the ideal game -/
noncomputable section
namespace Vrf.Core.Ledger
open Classical Common Function Pins Common.Hop
open Table (plant redraw mix merge keeps_whole Redraw redraw_join join lay)
open scoped ENNReal
set_option linter.unusedSectionVars false
theorem serve_det {Q Q' α σ τ τ' : Type} {R : Q → Type} {R' : Q' → Type} {h : (y : Q') → τ' → PMF (R' y × τ')}
    {H : (x : Q) → σ → Prog Q' R' (R x × σ)} {w : (x : Q) → τ → R x × τ} (a : τ → σ) (b : τ → τ')
    (e : ∀ x t, lawWith h (H x (a t)) (b t) = .pure (((w x t).1, a (w x t).2), b (w x t).2)) (p : Prog Q R α) (t φ) :
    mean (lawWith h (p.serve H (a t)) (b t)) φ = mean (lawWith (fun x t => .pure (w x t)) p t) fun r => φ ((r.1, a r.2), b r.2) := by
  induction p generalizing t with
  | ret a => simp only [Prog.serve, lawWith, mean_pure]
  | draw d k ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b t).trans (mean_bind ..).symm)
  | ask x k ih =>
    refine (mean_lawWith_seq ..).trans ?_
    rw [e, mean_pure, ih]; simp only [lawWith, PMF.pure_bind]
variable {K C X M Y α β σ : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype X] [Fintype Y] [Nonempty Y]
variable {n : ℕ} {cor : Bool}
theorem keys_law (g : K → C) (f : K × X → Y) (L φ) : mean (lawWith (host g f) (each n fun _ => (vrf K C X M Y).keygen) L) φ =
    mean (unif (Fin n → K)) fun s => φ (fun i => (g (s i), s i), L) := by
  induction n with
  | zero => exact (mean_pure ..).trans ((mean_const _ _).symm.trans (mean_congr _ fun s _ => congrArg (φ ⟨·, L⟩) (funext fun i => i.elim0)))
  | succ n ih =>
    rw [← mean_unif_congr (Fin.consEquiv fun _ => K), mean_unif_prod]
    refine (mean_bind ..).trans (mean_congr _ fun k _ => ?_)
    refine (mean_bind ..).trans ((mean_pure ..).trans ?_)
    refine (mean_lawWith_seq (host g f) φ (each n fun _ => (vrf K C X M Y).keygen) (fun v => pure (Fin.cons (g k, k) v)) L).trans ((ih _).trans (mean_congr _ fun s _ => ?_))
    exact (mean_pure _ _).trans (congrArg (φ ⟨·, L⟩) (funext fun i => by cases i using Fin.cases <;> rfl))
abbrev runs (g : K → C) (f : K × X → Y) (p : Prog _ (Answer K C X M Y) Prop) (L) := mean (lawWith (host g f) p L) fun r => ind r.1
theorem real_law (B : (Fin n → C) × (Fin n → K) → Prog _ (Answer K C X M Y) Prop) :
    (env K C X M Y).law ((ring K C X M Y n cor).start >>= B) True = mean (unif (Fin n → K)) fun s =>
      mean (unif (K → C)) fun g => mean (unif (K × X → Y)) fun f => runs g f (B (fun i => g (s i), s)) ∅ := by
  rw [env_law, mean_comm (unif (Fin n → K))]
  refine mean_congr _ fun g _ => .trans (mean_congr _ fun f _ => ?_) (mean_comm ..)
  rw [bind_map_left, mean_lawWith_seq, keys_law]
def allOf (Ψ : (Fin n → C) → (Fin n × X → Y) → (K → C) → (K × X → Y) → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif _) fun c => mean (unif _) fun g => mean (unif _) fun T => mean (unif _) fun f => Ψ c T g f
theorem allOf_le {Ψ Ψ' : (Fin n → C) → (Fin n × X → Y) → (K → C) → (K × X → Y) → ℝ≥0∞} {e}
    (h : ∀ c T g f, Ψ c T g f ≤ Ψ' c T g f + e) : allOf Ψ ≤ allOf Ψ' + e := by
  simp only [allOf, ← mean_add_const]
  exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => h ..
abbrev top : Fin n → Prop := fun _ => True
section
variable (c : Fin n → C) (T : Fin n × X → Y) (g : K → C) (f : K × X → Y) {s : Fin n → K} (i : Injective s)
include i
theorem inj₂ : Injective fun e : Fin n × X => (s e.1, e.2) := fun _ _ e => Prod.ext (i (Prod.mk.inj e).1) (Prod.mk.inj e).2
theorem G_top : G c g top s = extend s c g := funext fun k => by
  unfold G pick; split_ifs with h
  · exact (i.extend_apply c g _).symm.trans (congrArg _ h.choose_spec.2)
  · exact (extend_apply' _ _ _ fun ⟨j, e⟩ => h ⟨j, trivial, e⟩).symm
theorem F_top : F T f top s = extend (fun e : Fin n × X => (s e.1, e.2)) T f := funext fun u => by
  unfold F pick; split_ifs with h
  · exact ((inj₂ i).extend_apply T f (_, u.2)).symm.trans (congrArg _ (Prod.ext h.choose_spec.2 rfl))
  · exact (extend_apply' (f := fun e : Fin n × X => (s e.1, e.2)) T f u fun ⟨j, e⟩ => h ⟨j.1, trivial, congrArg Prod.fst e⟩).symm
theorem G_at (j) : G c g top s (s j) = c j := by rw [G_top c g i, i.extend_apply]
theorem F_at (j x) : F T f top s (s j, x) = T (j, x) := by rw [F_top T f i]; exact (inj₂ i).extend_apply T f (j, x)
omit i in
theorem step_union (z : Call K C X M Y) (L L') : (step g f z (L ∪ L')).2 = (step g f z L).2 ∪ L' := by
  cases z <;> simp only [step]
  split_ifs
  exacts [Set.insert_union.symm, rfl]
theorem game_at (x) (w : W K C X M Y n cor) : lawWith (host (G c g top s) (F T f top s)) ((ring K C X M Y n cor).host x (c, s, w.1))
    (w.2.1 ∪ w.2.2) = let v := world c T g f true s x w; .pure ((v.1, c, s, v.2.1), v.2.2.1 ∪ v.2.2.2) := by
  rcases x with z | e | (⟨j, l, x, m, a⟩ | j) | p
  · simp only [System.host, lawWith_map, lawWith_call, PMF.pure_map, world, orc, true_or, step_union]
  · simp only [System.host, lawWith_map, lawWith_call, PMF.pure_map, world, step, F_at T f i]
  · by_cases h : c j ∈ l <;>
      simp only [System.host, lawWith_map, lawWith_call, lawWith_pure, PMF.pure_map, world, step, F_at T f i, G_at c g i, said, wrote, h,
        if_true, if_false, Set.union_insert]
  · rfl
  · exact p.elim
theorem bare_at (x) (w : W K C X M Y n cor) : lawWith (host (G c g top s) (F T f top s)) ((ring K C X M Y n cor).bare.host x (c, s))
    (w.2.1 ∪ w.2.2) = let v := world c T g f true s x w; .pure ((v.1, c, s), v.2.2.1 ∪ v.2.2.2) := by
  rcases x with z | e | (⟨j, l, x, m, a⟩ | j) | p
  · simp only [System.bare, lawWith_map, lawWith_call, PMF.pure_map, world, orc, true_or, step_union]
  · simp only [System.bare, lawWith_map, lawWith_call, PMF.pure_map, world, step, F_at T f i]
  · by_cases h : c j ∈ l <;>
      simp only [System.bare, lawWith_map, lawWith_call, lawWith_pure, PMF.pure_map, world, step, F_at T f i, G_at c g i, said, wrote, h,
        if_true, if_false, Set.union_insert]
  · rfl
  · exact p.elim
theorem planted (Φ : (K → C) → (K × X → Y) → (Fin n → C) → ℝ≥0∞) :
    (mean (unif (K → C)) fun g => mean (unif (K × X → Y)) fun f => Φ g f fun j => g (s j)) =
      allOf fun c T g f => Φ (G c g top s) (F T f top s) c := by
  refine (plant i _).trans (mean_congr _ fun c _ => mean_congr _ fun g _ => (plant (inj₂ i) _).trans (mean_congr _ fun T _ => mean_congr _ fun f _ => ?_))
  simp only [G_top c g i, F_top _ _ i, i.extend_apply]
end
abbrev twin (K : Type) [Fintype K] (n : ℕ) : ℝ≥0∞ := n ^ 2 * (Fintype.card K : ℝ≥0∞)⁻¹
variable {B : (Fin n → C) × (Fin n → K) → Prog _ (Answer K C X M Y) Prop}
  {Ψ : (Fin n → C) → (Fin n × X → Y) → (K → C) → (K × X → Y) → (Fin n → K) → ℝ≥0∞}
theorem allOf_comm : (allOf fun c T g f => mean (unif _) (Ψ c T g f)) = mean (unif _) fun s => allOf fun c T g f => Ψ c T g f s := by
  simp only [allOf, mean_comm _ (unif (Fin n → K))]
theorem real_le (h : ∀ c T g f s, Injective s → runs (G c g top s) (F T f top s) (B (c, s)) ∅ ≤ Ψ c T g f s) :
    (env K C X M Y).law ((ring K C X M Y n cor).start >>= B) True ≤ (allOf fun c T g f => mean (unif _) (Ψ c T g f)) + twin K n := by
  rw [real_law, allOf_comm]
  refine (mean_le_add_bad _ (B := fun s => ¬ Injective s) (fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _)
    fun s _ i => ?_).trans (add_le_add_right (twins.trans (by simp)) _)
  rw [planted (not_not.1 i) fun g f c => runs g f (B (c, s)) ∅, ← add_zero (allOf fun c T g f => Ψ c T g f s)]
  exact allOf_le fun c T g f => (h c T g f s (not_not.1 i)).trans le_self_add
theorem le_real (h1 : ∀ c T g f s, Ψ c T g f s ≤ 1)
    (h : ∀ c T g f s, Injective s → Ψ c T g f s ≤ runs (G c g top s) (F T f top s) (B (c, s)) ∅) :
    (allOf fun c T g f => mean (unif _) (Ψ c T g f)) ≤ (env K C X M Y).law ((ring K C X M Y n cor).start >>= B) True + twin K n := by
  rw [real_law, allOf_comm]
  refine (mean_le_add_bad _ (B := fun s => ¬ Injective s) (fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ =>
    mean_le_one _ fun _ => h1 ..) fun s _ i => ?_).trans (add_le_add_right (twins.trans (by simp)) _)
  rw [planted (not_not.1 i) fun g f c => runs g f (B (c, s)) ∅, ← add_zero (allOf fun c T g f => runs _ _ _ _)]
  exact allOf_le fun c T g f => (h c T g f s (not_not.1 i)).trans le_self_add
abbrev w₀ : W K C X M Y n cor := ([], ∅, ∅)
theorem worlds (b) {A : (ring K C X M Y n cor).Player α} {q : ℕ} (hA : ∀ c, Law.Calls Sum.isLeft (A c) q)
    {Φ : (Fin n → C) → (Fin n × X → Y) → α × W K C X M Y n cor → ℝ≥0∞} (h1 : ∀ c T r, Φ c T r ≤ 1) :
    (allOf fun c T g f => mean (unif _) fun s => val c T g f b s (A c) w₀ (Φ c T)) ≤
      (allOf fun c T g f => mean (unif _) fun s => val c T g f (!b) s (A c) w₀ (Φ c T)) + q * (n * (Fintype.card K : ℝ≥0∞)⁻¹) := by
  refine allOf_le fun c T g f => ?_
  have e (s₀ s : Fin n → K) : merge (Seen (w₀ (K := K) (C := C) (X := X) (M := M) (Y := Y) (cor := cor)).1) s₀ s = s :=
    funext fun x => if_neg fun h => nomatch h.2
  simpa only [e] using hop c T g f b (h1 c T) (hA c) w₀ fun _ => Classical.arbitrary K
theorem guess_eq (q : ℕ) : q * (n * (Fintype.card K : ℝ≥0∞)⁻¹) + twin K n = .ofReal (guess K n q) := by
  rw [guess, ENNReal.ofReal_div_of_pos (by simp [Fintype.card_pos]), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  simp [div_eq_mul_inv, add_mul, mul_assoc]
theorem bare_eq (A : (ring K C X M Y n cor).Player Prop) (c T g f s) (i : Injective s) :
    runs (G c g top s) (F T f top s) ((A c).serve (ring K C X M Y n cor).bare.host (c, s) >>= fun r => pure r.1) ∅ =
      val c T g f true s (A c) w₀ fun r => ind r.1 := by
  rw [runs, mean_lawWith_seq, ← Set.union_self ∅]
  exact (serve_det (w := world c T g f true s) (fun _ => (c, s)) (fun w => w.2.1 ∪ w.2.2) (bare_at c T g f i) _ w₀ _).trans (mean_congr _ fun _ _ => by exact mean_pure _ _)
theorem ideal_at (c : Fin n → C) (T : Fin n × X → Y) (g f s) (u : Empty → Unit) (x) (w : W K C X M Y n false) :
    lawWith (host g f) ((((blind K C X M Y n).game (unif Y)).host x (c, w.2.2)).via (fixer (join u T))) w.2.1 =
      let v := world c T g f false s x w; .pure ((v.1, c, v.2.2.2), v.2.2.1) := by
  have eG : G c g (fun i => false ∨ Seen w.1 i) s = g := funext fun k => by simp [G, pick, Seen]
  have eF : F T f (fun i => false ∨ Seen w.1 i) s = f := funext fun k => by simp [F, pick, Seen]
  rcases x with z | e | (⟨j, l, x, m, a⟩ | j) | p
  · simp only [world, orc, eG, eF]
    cases z <;> refine (PMF.pure_bind ..).trans ?_ <;> try rfl
    exact congrArg (fun b : Bool => PMF.pure ((b, c, w.2.2), w.2.1)) (by simp [step])
  · rfl
  · by_cases h : c j ∈ l <;> simp only [Ring.Blind.game, world, said, wrote, h, if_true, if_false] <;> rfl
  · rfl
  · exact p.elim
theorem ideal_eq (A : (ring K C X M Y n false).Player Prop) : (env K C X M Y).law (((blind K C X M Y n).game (unif Y)).run A ()) True =
    allOf fun c T g f => mean (unif _) fun s => val c T g f false s (A c) w₀ fun r => ind r.1 := by
  have r : Redraw ((blind K C X M Y n).game (unif Y)).ν ((unif (Empty → Unit)).bind fun u => (unif (Fin n × X → Y)).map (join u)) :=
    @redraw_join _ _ Unit _ _ _ inferInstance _ _ _ _ (fun e => Empty.elim e) fun _ => rfl
  rw [env_law, allOf, mean_comm (unif (Fin n → C))]
  refine mean_congr _ fun g _ => .trans (mean_congr _ fun f _ => (keeps_whole r _ _ _ _ _).trans ?_)
    ((mean_comm ..).trans (mean_congr _ fun c _ => mean_comm ..))
  refine (mean_bind ..).trans ((mean_congr _ fun u _ => (mean_map ..).trans (mean_congr _ fun T _ => ?_)).trans
    ((mean_const ..).trans (mean_comm ..)))
  refine (mean_bind ..).trans (mean_congr _ fun c _ => .trans (mean_const _ _).symm (mean_congr _ fun s _ => ?_))
  change mean (lawWith _ (((A c).serve ((blind K C X M Y n).game (unif Y)).host (c, ∅) >>= fun r => pure r.1).via (fixer (join u T))) _) _ = _
  erw [via_bind, via_serve, mean_lawWith_seq]
  exact (serve_det (w := world c T g f false s) (fun w => (c, w.2.2)) (fun w => w.2.1) (ideal_at c T g f s u) _ w₀ _).trans (mean_congr _ fun _ _ => by exact mean_pure _ _)
theorem hidden : Hidden K C X M Y := fun n q A hA => by
  have e : ((vrf K C X M Y).system n false).bare.run A () = _ := bind_map_left _ _ _
  refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 ?_, sub_le_iff_le_add'.2 ?_⟩ <;>
    refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by unfold guess; positivity) ?_ <;> rw [e, ideal_eq, ← guess_eq]
  · exact (real_le fun c T g f s i => (bare_eq A c T g f s i).le).trans
      ((add_le_add_left (worlds true hA fun _ _ _ => ind_le_one _) _).trans (add_assoc ..).le)
  · refine (worlds false hA fun _ _ _ => ind_le_one _).trans ((add_le_add_left (le_real (cor := false) (Ψ := fun c T g f s => val c T g f true s (A c) w₀ fun r => ind r.1)
      (B := fun y => (A y.1).serve (ring K C X M Y n false).bare.host y >>= fun r => pure r.1)
      (fun _ _ _ _ _ => mean_le_one _ fun _ => ind_le_one _) fun c T g f s i => (bare_eq A c T g f s i).ge) _).trans (le_of_eq ?_))
    rw [add_assoc, add_comm (twin K n)]; rfl
end Vrf.Core.Ledger
