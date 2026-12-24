import Vrf.Aborts.Proof.Ties
import Vrf.Math.Tables
/-! # The chain at fixed tables, and its mean -/
noncomputable section
namespace Vrf.Aborts
open Classical Common Qrom Function
open Vrf.Core (Spread left work)
open Math (fill)
open scoped ENNReal
variable {Z X Y Req S Vd W β : Type} {V : Z → Type} [Fintype Y] [Nonempty Y]
variable {point : Req → S → X} {shown : Vd → Bool} {F G : Prover Y Req S Vd} {sim : Req → PMF (Vd × Option (X × Y))}

abbrev Ok (point : Req → S → X) (shown : Vd → Bool) (F G : Prover Y Req S Vd) (sim : Req → PMF (Vd × Option (X × Y)))
    (ε η₁ η₂ : ℝ) (r : Req) : Prop := Spread ((G.start r).map (point r)) ε ∧ statDist (F.start r) (G.start r) ≤ η₁ ∧
  (∀ y a, statDist (F.verdict r y a) (G.verdict r y a) ≤ η₂) ∧ G.joint point shown r = sim r
theorem one (g : Table V) {p : Player V X Y Req Vd} {ε ε' η₁ η₂ x : ℝ} {hidden : Finset Vd} {q d h n : ℕ} (hε : 0 ≤ ε') (le : ε ≤ ε')
    (hh : ∀ v, ¬ shown v → v ∈ hidden) (c : Counted free hashes 1 q d h p) (calls : Law.Calls (· matches .attempt _) p n)
    (only : Only (Ok point shown F G sim ε η₁ η₂) p) (t : Prop → Prop)
    (hx : ∀ y, y ≤ √(n * (q + (h + n)) * ε') + n * (q + (h + n)) * ε' / 2 → (q = 0 → y ≤ n * (h + n) * ε') →
      y + (2 * √(q * d * (n * (hidden.card * ε'))) + h * (n * (hidden.card * ε'))) ≤ x) :
    mean (lawWith (simH g sim) p (([], 0), fun _ => none)) (fun r => ind (t r.1)) ≤
      mean (lawWith (realH g point F) p fun _ => none) (fun r => ind (t r.1)) +
      (.ofReal η₁ + .ofReal η₂) * mean (lawWith (simH g sim) p (([], 0), fun _ => none)) (fun r => r.2.1.2) + .ofReal x := by
  let U : Part Y Req S Vd := ⟨fun r => if Ok point shown F G sim ε η₁ η₂ r then meet (F.start r) (G.start r) else .pure none,
    fun r y a => meet (F.verdict r y a) (G.verdict r y a), fun r => (sim r).support_nonempty.some.1⟩
  have low : U.Under F := ⟨fun r => by simp only [U]; split; exacts [low_left _ _, low_none _], fun _ _ _ => low_left _ _⟩
  have sp : U.Spread point (.ofReal ε') := fun r x => by
    simp only [U]
    split
    · rename_i ok
      refine (low_right _ _ _ (by simp)).trans ((ENNReal.le_ofReal_iff_toReal_le (mean_ind_ne_top _ _) hε).2 (le_trans (le_of_eq ?_)
        ((ok.1 x).trans le)))
      rw [← mean_ind_eq, mean_map]; simp
    · simp
  have s₁ := sim_le (g := g) (U := U) (fun r ok => ⟨by simp only [U, if_pos ok]; exact high_meet ok.2.1,
    fun y a => high_meet (ok.2.2.1 y a), ok.2.2.2⟩) t only calls [] 0 (Nat.lt_succ_self n) fun _ => none
  have s₂ := hide_gap g t hε sp hh c n
  have s₃ := reset hε (counted_reset g point U t c n) (sets_reset g p t sp (n + 1))
  simp only [chance_reset, Nat.add_sub_cancel, Nat.cast_add] at s₃
  have s₄ := hx _ s₃.1 s₃.2
  have s₅ := ENNReal.toReal_mono (mean_ind_ne_top _ _) (hide_le_reset (g := g) (point := point) (shown := shown) (U := U) p t (n + 1))
  have s₆ := ENNReal.toReal_mono (mean_ind_ne_top _ _) (reset_le_real (g := g) (point := point) p t low (n + 1) fun _ => none)
  rw [← hide_seen _ _ []] at s₁
  rw [add_right_comm]
  refine s₁.trans (add_le_add ?_ le_rfl)
  have x0 : 0 ≤ x := le_trans (by positivity) s₄
  refine (ENNReal.toReal_le_toReal (mean_ind_ne_top _ _) (ENNReal.add_ne_top.2 ⟨mean_ind_ne_top _ _, ENNReal.ofReal_ne_top⟩)).1 ?_
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal x0]
  have s₇ := (abs_le.1 (le_sub_iff_add_le.2 s₄)).1
  simp only [Nat.succ_eq_add_one] at s₂ ⊢
  linarith [(abs_le.1 s₂).1]

def realK (point : Req → S → X) (F : Prover Y Req S Vd) : (c : Call Z X Req) → Below V X Y (c.Reply V Y Vd)
  | .other z => call (R := Two V _) (.inl z)
  | .hash x => call (R := Two V fun _ => Y) (.inr x)
  | .attempt r => do let y ← sample (F.start r); sample (F.verdict r y (← call (R := Two V fun _ => Y) (.inr (point r y))))
theorem tie_real (g : Table V) (p : Player V X Y Req Vd) (T) :
    lawWith readY ((p.via (realK point F)).via (fill g)) T = lawWith (realH g point F) p T := by
  rw [via_via, lawWith_via]
  congr 1
  funext c T
  rcases c with z | x | r
  exacts [rfl, lawWith_call .., rfl]
theorem tie_sim (g : Table V) (p : Player V X Y Req Vd) (s T) (φ : Prop × Points X Y × ℕ → ℝ≥0∞) :
    mean (lawWith readY ((p.serve (host sim) s).via (fill g)) T) (fun r => φ r.1) =
      mean (lawWith (simH g sim) p (s, T)) fun r => φ (r.1, r.2.1) := by
  rw [via_serve, mean_lawWith_serve]
  congr 2
  funext c s
  rcases c with z | x | r <;> simp only [under, host, simH, via_map, lawWith_map, PMF.map_comp]
  · exact PMF.pure_map ..
  · rw [← law_look, lookK]; cases s.1.1.find? (·.1 = x) <;> rfl
  · rw [via_sample, lawWith_sample, PMF.map_comp]; rfl
variable {E : Env Z V} {first : Prog Z V W} {rest : W → Player V X Y Req Vd}
theorem rep (f : W → Below V X Y β) (φ : β → ℝ≥0∞) : Rep E (fun g => mean (fixed g first) fun w =>
    mean (lawWith readY ((f w).via (fill g)) fun _ => none) fun r => φ r.1) (mean ((world E).law (left first >>= f)) φ) := by
  refine ⟨_, aside (fun _ => unif Y) (left first >>= f), φ, fun g => ?_, by rw [world, Math.law_beside]⟩
  rw [Math.fixed_aside, Env.mean_law, random_eq]
  simp only [Env.random, mean_pure]
  induction first with
  | ret w => rw [fixed, mean_pure]; rfl
  | draw l k ih => exact (mean_bind ..).trans ((congrArg _ (funext ih)).trans (mean_bind ..).symm)
  | ask z k ih => exact ih _
theorem rep_first (φ : W → ℝ≥0∞) : Rep E (fun g => mean (fixed g first) φ) (mean (E.law first) φ) := ⟨_, first, φ, fun _ => rfl, rfl⟩

/-- A bound u + v ε at each table and each good w gives u + v e. -/
theorem linear {good : W → Prop} {ε : W → ℝ} {e η₁ η₂ u v : ℝ} {hidden : Finset Vd} {q d h n : ℕ} (hE : Quantum.Tabled E all)
    (hh : ∀ v, ¬ shown v → v ∈ hidden) (c : ∀ w, Counted free hashes 1 q d h (rest w))
    (calls : ∀ w, Law.Calls (· matches .attempt _) (rest w) n) (e0 : 0 ≤ e) (h₁ : 0 ≤ η₁) (h₂ : 0 ≤ η₂)
    (he : mean (E.law first) (fun w => if good w then .ofReal (ε w) else 0) ≤ .ofReal e)
    (only : ∀ w, good w → Only (Ok point shown F G sim (ε w) η₁ η₂) (rest w)) (u0 : 0 ≤ u) (v0 : 0 ≤ v)
    (hx : ∀ ε' y, 0 ≤ ε' → y ≤ √(n * (q + (h + n)) * ε') + n * (q + (h + n)) * ε' / 2 → (q = 0 → y ≤ n * (h + n) * ε') →
      y + (2 * √(q * d * (n * (hidden.card * ε'))) + h * (n * (hidden.card * ε'))) ≤ u + v * ε') :
    |real point E first rest F - simulated E first rest sim| ≤
      Core.mass (E.law first) {w | ¬ good w} + (η₁ + η₂) * attempts E first rest sim + (u + v * e) := by
  let P := (world E).law (left first >>= fun w => (rest w).via (realK point F))
  let P' := run E first rest sim
  have fin : mean P' (·.2.2) ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) <|
    Rep.le hE (rep _ _) (.const n) fun g => mean_le _ fun w _ => (tie_sim g _ _ _ fun r => r.2.2).trans_le (count_le (calls w) _)
  have side (t : Prop → Prop) : (mean P' fun r => ind (t r.1)).toReal ≤ (mean P fun r => ind (t r)).toReal +
      (Core.mass (E.law first) {w | ¬ good w} + (η₁ + η₂) * attempts E first rest sim + (u + v * e)) := by
    have all := Rep.le hE (rep (first := first) (fun w => (rest w).serve (host sim) ([], 0)) fun r => ind (t r.1))
      ((rep (first := first) (fun w => (rest w).via (realK point F)) fun r => ind (t r)).add (((rep_first (first := first) fun w => ind (¬ good w)).add
        ((rep (first := first) (fun w => (rest w).serve (host sim) ([], 0)) fun r => r.2.2).mul (.ofReal η₁ + .ofReal η₂))).add
        ((Rep.const (.ofReal u)).add ((rep_first (first := first) fun w => if good w then .ofReal (ε w) else 0).mul (.ofReal v))))) fun g => by
      rw [← mean_mul, ← mean_mul, ← mean_const (fixed g first) (.ofReal u), ← mean_add, ← mean_add, ← mean_add, ← mean_add]
      refine mean_mono _ fun w _ => ?_
      by_cases hw : good w
      · rw [tie_sim g _ _ _ fun r => ind (t r.1), tie_sim g _ _ _ fun r => r.2.2, tie_real, ind_neg (not_not.2 hw), zero_add,
          if_pos hw, ← add_assoc, show ENNReal.ofReal (ε w) = .ofReal (max (ε w) 0) by simp [ENNReal.ofReal_max], ← ENNReal.ofReal_mul v0, ← ENNReal.ofReal_add u0 (by positivity)]
        exact one g (le_max_right ..) (le_max_left ..) hh (c w) (calls w) (only w hw) t fun y => hx _ y (le_max_right ..)
      · exact (mean_ind_le_one ..).trans (le_add_left (le_add_right (le_add_right (ind_pos hw).ge)))
    refine ENNReal.toReal_le_of_le_ofReal (by unfold Core.mass attempts; positivity) ((all.trans (add_le_add_right (add_le_add_right
      (add_le_add_right (mul_le_mul_right he _) _) _) _)).trans_eq ?_)
    unfold Core.mass attempts
    simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ← mean_ind, ENNReal.ofReal_toReal (a := mean (run E first rest sim) _) fin,
      ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
    rfl
  have flip {α : Type} (l : PMF α) (A : α → Prop) : (mean l fun a => ind (¬ A a)).toReal = 1 - (mean l fun a => ind (A a)).toReal := by
    have := congrArg ENNReal.toReal (mean_ind_add_not l A)
    rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _)] at this
    exact eq_sub_of_add_eq' this
  have e₁ : real point E first rest F = (mean P fun r => ind r).toReal := congrArg _ (mean_ind_true P).symm
  have e₂ : simulated E first rest sim = (mean P' fun r => ind r.1).toReal := congrArg ENNReal.toReal (mean_ind P' _).symm
  have a := side id
  have b := side Not
  rw [flip, flip P fun r => r] at b
  rw [e₁, e₂, abs_sub_le_iff]
  simp only [id] at a b
  constructor <;> linarith
end Vrf.Aborts
