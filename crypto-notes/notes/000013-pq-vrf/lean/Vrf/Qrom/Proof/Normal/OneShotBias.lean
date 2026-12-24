import Vrf.Qrom.Proof.Normal.OneShot
import Quantum.Lift.Main
/-! # Full bias under keys of the second kind -/
noncomputable section
namespace Vrf.Qrom.OneShot
open Classical Vrf.Core Function Vrf.Math Vrf.Qrom.Normal
open Quantum (Still Mixture Tabled Code Attacker)
open Common hiding right map_bind
open scoped ENNReal
variable {Q Y P α : Type} {R : Q → Type} (μ : PMF Y) (E : Env Q R)

/-- The answers of the world, on pairs of states. -/
def answers (P : Type) : (c : Q ⊕ P) → E.σ × (P → Option Y) → PMF (Hash R P Y c × E.σ × (P → Option Y)) := (world E P μ).answer
theorem mean_left (p : Prog Q R α) (e) (U : P → Option Y) (F : α × E.σ × (P → Option Y) → ℝ≥0∞) :
    mean (lawWith (answers μ E P) (left p) (e, U)) F = mean (lawWith E.answer p e) fun r => F (r.1, r.2, U) := by
  induction p generalizing e with
  | ret a => exact (mean_pure ..).trans (mean_pure (a, e) fun r => F (r.1, r.2, U)).symm
  | draw d k ih => exact (mean_bind ..).trans (.trans (congrArg _ (funext fun b => ih b e)) (mean_bind ..).symm)
  | ask x k ih => exact (mean_bind ..).trans ((mean_map ..).trans (.trans (congrArg _ (funext fun r => ih r.1 r.2)) (mean_bind ..).symm))
theorem mean_right (z : P) (e) (U : P → Option Y) (F : Y × E.σ × (P → Option Y) → ℝ≥0∞) :
    mean (lawWith (answers μ E P) (right (call z)) (e, U)) F = mean (ro (fun _ => μ) z U) fun r => F (r.1, e, r.2) :=
  (congrArg (mean · F) (lawWith_call (answers μ E P) (Sum.inr z) (e, U))).trans (mean_map ..)
theorem mean_new {z : P} (e) {U : P → Option Y} (h : U z = none) (F : Y × E.σ × (P → Option Y) → ℝ≥0∞) :
    mean (lawWith (answers μ E P) (right (call z)) (e, U)) F = mean μ fun y => F (y, e, update U z (some y)) := by
  rw [mean_right, ro_none _ h, mean_map]
theorem mean_old {z : P} (e) {U : P → Option Y} {y} (h : U z = some y) (F : Y × E.σ × (P → Option Y) → ℝ≥0∞) :
    mean (lawWith (answers μ E P) (right (call z)) (e, U)) F = F (y, e, U) := by rw [mean_right, ro_some _ h, mean_pure]
theorem world_start (F : E.σ × (P → Option Y) → ℝ≥0∞) : mean (world E P μ).start F = mean E.start fun e => F (e, fun _ => none) :=
  (mean_bind E.start _ F).trans (congrArg _ (funext fun e => (mean_map _ _ F).trans (mean_pure _ fun U => F (e, U))))
variable (S : Scheme Q R) (Γ : Signature Q R S.Out) (T : Set Y) (v₀ : S.Out)
/-- The law of the chosen value. -/
def pick : List S.Out → PMF S.Out
  | [] => .pure v₀
  | v :: l => μ.bind fun y => if y ∈ T then .pure v else pick l
theorem choose_le (k) (l : List S.Out) (hl : l.Nodup) (e) (U) (hU : ∀ v ∈ l, U (k, v) = none) {F : S.Out → ℝ≥0∞} {F'} (one : ∀ v, F v ≤ 1)
    (h : ∀ v U', (∃ y ∈ T, U' (k, v) = some y) → F v ≤ F' (v, e, U')) : mean (pick μ S T v₀ l) F ≤
      mean (lawWith (answers μ E _) (choose S Γ Y T k v₀ l) (e, U)) F' + (mean μ fun y => ind (y ∉ T)) ^ l.length := by
  induction l generalizing U with
  | nil => exact (mean_le_one _ one).trans (by simp)
  | cons v l ih =>
    rw [pick, choose, mean_bind, mean_lawWith_seq, mean_new μ E e (hU v (.head _)), List.length_cons, pow_succ', ← mean_mul_const, ← mean_add]
    refine mean_mono _ fun y _ => ?_
    by_cases t : y ∈ T
    · simp only [if_pos t, mean_pure, lawWith_pure]; exact le_add_right (h _ _ ⟨y, t, by simp⟩)
    · simp only [if_neg t, ind_pos t, one_mul]
      exact ih hl.of_cons _ fun w m => by
        simpa [show w ≠ v from fun q => (List.nodup_cons.1 hl).1 (q ▸ m)] using hU w (.tail _ m)
/-- The host and the verdict of the game on signatures. -/
def asking (d : Γ.VK → PMF S.Out) : (c : Q ⊕ Γ.VK) → Option (Γ.VK × S.Out) → Prog Q R (Γ.Asks c × Option (Γ.VK × S.Out))
  | .inl x, s => (·, s) <$> call x
  | .inr k, s => s.elim ((fun m => (m, some (k, m))) <$> sample (d k)) fun f => pure (f.2, s)
def valid (r : Γ.Sig × Option (Γ.VK × S.Out)) : Prog Q R Prop := r.2.elim (pure False) fun f => (· = true) <$> Γ.verify f.1 f.2 r.1
theorem signs_eq (d A) : Γ.signs E d A = E.Pr ((A ()).serve (asking S Γ d) none >>= valid S Γ) :=
  congrArg (fun h => E.Pr ((A ()).serve h none >>= valid S Γ)) (funext fun | .inl _ => rfl | .inr _ => rfl)
variable (tries : List S.Out) (χ : PMF (Fin 1 → S.In))
abbrev V := ((wide S Γ).hashed Y).toVerifier
/-- The owner's host under the game on late inputs, and the verdict there. -/
def both := Law.nest (σ := Option S.Out) (owner S Γ Y T v₀ tries).host (drawing (S := V S Γ (Y := Y)) (N := Unit) χ)
def liked (r : Γ.Sig × Option S.Out × Option ((V S Γ (Y := Y)).Fixed 1 Unit)) : Prog _ (Hash R (Point (wide S Γ).toVerifier) Y) Prop :=
  r.2.2.elim (pure False) fun f => if Injective fun i => (f.1.1 i, f.2 i) then (fun y => ∃ u ∈ y 0, u ∈ T) <$>
    each 1 fun i => (r.2.1.map fun v => .inr (v, r.1)).elim (pure none) ((V S Γ).verify (f.1.1 i) (f.2 i)) else pure False
theorem drawing_left (p : Prog _ (Hash R (Point (wide S Γ).toVerifier) Y) α) (s) :
    (left p).serve (drawing (S := V S Γ (Y := Y)) (N := Unit) χ) s = (·, s) <$> p :=
  (serve_via ..).trans ((congrArg (p.serve · s) (funext fun x => funext fun s => serve_call _ (Sum.inl x) s)).trans
    ((serve_still call p s).trans (by rw [via_self])))
theorem both_left (x s) : both S Γ T v₀ tries χ (.inl x) s = (·, s) <$> left (call x) := rfl
theorem after_le (p : Prog _ Γ.Asks Γ.Sig) (e vk v xs U) (h : ∃ y ∈ T, U ((.inr vk, xs 0), v) = some y) (d) :
    mean (lawWith E.answer (p.serve (asking S Γ d) (some (vk, v)) >>= valid S Γ) e) (fun r => ind r.1) ≤
      mean (lawWith (answers μ E _) (p.serve (both S Γ T v₀ tries χ) (some v, some ((fun _ => .inr vk, ()), xs)) >>= liked S Γ T) (e, U))
        fun r => ind r.1 := by
  induction p using Prog.induction_do generalizing e with
  | hp σ =>
    obtain ⟨y, t, h⟩ := h
    simp only [serve_pure, pure_bind, valid, liked, Option.elim_some, Option.map_some, if_pos (injective_of_subsingleton _), each_succ,
      each_zero, outer_pure, mean_lawWith_map, mean_lawWith_seq, mean_left, lawWith_pure, mean_pure]
    refine mean_mono _ fun r _ => ?_
    obtain ⟨_ | _, e⟩ := r
    · simp
    · simp only [if_true, Option.elim_some, mean_lawWith_map, mean_old μ E e h]; exact ind_mono fun _ => ⟨y, rfl, t⟩
  | hs _ l k ih => simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, mean_lawWith_sample_seq]; exact mean_mono _ fun b _ => ih b e
  | hc c k ih =>
    rcases c with x | vk'
    · simp only [serve_seq, serve_call, asking, both_left, bind_map_left, LawfulMonad.bind_assoc]
      rw [mean_lawWith_seq, mean_lawWith_seq (p := left _), mean_left]
      exact mean_mono _ fun r _ => ih r.1 r.2
    · exact ih v e
theorem before_le (hl : tries.Nodup) (p : Prog _ Γ.Asks Γ.Sig) (e) :
    mean (lawWith E.answer (p.serve (asking S Γ fun _ => pick μ S T v₀ tries) none >>= valid S Γ) e) (fun r => ind r.1) ≤
      mean (lawWith (answers μ E _) (p.serve (both S Γ T v₀ tries χ) (none, none) >>= liked S Γ T) (e, fun _ => none))
        (fun r => ind r.1) + (mean μ fun y => ind (y ∉ T)) ^ tries.length := by
  induction p using Prog.induction_do generalizing e with
  | hp σ => exact ((mean_pure (False, e) fun r => ind r.1).trans ind_false).trans_le zero_le
  | hs _ l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, mean_lawWith_sample_seq, ← mean_add_const l]
    exact mean_mono _ fun b _ => ih b e
  | hc c k ih =>
    rcases c with x | vk
    · simp only [serve_seq, serve_call, asking, both_left, bind_map_left, LawfulMonad.bind_assoc]
      rw [mean_lawWith_seq, mean_lawWith_seq (p := left _), mean_left, ← mean_add_const]
      exact mean_mono _ fun r _ => ih r.1 r.2
    have b : both S Γ T v₀ tries χ (.inr vk) (none, none) = sample χ >>= fun xs =>
        (fun v => (v, some v, some ((fun _ => .inr vk, ()), xs))) <$> choose S Γ Y T (.inr vk, xs 0) v₀ tries := by
      refine congrArg (Prog.draw χ) (funext fun xs => ?_)
      refine (congrArg (_ <$> ·) ((serve_map ..).trans (congrArg _ (drawing_left ..)))).trans ?_
      simp only [Functor.map_map]; rfl
    simp only [serve_seq, serve_call, asking, b, Option.elim_none, bind_map_left, LawfulMonad.bind_assoc, mean_lawWith_sample_seq,
      ← mean_add_const χ]
    refine le_mean _ fun xs _ => ?_
    rw [mean_lawWith_seq (p := choose ..)]
    exact choose_le μ E S Γ T v₀ _ _ hl e _ (fun _ _ => rfl) (fun _ => mean_ind_le_one ..)
      fun v U h => after_le μ E S Γ T v₀ tries χ _ e vk v xs U h _
theorem own_owner (p : Prog _ Γ.Asks α) (s : Option S.Out) (n) (h : s = none → tries.length ≤ n) :
    Law.Own Sum.isLeft Sum.isLeft (owner S Γ Y T v₀ tries).host p s n := by
  have few (k) (l : List S.Out) : (choose S Γ Y T k v₀ l).Calls (fun _ => true) l.length := by
    induction l with
    | nil => trivial
    | cons v l ih => exact ⟨by simp, fun y => Prog.Calls.ite trivial ih⟩
  induction p generalizing s n with
  | ret a => trivial
  | draw d k ih => exact fun b _ => ih b s n h
  | ask c k ih =>
    rcases c with x | vk
    · exact fun r => ih r s n h
    rcases s with _ | v
    · refine ⟨Nat.zero_le _, fun x => Law.spends_map.2 (Law.spends_of_calls (k := 1 * tries.length) ?_ (by simpa using h rfl)
        fun _ _ _ => ih _ _ _ nofun)⟩
      exact ((few _ _).via fun x => Prog.Calls.call_one _).law
    · exact ih _ _ _ nofun
theorem biased : Biased := fun Q Y R S Γ μ E T v₀ tries χ η => by
  have top := mean_ind_ne_top μ (· ∈ T)
  have share : Core.mass μ T = (mean μ fun y => ind (y ∈ T)).toReal := congrArg ENNReal.toReal (mean_ind μ (· ∈ T)).symm
  refine ⟨fun A => ?_, fun A hl hs => ?_, fun A q d h c => ?_⟩
  · rw [Verifier.allowed, late_run, Env.pr_eq_mean, share]
    refine ENNReal.toReal_mono top (mean_le _ fun s _ => (mean_lawWith_seq ..).trans_le (mean_le _ fun r _ => ?_))
    rcases r with ⟨⟨_, _ | f⟩, s⟩
    · exact ((mean_pure (False, s) fun r => ind r.1).trans ind_false).trans_le zero_le
    simp only [Option.elim_some, if_pos (injective_of_subsingleton _), mean_lawWith_map, mean_lawWith_sample, each_succ, each_zero,
      mean_bind', mean_pure']
    refine mean_ind_mono _ fun y _ ⟨s, u, m, t⟩ => ?_
    split_ifs at m <;> cases m; exact t
  · have e : Verifier.steers (V S Γ) (world E _ μ) χ (fun _ (y : Fin 1 → Option Y) => ∃ u ∈ y 0, u ∈ T) ((owner S Γ Y T v₀ tries).run A) =
        (world E _ μ).Pr ((A ()).serve (both S Γ T v₀ tries χ) (none, none) >>= liked S Γ T) :=
      congrArg (world E _ μ).Pr ((late_run ..).trans ((serve_nest ..).trans rfl))
    have m : (mean μ fun y => ind (y ∉ T)).toReal = 1 - Core.mass μ T := by
      rw [share, eq_sub_iff_add_eq', ← ENNReal.toReal_add top (mean_ind_ne_top _ _), mean_ind_add_not]; rfl
    rw [e, sub_le_iff_le_add, ← m, ← ENNReal.toReal_pow]
    refine (hs fun _ => pick μ S T v₀ tries).trans ((signs_eq ..).trans_le (toReal_le_add (PMF.apply_ne_top _ _)
      (ENNReal.pow_ne_top (mean_ind_ne_top _ _)) ?_))
    rw [Env.law_true, Env.law_true]
    refine le_of_le_of_eq (mean_mono _ fun e _ => before_le μ E S Γ T v₀ tries χ hl _ e) ((mean_add_const ..).trans (congrArg (· + _) ?_))
    exact (world_start μ E fun s => mean (lawWith (answers μ E _) _ s) fun r => ind r.1).symm
  · have := (Quantum.Lifting.serve _ _ _ _ _ _ _ _ A (owner S Γ Y T v₀ tries) Sum.isLeft Sum.isLeft q d h 0 tries.length 0
      (fun _ => own_owner S Γ T v₀ tries _ _ _ fun _ => le_rfl) fun _ _ => trivial).1 1 c fun
        | .inl x, s, _ => ⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    exact ⟨by simpa using this.1, this.2 ()⟩
end Vrf.Qrom.OneShot
