import Vrf.Ring.Quantum.Proof.IdealTell
import Vrf.Ring.Quantum.Proof.IdealTwin
import Vrf.Ring.Proof.Maps
import Vrf.Symmetric.Keys.Proof.Hashed
/-! # The page's sizes, budgets, and the classical games -/
noncomputable section
namespace Vrf.Ring.QIdeal
open Common Classical Function Vrf.Qrom Fintype Vrf.Core
open Symmetric.Ideal (mean_fixed mean_fixed_map join)
open scoped ENNReal
set_option exponentiation.threshold 2000

theorem chance_mem {W : Ideal.World} {G : Type} {RG : G → Type} (E : Env G RG) (p) : 0 ≤ chanceBy W E p ∧ chanceBy W E p ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)⟩
theorem work_le {q d c : ℝ} (hq : 0 ≤ q * d) (hc : 0 ≤ c) : c + 4 * (q * d) ≤ work q d c ∧ work q d c ≤ 2 * c + 8 * (q * d) := by
  have a := Real.sq_sqrt hq; have b := Real.sq_sqrt hc
  have := mul_nonneg (Real.sqrt_nonneg c) (Real.sqrt_nonneg (q * d))
  unfold work; constructor <;> nlinarith [sq_nonneg (√c - 2 * √(q * d))]
theorem small {n U : ℕ} (hU : U ≤ 2 ^ 29) (hn : n ≤ 2 ^ 65) {W c : ℝ} (h0 : 0 ≤ W) (hW : W ≤ c) :
    3 * (n + U) * (1 / 2 ^ 128) + rareCost (2 ^ 320) (2 ^ 160) (2 ^ 128) 8 (n + U) W ≤ 8.01 / 2 ^ 64 + c ^ 9 / 2 ^ 1280 + c ^ 2 / 2 ^ 320 := by
  have : (n : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hn
  have : (U : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hU
  calc _ ≤ 3 * (2 ^ 65 + 2 ^ 29) * (1 / 2 ^ 128) + ((2 ^ 65 + 2 ^ 29) ^ 2 / 2 * (2 ^ 128 / 2 ^ 320) + c ^ (8 + 1) * (2 ^ 160 / 2 ^ 320) ^ 8 +
        c ^ 2 / 2 ^ 320 : ℝ) := by unfold rareCost; push_cast; gcongr
    _ ≤ _ := by rw [show ((2 : ℝ) ^ 160 / 2 ^ 320) ^ 8 = 1 / 2 ^ 1280 by norm_num]; ring_nf; norm_num
theorem tell_page : IdealTellPage := by
  intro W₀ A B K G _ _ _ _ _ RG i o E hi t ⟨hB, hK, hO⟩ U a₀ D q d h v n hU hn c off
  have hR : (Nat.card o.range : ℝ) = 2 ^ 128 := by
    have := sizes o; rw [hK, hO] at this; push_cast at this; linarith
  have b := (tell_le W₀ A B K G RG i o E hi t U 8 (1 / 2 ^ 128) a₀ D 1 q d h v n (by
    have : (U : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hU
    rw [hK, div_le_iff₀ (by positivity)]; push_cast; linarith) (by rw [hR]) c off).1 rfl
  have one : tell (mode i o) E D ≤ 1 := by
    have r : 0 ≤ tellReal (mode i o) E D ∧ tellReal (mode i o) E D ≤ 1 := chance_mem _ _
    have s : 0 ≤ tellIdeal E D ∧ tellIdeal E D ≤ 1 := chance_mem _ _
    exact abs_le.2 ⟨by linarith [r.1, s.2], by linarith [r.2, s.1]⟩
  beta_reduce at b
  rw [hB, hK, hR, add_assoc (min _ _), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at b
  have W0 : 0 ≤ work q d (h + n + 2) := sq_nonneg _
  have n0 : (n : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hn
  have up := (work_le (q := q) (d := d) (c := h + n + 2) (by positivity) (by positivity)).2
  refine ⟨?_, ?_⟩
  · set W := work q (max d (n + 1)) h
    rcases le_total 1 (8 * W / 2 ^ 128) with w | w
    · exact one.trans (le_add_of_le_of_nonneg (Real.one_le_sqrt.2 w) (by positivity))
    have lo : _ ≤ W := (work_le (by positivity) (by positivity)).1
    have : (q : ℝ) * d ≤ q * max (d : ℝ) (n + 1) := by gcongr; exact le_max_left ..
    rw [div_le_one (by positivity)] at w
    refine b.trans (add_le_add ((min_le_right _ _).trans_eq (by rw [roundsCost, mul_one_div]))
      ((small hU hn W0 (c := 2 ^ 127) (by linarith)).trans (by norm_num)))
  · rcases le_total 1 (splitCost q d h n (1 / 2 ^ 128)) with w | w
    · exact one.trans (le_add_of_le_of_nonneg w (by positivity))
    have a := Real.sqrt_nonneg (2 * (1 / 2 ^ 128) * q * d : ℝ)
    have a' := Real.sqrt_nonneg (8 * (1 / 2 ^ 128) * q * (n + 1) : ℝ)
    have e := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * (1 / 2 ^ 128) * q * d by positivity)
    have h0 : (0 : ℝ) ≤ h := by positivity
    unfold splitCost at w
    have : (q : ℝ) * d ≤ 2 ^ 125 := by nlinarith
    exact b.trans (add_le_add (min_le_left _ _) ((small hU hn W0 (c := 1.01 * 2 ^ 129) (by linarith)).trans (by norm_num)))
theorem twin_page : IdealTwinPage := by
  intro W₀ A B K G _ _ _ _ _ RG i o E hi t ⟨hB, hK, _⟩ L j q d h n c
  refine (twin_le W₀ A B K G RG i o E hi t ?_ L j q d h n c).trans ?_
  · have := Nat.descFactorial_eq_factorial_mul_choose (2 ^ 160) 5
    have := Nat.descFactorial_le_pow (2 ^ 160) 5
    rw [hB, hK]
    refine Nat.le_of_mul_le_mul_left (c := Nat.factorial 5) ?_ (by decide)
    calc _ = 2 ^ 160 * (2 ^ 320) ^ 2 * (2 ^ 160).descFactorial 5 := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ _ := by decide +kernel
  · rw [hB, hK, div_eq_mul_one_div _ (2 ^ 160 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg _)
theorem budgets : IdealBudgets := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun _ _ _ c => Symmetric.Keys.calls_less (fun x => by rcases x with _ | _ | _ <;> simp [Tell.off, Tell.oracle]) c.2,
    fun _ c => ⟨counted_less (fun x => by rcases x with ((_ | _) | _) | _ <;> simp [onPerm, counted]) c.1, c.2⟩⟩
theorem mapsSized : MapsSized := let ⟨a, b, c, d, _⟩ := mapsFit; ⟨c, b, a, d⟩

variable {W : Ideal.World} {K A V G : Type} {RG : G → Type} (F : Fn W K A V) (E : Env G RG)
def Twinned (ω : W.Ω) (l : List (A × V)) : Prop := ∃ c ∈ l, ∃ k k', k ≠ k' ∧ (F k c.1).val ω = c.2 ∧ (F k' c.1).val ω = c.2
theorem twin_up (B : Prog W.Z W.R (List (A × V))) : twin F E (up B) = W.Pr fun ω => Twinned F ω <$> B := by
  rw [← chance_up E]; simp only [twin, up, via_map]; rfl
theorem pr_mono {p p' : W.Ω → Prog W.Z W.R Prop} (h : ∀ ω, mean (fixed (W.g ω) (p ω)) ind ≤ mean (fixed (W.g ω) (p' ω)) ind) : W.Pr p ≤ W.Pr p' := by
  simp only [Ideal.World.Pr, ← mean_ind_true, mean_bind]
  exact ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ ind_le_one) (mean_mono _ fun ω _ => h ω)
def quiet (B : ComAdv W K A V) : Prog W.Z W.R (List ((A × V) × K)) := B.via fun | .inl z => call z | .inr _ => pure ()
theorem com_le (B : ComAdv W K A V) (ω : W.Ω) (s : Seen W K A V) (hs : ∀ c l, s.2 c = some l → l = (anyLabeller F).label ω [] c.1 c.2) :
    mean (fixed (W.g ω) (B.serve (comHost (anyLabeller F) ω) s)) (fun r => ind (∃ c ∈ r.1, (F c.2 c.1.1).val ω = c.1.2 ∧
      ∃ l, r.2.2 c.1 = some l ∧ l ≠ some c.2)) ≤ mean (fixed (W.g ω) (quiet B)) fun l => ind (Twinned F ω (l.map Prod.fst)) := by
  induction B generalizing s with
  | ret a =>
    refine (mean_pure _ _).le.trans (le_trans (ind_mono fun ⟨c, hc, e, l, hl, ne⟩ => ?_) (le_trans (by exact le_rfl) (mean_pure _ _).ge))
    have x : ∃ k, (F k c.1.1).val ω = c.1.2 := ⟨_, e⟩
    rw [hs _ _ hl, show (anyLabeller F).label ω [] c.1.1 c.1.2 = some x.choose from dif_pos x] at ne
    exact ⟨c.1, List.mem_map_of_mem hc, _, _, fun u => ne (congrArg some u), x.choose_spec, e⟩
  | draw d k ih => exact (mean_bind _ _ _).le.trans ((mean_mono _ fun b _ => ih b s hs).trans (mean_bind _ _ _).ge)
  | ask x k ih =>
    rcases x with z | c
    · exact ih _ (z :: s.1, s.2) hs
    refine ih () ((anyLabeller F).present ω c s) fun c' l => ?_
    unfold Labeller.present
    split
    · exact hs c' l
    · by_cases e : c' = c
      · subst e; simp only [update_self]; exact fun u => (Option.some.inj u).symm
      · simp only [update_of_ne e]; exact hs c' l
theorem present_all (L : Labeller F) (ω : W.Ω) {β : Type} (b : β) (l : List (A × V)) (s : Seen W K A V) :
    ∃ s' : Seen W K A V, (∀ c, (s.2 c).isSome ∨ c ∈ l → (s'.2 c).isSome) ∧
      (l.foldr (fun c w => call (R := Two W.R fun _ => Unit) (.inr c) >>= fun _ => w) (pure b)).serve (comHost L ω) s = pure (b, s') := by
  induction l generalizing s with
  | nil => exact ⟨s, by simp, rfl⟩
  | cons c l ih =>
    obtain ⟨s', h, e⟩ := ih (L.present ω c s)
    refine ⟨s', fun c' hc => h c' ?_, e⟩
    unfold Labeller.present
    by_cases u : c' = c
    · subst u; left; split <;> simp [*]
    · split <;> simpa [u] using hc
theorem serve_up (L : Labeller F) (ω : W.Ω) {β : Type} (B : Prog W.Z W.R β) (s : Seen W K A V) (φ : β × Seen W K A V → ℝ≥0∞) (ψ : β → ℝ≥0∞)
    (h : ∀ b s, ψ b ≤ φ (b, s)) : mean (fixed (W.g ω) B) ψ ≤ mean (fixed (W.g ω) ((up B).serve (comHost L ω) s)) φ := by
  induction B generalizing s with
  | ret a => exact (mean_pure _ _).le.trans ((h a s).trans (mean_pure _ _).ge)
  | draw d k ih => exact (mean_bind _ _ _).le.trans ((mean_mono _ fun b _ => ih b s).trans (mean_bind _ _ _).ge)
  | ask x k ih => exact ih _ _
theorem leaves_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : (x : Q) → Prog Q' R' (R x))
    (hp : Leaves P p) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact Hop.leaves_bind (Hop.leaves_true _) fun r _ => ih r (hp r)
theorem covers : TwinCovers := by
  intro W K A V G RG F E
  refine ⟨fun B => ?_, fun B => ?_, fun L B => ?_, fun o j q d h => ⟨fun B f c hf => ⟨?_, ?_⟩, fun B n c few => ⟨?_, ?_⟩⟩⟩
  · rw [collToTwin, twin_up]
    refine pr_mono fun ω => ?_
    rw [mean_fixed, mean_fixed_map, mean_fixed]
    refine mean_mono _ fun r _ => (mean_pure _ _).le.trans ?_
    rcases r with _ | ⟨a, k, k'⟩
    · simp
    · simp only [mean_fixed_map, (F k a).runs, mean_pure]
      exact ind_mono fun ⟨_, _, _, e, ne, v⟩ => by cases e; exact ⟨_, List.mem_singleton_self _, k, k', ne, rfl, v.symm⟩
  · have : comToTwin (RG := RG) B = up (List.map Prod.fst <$> quiet B) := by
      simp only [comToTwin, up, quiet, via_map, via_via]; congr; funext c; cases c <;> rfl
    rw [this, twin_up]
    refine pr_mono fun ω => ?_
    simp only [bind_pure_comp, mean_fixed_map]
    exact com_le F B ω _ nofun
  · rw [twin_up]
    refine pr_mono fun ω => ?_
    simp only [twinToCom, serve_seq, bind_pure_comp, mean_fixed_map, mean_fixed]
    refine serve_up F L ω B _ _ _ fun l s => ?_
    obtain ⟨s', h, e⟩ := present_all F L ω (l ×ˢ Finset.univ.toList (α := K)) l s
    refine le_trans (ind_mono fun ⟨c, hc, k, k', ne, a, a'⟩ => ?_) (by rw [e]; exact le_trans (by exact le_rfl) <| (mean_pure _ _).ge)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h c (.inr hc))
    by_cases u : x = some k
    · exact ⟨(c, k'), by simpa using hc, a', x, hx, fun v => ne (Option.some.inj (u.symm.trans v))⟩
    · exact ⟨(c, k), by simpa using hc, a, x, hx, u⟩
  · refine counted_pass (c.bind fun r => ?_) (fun _ _ => ⟨rfl, le_rfl, fun _ => trivial⟩) fun _ => ⟨le_rfl, fun _ => trivial⟩
    rcases r with _ | ⟨a, k, _⟩
    exacts [trivial, Law.calls_map.2 (hf k a)]
  · refine leaves_via _ (Hop.leaves_bind (Hop.leaves_true _) fun r _ => ?_)
    rcases r with _ | ⟨a, k, _⟩
    exacts [Nat.zero_le _, Hop.leaves_bind (Hop.leaves_true _) fun _ _ => le_rfl]
  · refine (counted_pass c (fun x hx => ?_) fun x => ?_).map _ <;> cases x
    exacts [⟨rfl, le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩, trivial]
  · exact Hop.leaves_bind (leaves_via _ few) fun l hl => (List.length_map ..).trans_le hl
end Vrf.Ring.QIdeal
