import Vrf.Hash.OneInput.Proof.Ideal
import Vrf.Hash.Bias.Proof.Chance
/-! Gaps, secrecy and prediction. -/
noncomputable section
namespace Vrf.Hash.OneInput
open Classical Common Common.Ahead Vrf.Core Vrf.View Function
open scoped ENNReal
variable {Msg X α I Q : Type} {R : Q → Type} {s : Shape Msg} {e : s.Pt ↪ X} {n : ℕ}

theorem counted {o : Q → Bool} {P : (I → Prog Q R α) → (q d c : ℕ) → Prop} (h : ∀ A q d c, Plays o q d c A → P A q d c) :
    Counted o P := ⟨fun A c a => h A 0 0 c (.classical A a), fun A q d c a => h _ q d c (.quantum A a)⟩
theorem chance_not {Ω σ : Type} [Fintype Ω] [Nonempty Ω] (h : Ω → (x : Q) → σ → R x × σ) (pub : Ω → I) (t : σ) (A : I → Prog Q R α)
    (out : α → σ → Ω → Prop) : (View.chance h pub t A fun a l ω => ¬ out a l ω).toReal = 1 - (View.chance h pub t A out).toReal := by
  rw [eq_sub_iff_add_eq', ← ENNReal.toReal_add (chance_ne_top _ _ _ _ _) (chance_ne_top _ _ _ _ _), View.chance, View.chance, ← mean_add]
  simp only [← val_add, ind_add_ind_not, val_const, mean_const, ENNReal.toReal_one]
theorem mean_salts (χ : PMF (Fin n → Half)) {f g : (Fin n → Half) → ℝ≥0∞} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ t, f t ≤ 1) (hg : ∀ t, g t ≤ 1)
    (h : ∀ t, Injective t → (f t).toReal ≤ (g t).toReal + B) :
    (mean χ f).toReal ≤ (mean χ g).toReal + B + Quantum.Textbook.pr χ (¬ Injective ·) := by
  have top {a : ℝ≥0∞} (h : a ≤ 1) : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
  have : mean χ f ≤ mean χ g + .ofReal B + mean χ fun t => ind (¬ Injective t) := by
    rw [← mean_add_const, ← mean_add]
    refine mean_mono _ fun t _ => ?_
    by_cases k : Injective t
    · refine le_trans ?_ le_self_add
      rw [← ENNReal.ofReal_toReal (top (hf t)), ← ENNReal.ofReal_toReal (top (hg t)), ← ENNReal.ofReal_add ENNReal.toReal_nonneg hB]
      exact ENNReal.ofReal_le_ofReal (h t k)
    · rw [ind_pos (p := ¬ _) k]; exact (hf t).trans le_add_self
  have a := mean_ne_top χ hg; have b := mean_ind_ne_top χ fun t => ¬ Injective t
  refine (ENNReal.toReal_mono (by finiteness) this).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (by finiteness) b, ENNReal.toReal_add a (by finiteness), ENNReal.toReal_ofReal hB, Bias.pr_mean]
theorem δ_nonneg : 0 ≤ δ s n := le_max_of_le_right (by positivity)

theorem gaps : Gaps := fun _ X _ _ s e ok n χ corrupt N => counted fun A q d c hA hN => by
  rw [chance_eq e χ corrupt _ A (fun salt a _ ω => Lost e salt ω a) fun salt ω a l =>
    (fixed_map_pure _ (fixed_output ..)).trans (congrArg PMF.pure (propext (by simp [ansI, eval_eq, Lost])))]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Vrf.Qrom.work_nonneg ..) (miss_nonneg s)) (mean_le _ fun salt _ => ?_)
  have := lost_bound e χ corrupt salt ok hA hN (k := 1) (fun a => [a]) fun _ => le_rfl
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at this
  exact le_trans (mean_mono _ fun ω _ => val_le (· = ·) (fun a _ _ _ => ind_mono fun h => ⟨a, by simp, h⟩)
    (fun _ _ _ h => h ▸ ⟨rfl, rfl⟩) _ _ _ rfl) this

section
variable [Fintype X] [Fintype Msg] {χ : PMF (Fin n → Half)} {corrupt : Bool} (ok : s.Ok) (ct : s.counter) {q d c N : ℕ}
include ok
theorem twin_real {salt} (hs : Injective salt) {A : (system s e χ corrupt).Player α} (hA : Plays Sum.isLeft q d c A)
    (hN : Sends Sum.isLeft A N) (out out') (h : ∀ a L ω, Good ω.1 → out a L ω → out' a L (whole e salt ω, ω.1.2.1)) :
    (twinChance e χ corrupt salt true A out).toReal ≤ (realChance e χ corrupt salt A out').toReal +
      ((n * 2 ^ s.h) ^ 2 / 2 ^ 256 + work q d (c + N) * miss s) := by
  have := mul_nonneg (Vrf.Qrom.work_nonneg q d (c + N)) (miss_nonneg s)
  have a := chance_ne_top (realHost e χ corrupt salt) (realPub e salt) [] A out'
  refine (ENNReal.toReal_mono (by finiteness) (twin_le ok hs hA hN out out' h)).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add a (by finiteness), ENNReal.toReal_ofReal (by positivity)]
include ct
theorem delta_le {A : (system s e χ corrupt).Player Prop} (hA : Plays Sum.isLeft q d c A) (hN : Sends Sum.isLeft A N) :
    (sim s e χ corrupt).delta (rom X) (fun _ => unif Node) A ≤ 2 * √(d * q * δ s n) + c * δ s n + rest s χ q d c N := by
  have w := mul_nonneg (Vrf.Qrom.work_nonneg q d (c + N)) (miss_nonneg s)
  have := δ_nonneg (s := s) (n := n)
  have one (salt) (hs : Injective salt) : |(realChance e χ corrupt salt A fun a _ _ => a).toReal -
      (twinChance e χ corrupt salt false A fun a _ _ => a).toReal| ≤
      2 * √(d * q * δ s n) + c * δ s n + ((n * 2 ^ s.h) ^ 2 / 2 ^ 256 + work q d (c + N) * miss s) := by
    have a := twin_real ok hs hA hN (fun a _ _ => a) (fun a _ _ => a) fun _ _ _ _ => id
    have b := twin_real ok hs hA hN (fun a _ _ => ¬ a) (fun a _ _ => ¬ a) fun _ _ _ _ => id
    rw [chance_not, chance_not] at b
    have c := abs_le.1 (twin_close ok hs hA ct fun a _ _ => a).1
    rw [abs_le]; constructor <;> linarith
  rw [System.Sim.delta, real_eq, sim_eq, rest, abs_sub_le_iff]
  constructor <;> refine sub_le_iff_le_add'.2 ((mean_salts χ
    (B := 2 * √(d * q * δ s n) + c * δ s n + ((n * 2 ^ s.h) ^ 2 / 2 ^ 256 + work q d (c + N) * miss s)) (by positivity)
    (fun _ => chance_le_one ..) (fun _ => chance_le_one ..) fun t hs => ?_).trans (by linarith)) <;> linarith [abs_le.1 (one t hs)]
end
theorem secret : Secret := fun _ _ _ _ _ e ok ct _ χ corrupt =>
  ⟨sim_still e χ corrupt, fun _ => counted fun _ _ _ _ hA hN => delta_le ok ct hA hN⟩

theorem fixed_anyOf (g : (x : Q) → R x) (l : List α) (f : α → Prog Q R Prop) (P : α → Prop) (h : ∀ a, fixed g (f a) = .pure (P a)) :
    fixed g (anyOf l f) = .pure (∃ a ∈ l, P a) := by
  induction l with
  | nil => simp [anyOf]; rfl
  | cons a l ih =>
    show fixed g (f a >>= fun u => anyOf l f >>= fun w => pure (u ∨ w)) = _
    simp only [fixed_bind, h, ih, PMF.pure_bind, List.mem_cons, exists_eq_or_imp]; rfl
theorem predicts_eq [Fintype X] (χ : PMF (Fin n → Half)) (corrupt : Bool) (k : ℕ) (A) :
    (system s e χ corrupt).chance (rom X) ((system s e χ corrupt).predicts k) A = (mean χ fun salt => realChance e χ corrupt salt A
      fun a L ω => ∃ g ∈ a.take k, System.Fresh L g.1 ∧ ansI e χ corrupt salt (ω.1 ∘ e) ω.2 (.output g.1) = some g.2).toReal :=
  chance_eq e χ corrupt _ A _ fun _ _ _ _ => fixed_anyOf _ _ _ _ fun _ => fixed_map_pure _ (fixed_output ..)
theorem unpredictable : Unpredictable := fun _ X _ _ s e ok ct n χ corrupt N k => counted fun A q d c hA hN => by
  have w := mul_nonneg (Vrf.Qrom.work_nonneg q d (c + N)) (miss_nonneg s)
  rw [predicts_eq, rest]
  refine (mean_salts χ (g := fun _ => 0) (B := (√(c * δ s n + k / 2 ^ 256) + 2 * √(d * q * δ s n)) ^ 2 +
    ((n * 2 ^ s.h) ^ 2 / 2 ^ 256 + work q d (c + N) * miss s)) (by positivity) (fun _ => chance_le_one ..) (fun _ => zero_le)
    fun salt hs => ?_).trans (by simp only [mean_const, ENNReal.toReal_zero]; linarith)
  let out (a : List (Entry s n × Node)) (L : (system s e χ corrupt).Log) (ω : Full s X n) := ∃ g ∈ a.take k, System.Fresh L g.1 ∧ ω.2 g.1 = g.2
  have a := twin_real ok hs hA hN (fun a L ω => ¬ out a L ω) (fun a L ω => ¬ ∃ g ∈ a.take k, System.Fresh L g.1 ∧
    ansI e χ corrupt salt (ω.1 ∘ e) ω.2 (.output g.1) = some g.2) fun a L ω gd u ⟨g, x, y, z⟩ => u ⟨g, x, y, by
      obtain ⟨_, _, v⟩ := Option.map_eq_some_iff.1 ((whole_eval ok hs gd g.1).symm.trans z); exact v⟩
  rw [chance_not, chance_not] at a
  have b : (twinChance e χ corrupt salt false A out).toReal ≤ k / 2 ^ 256 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((views salt ok).run _ [] (fun _ _ _ _ h => by cases h)
      (fun _ _ v => funext (view_iff.1 v).1.pk) (fun a L ω₀ _ => ?_) A)
    refine (Seldom.union (a.take k).toFinset fun g _ => rare_out ω₀ g.1 g.2).mono (fun ω _ ⟨g, x, y⟩ => ⟨g, List.mem_toFinset.2 x, y⟩) ?_
    rw [div_eq_mul_one_div (k : ℝ), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    gcongr; exact (List.toFinset_card_le _).trans (List.length_take_le ..)
  have c' := (twin_close ok hs hA ct out).2.1
  have : (twinChance e χ corrupt salt true A out).toReal ≤ (√(c * δ s n + k / 2 ^ 256) + 2 * √(d * q * δ s n)) ^ 2 := by
    rw [← Real.sq_sqrt (ENNReal.toReal_nonneg (a := twinChance e χ corrupt salt true A out))]
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (c'.trans ?_) 2
    exact add_le_add (Real.sqrt_le_sqrt (by linarith)) le_rfl
  simp only [ENNReal.toReal_zero]; linarith
end Vrf.Hash.OneInput
