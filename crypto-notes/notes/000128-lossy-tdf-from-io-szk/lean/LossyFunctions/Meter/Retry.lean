import LossyFunctions.Meter.Coins
import LossyFunctions.Meter.Loops

/-!
# The test of a sampling circuit

A sampler that may fail is run until it succeeds. The test of a distribution is then the test of any small circuit that
samples it, since it does not matter which.
-/

noncomputable section
namespace LossyFunctions.Meter
open Complexity Cryptography Filter Function Regime

section
variable {Ω Y : Type} {R : ℕ}

/-- The paper's X*: the first success in `R` trials. -/
def retry (X : Ω → Option Y) (ρ : Fin R → Ω) : Option Y := Fin.findSome? fun b => X (ρ b)

variable [Finite Ω] [Nonempty Ω] [Fintype Y]

theorem statDist_retry (X X' : Ω → Option Y) : statDist (law (retry (R := R) X)) (law (retry (R := R) X')) ≤
    R * ∑ y, |((unif Ω).pr fun ω => X ω = some y) - (unif Ω).pr fun ω => X' ω = some y| := by
  have trials (X : Ω → Option Y) : law (retry (R := R) X) = ((law X).iid (Fin R)).map Fin.findSome? := by
    rw [Law.iid, ← law_pi_eq_pi]; rfl
  have one : Close (∑ y, |((unif Ω).pr fun ω => X ω = some y) - (unif Ω).pr fun ω => X' ω = some y|)
      (law X) (law X') := by
    refine close_of_sum_abs ?_
    rw [Fintype.sum_option, two_mul]
    refine add_le_add ?_ le_rfl
    rw [pr_law, pr_law, pr_fail, pr_fail, sub_sub_sub_cancel_left, abs_sub_comm, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  rw [trials, trials]
  simpa using ((one.iid (Fin R)).map Fin.findSome?).statDist_le

/-- If a sampler succeeds often enough and every output is unlikely, then with repetition even failure is unlikely. -/
theorem mass_retry_le {X : Ω → Option Y} {M k : ℕ} (unlikely : ∀ y, ((unif Ω).pr fun ω => X ω = some y) ≤ 1 / 2 ^ k)
    (often : 1 ≤ M * ∑ y, (unif Ω).pr fun ω => X ω = some y) (many : M * k + 1 ≤ R) (o : Option Y) :
    (law (retry (R := R) X)).mass o ≤ R / 2 ^ k := by
  rw [Law.mass_def, pr_law, unif_fun]
  rcases o with _ | y
  · refine (Law.pr_mono _ (E' := fun ρ : Fin R → Ω => ∀ b, X (ρ b) = none) fun _ => Fin.findSome?_eq_none_iff.1).trans ?_
    have fails := pr_fail (unif Ω) X
    rw [Law.pr_iid_forall _ fun ω => X ω = none, Fintype.card_fin, fails]
    refine (pow_le_inv_two_pow (k := k) (by linarith [(unif Ω).pr_nonneg fun ω => X ω = none]) often
      (by omega)).trans ?_
    exact div_le_div_of_nonneg_right (Nat.one_le_cast.2 (by omega)) (by positivity)
  · refine (Law.pr_mono _ (E' := fun ρ : Fin R → Ω => ∃ b, X (ρ b) = some y)
      fun _ => Fin.exists_eq_some_of_findSome?_eq_some).trans ?_
    refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ k) fun b => ?_).trans (by simp [div_eq_mul_inv])
    exact (Law.pr_pi_apply (fun _ => unif Ω) b fun ω => X ω = some y).le.trans (unlikely y)

end

variable [Regime] [Attackers] {u ℓ n m t s : Scale} {γ : Index → ℝ} {Y : Index → Type} [∀ i, Bits (Y i)]
  [∀ i, Data (Y i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] {Φ : ∀ i, (Bool × Str (n i) → Option (Y i)) → ℝ}

/-- The second layer, for any choice of a circuit `pick μ` for each distribution `μ` that has one. -/
theorem IsTest.samplerTest (hΦ : IsTest u ℓ n s γ Φ) (uℓ : u ≤ ℓ) (ℓn : ℓ ≪ n) (nm : n ≤ m) (mt : m ≪ t) (ts : t ≤ s)
    (hY : Short n Y) {k : Index → ℕ} {f : ∀ i, Str (k i) → Bool × Str (n i) → Fin (t i) → Str (t i)} (hf : IsPRF m s f)
    (pick : ∀ i, (Y i → ℝ) → Str (t i) → Option (Y i)) (size : ∀ i μ, HasCirc (pick i μ) (t i))
    (picked : ∀ {μ}, Sampled m μ → ∀* i, ∀ y, ((unif _).pr fun ω => pick i (μ i) ω = some y) = μ i y) :
    IsSamplerTest u ℓ n m γ fun i μ => onCoins (Φ i) (f i) (retry (pick i μ)) := by
  have ms := mt.le.trans ts
  have isSmall {X : ∀ i, Str (t i) → Option (Y i)} (hX : Small t X) :
      Small s fun i => retry (R := t i) (X i) := by small
  have hpick (μ : ∀ i, Y i → ℝ) : Small t fun i => pick i (μ i) :=
    ⟨by small, by small, t, by small, .of_forall fun _ => size _ _⟩
  have observer : Observer s fun i => onCoins (Φ i) (f i) := onCoins_observer hΦ.observer hf.isSmall
  have close {a : Scale} (na : n ≤ a) (am : a ≤ m) {X X' : ∀ i, Str (t i) → Option (Y i)}
      (hX : Small t X) (hX' : Small t X')
      (h : ∀ y : ∀ i, Y i, (fun i => (unif _).pr fun ω => X i ω = some (y i)) ~[a]
        fun i => (unif _).pr fun ω => X' i ω = some (y i)) :
      (fun i => onCoins (Φ i) (f i) (retry (X i))) ~[a] fun i => onCoins (Φ i) (f i) (retry (X' i)) := by
    have total := (Near.sum (S := fun _ => .univ) (ψ := fun _ _ => 0)
      (φ := fun i y => |((unif _).pr fun ω => X i ω = some y) - (unif _).pr fun ω => X' i ω = some y|) (hY.mono na).card
      fun y _ => (h y).abs_sub).nat_mul (m := t) (by small)
    simp only [Finset.sum_const_zero, mul_zero] at total
    refine onCoins_close hΦ.observer hf na am ms (isSmall hX) (isSmall hX') (total.of_le (.of_forall fun i => ?_))
    rw [sub_zero, abs_of_nonneg (statDist_nonneg _ _)]
    exact statDist_retry (X i) (X' i)
  constructor
  case bounded =>
    have worst (i) : ∃ μ, ∀ ν, |onCoins (Φ i) (f i) (retry (pick i ν))| ≤ |onCoins (Φ i) (f i) (retry (pick i μ))| := by
      obtain ⟨_, ⟨μ, rfl⟩, h⟩ := Set.exists_max_image (Set.range (pick i)) (fun X => |onCoins (Φ i) (f i) (retry X)|)
        (Set.toFinite _) ⟨_, 0, rfl⟩
      exact ⟨μ, fun ν => h _ ⟨ν, rfl⟩⟩
    choose μ worst using worst
    obtain ⟨B, hB, bound⟩ := (observer (fun i (_ : Unit) => retry (pick i (μ i))) (by small [hpick μ])).bounded
    exact ⟨B, hB, bound.mono fun i h ν => (worst i ν).trans (h ())⟩
  case estimable =>
    intro K _ _ μ hμ
    obtain ⟨X, hX, samples⟩ := hμ.exists_standard mt
    refine ((observer (fun i key => retry (X i key)) (by small)).mono ms).of_near fun key => ?_
    refine close nm le_rfl (hpick _) (by small) fun y => .of_eventuallyEq ?_
    filter_upwards [picked (hμ.fix key), samples] with i h h'
    rw [h, (h' _).2]
  case close =>
    refine fun hμ hν h => close le_rfl nm (hpick _) (hpick _) fun y => (h y).of_sub_eq ?_
    filter_upwards [picked hμ, picked hν] with i h h'
    rw [h, h']
  case swap =>
    intro μ hμ a b
    have swapped : Small t fun i ω => (pick i (μ i) ω).map fun y => Equiv.swap (a i) (b i) y := by small [hpick μ]
    refine (close le_rfl nm (hpick _) swapped fun y => .of_eventuallyEq ?_).trans
      ((onCoins_rename hΦ.names hf.isSmall (isSmall swapped) (isSmall (hpick μ)) fun i ρ ρ' => ?_).mono (nm.trans ms))
    · filter_upwards [picked hμ, picked (μ := fun i y => μ i (Equiv.swap (a i) (b i) y)) (Samples.swap hμ a b)]
        with i h h'
      rw [h', ← h]
      exact Law.pr_congr _ fun ω => by cases pick i (μ i) ω <;> simp [Equiv.swap_apply_eq_iff]
    · simp only [retry, ← Fin.map_findSome?]
      exact (Option.map_injective (Equiv.injective _)).eq_iff
  case few =>
    intro μ S hμ few zero
    refine onCoins_few hΦ hf uℓ ℓn nm (isSmall (hpick μ)) ⟨fun i => insert none ((S i).image some),
      (few.add (.const 1)).of_le (.of_forall fun i =>
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)), ?_⟩
    filter_upwards [picked hμ, zero] with i h zero ρ
    rcases e : retry (pick i (μ i)) ρ with _ | y
    · simp
    · obtain ⟨b, hb⟩ := Fin.exists_eq_some_of_findSome?_eq_some e
      have pos := pr_unif_pos (E := fun ω => pick i (μ i) ω = some y) ⟨_, hb⟩
      simpa using by_contra fun out => pos.ne' ((h y).trans (zero y out))
  case many =>
    intro μ M hμ unlikely hM often
    refine onCoins_many hΦ hf (ℓn.of_le uℓ) nm (isSmall (hpick μ)) (B := t) (by small) ?_
    have trials : Poly m fun i => M i * (3 * n i) + 1 := by small
    filter_upwards [picked hμ, unlikely, often, trials.le mt] with i h unlikely often trials
    exact mass_retry_le (by simpa only [h] using unlikely) (by simpa only [h] using often) trials

/-- **The second layer.** -/
theorem IsTest.exists_samplerTest [HasGenerator] (hΦ : IsTest u ℓ n s γ Φ) (uℓ : u ≤ ℓ) (ℓn : ℓ ≪ n) (nm : n ≤ m)
    (ms : m ≪ s) (hY : Short n Y) : ∃ G : ∀ i, (Y i → ℝ) → ℝ, IsSamplerTest u ℓ n m γ G := by
  obtain ⟨k, f, hf⟩ := exists_prf (X := fun i => Bool × Str (n i)) (Y := fun i => Fin (s i) → Str (s i)) ms
    (by small) (by small)
  let Works (i) (μ : Y i → ℝ) (X : Str (s i) → Option (Y i)) := ∀ y, ((unif _).pr fun ω => X ω = some y) = μ y
  have choice (i μ) : ∃ X, HasCirc X (s i) ∧ ((∃ X, HasCirc X (s i) ∧ Works i μ X) → Works i μ X) := by
    by_cases h : ∃ X, HasCirc X (s i) ∧ Works i μ X
    exacts [h.imp fun X h => ⟨h.1, fun _ => h.2⟩, ⟨fun _ => none, (IsProj.const _).hasCirc, fun h' => absurd h' h⟩]
  choose pick size works using choice
  refine ⟨_, hΦ.samplerTest uℓ ℓn nm ms le_rfl hY hf pick size fun hμ => ?_⟩
  obtain ⟨X, -, samples⟩ := Samples.exists_standard hμ ms
  exact samples.mono fun i h => works i _ ⟨_, h ()⟩

end LossyFunctions.Meter
