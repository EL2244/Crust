import Shared.Cryptography.ExtraGates.Indist
import Shared.Cryptography.OneWay.XorLemma

/-!
# Yao's XOR lemma, against circuits with extra gates

If small circuits have correlation at most `θ` with a hidden bit, then their correlation with the XOR of `N` independent such
bits is about `θ ^ N` at most. The proof is Levin's, as in `Shared.Cryptography.OneWay.XorLemma`. It only runs the attacker,
so extra gates do no harm.
-/

noncomputable section
namespace Cryptography
open Complexity Finset

variable {G : GateSet} {Ω Ω' X Y : Type} [Bits X] [Bits Y] {s s' t M : ℕ} {θ ρ : ℝ}

/-- Any function of the number of ones among the outputs of at most `m` circuits. -/
theorem hasCircWith_count {ι : Type} [Fintype ι] {m : ℕ} {b : ι → X → F2} (hb : ∀ l, HasCircWith G (b l) s)
    (hm : Fintype.card ι ≤ m) (φ : ℕ → F2) : HasCircWith G (fun x => φ #{l | b l x = 1}) (m * s + (m + 2) ^ 3) := by
  have count := hasCirc_count (b := fun l (y : ι → F2) => y l) (s := 0) (fun l => (IsProj.apply l).hasCirc) hm φ
  have := Nat.mul_le_mul_right s hm
  exact (count.with.comp (HasCircWith.pi_const (f := fun x l => b l x) hb)).mono (by omega)

/-- Given the view, no circuit of cost `s` with the extra gates `G` has correlation above `ρ` with the hidden bit. -/
def UncorrelatedWith (G : GateSet) (s : ℕ) (ρ : ℝ) (μ : Law Ω) (view : Ω → X) (hidden : Ω → F2) : Prop :=
  ∀ C : X → F2, HasCircWith G C s → |μ.ex fun ω => bitSign (C (view ω) + hidden ω)| ≤ ρ

namespace UncorrelatedWith
variable {μ : Law Ω} {view : Ω → X} {hidden : Ω → F2}

theorem mono (h : UncorrelatedWith G s θ μ view hidden) (hs : s' ≤ s) (hρ : θ ≤ ρ) :
    UncorrelatedWith G s' ρ μ view hidden := fun C hC => (h C (hC.mono hs)).trans hρ

theorem nonneg (h : UncorrelatedWith G s θ μ view hidden) : 0 ≤ θ :=
  (abs_nonneg _).trans (h (fun _ => 0) (IsProj.const 0).with)

/-- Nothing is gained by computing with the view. -/
theorem map (h : UncorrelatedWith G s θ μ view hidden) {f : X → Y} (hf : HasCirc f t) (hs : s' + t ≤ s) :
    UncorrelatedWith G s' θ μ (fun ω => f (view ω)) hidden := fun _ hC => h _ ((hC.comp hf.with).mono hs)

/-- The bit has small correlation with any bounded function of the number of ones that `m` small circuits output. -/
theorem abs_ex_count_le {m : ℕ} (hard : UncorrelatedWith G (m * s + (m + 2) ^ 3) θ μ view hidden) {b : Fin m → X → F2}
    (hb : ∀ l, HasCircWith G (b l) s) {h : ℕ → ℝ} (hρ : ∀ c, |h c| ≤ ρ) :
    |μ.ex fun ω => h #{l | b l (view ω) = 1} * bitSign (hidden ω)| ≤ θ * ρ := by
  let e (k : ℕ) : ℝ := μ.ex fun ω => if #{l | b l (view ω) = 1} = k then bitSign (hidden ω) else 0
  have split (h : ℕ → ℝ) :
      (μ.ex fun ω => h #{l | b l (view ω) = 1} * bitSign (hidden ω)) = ∑ k ∈ range (m + 1), h k * e k :=
    μ.ex_comp_mul (fun ω => mem_range.2 (Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin m)))) h _
  let φ (k : ℕ) : F2 := if 0 ≤ e k then 0 else 1
  have best : ∑ k ∈ range (m + 1), |e k| ≤ θ := by
    have point (k : ℕ) : |e k| = bitSign (φ k) * e k := by
      simp only [φ]
      split_ifs with h
      · rw [bitSign_zero, one_mul, abs_of_nonneg h]
      · rw [bitSign_one, neg_one_mul, abs_of_neg (not_le.1 h)]
    simp only [point, ← split, ← bitSign_add]
    exact (le_abs_self _).trans (hard _ (hasCircWith_count hb (Fintype.card_fin m).le φ))
  rw [split, mul_comm]
  calc _ ≤ ∑ k ∈ range (m + 1), ρ * |e k| := (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun k _ => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_right (hρ k) (abs_nonneg _)))
    _ ≤ _ := (mul_sum ..).ge.trans (mul_le_mul_of_nonneg_left best ((abs_nonneg _).trans (hρ 0)))

/-- Levin's isolation lemma. The correlation with the second bit, as a function of the first view, is estimated from a
sample that is wired into the circuit. -/
theorem xor_pair {ν : Law Ω'} {view' : Ω' → Y} {hidden' : Ω' → F2}
    (hard : UncorrelatedWith G (M ^ 2 * (s + 1) + (M ^ 2 + 2) ^ 3) θ μ view hidden) (hM : 0 < M)
    (other : UncorrelatedWith G s ρ ν view' hidden') :
    UncorrelatedWith G s (θ * ρ + 1 / M) (μ.prod ν) (fun ω => (view ω.1, view' ω.2)) fun ω => hidden ω.1 + hidden' ω.2 := by
  intro C hC
  have unit (c : F2) : |bitSign c| = 1 := by rcases bitSign_eq_or c with h | h <;> simp [h]
  let T (x : X) : ℝ := ν.ex fun q => bitSign (C (x, view' q) + hidden' q)
  have hT (x : X) : |T x| ≤ ρ := other _ (hC.comp_proj (f := fun y => (x, y)) (by fun_prop))
  obtain ⟨y, hy⟩ :=
    exists_good_sample μ ν (fun ω q => bitSign (C (view ω, view' q) + hidden' q)) (fun _ _ => (unit _).le) hM
  let b (l : Fin (M ^ 2)) (x : X) : F2 := C (x, view' (y l)) + hidden' (y l)
  have hb (l : Fin (M ^ 2)) : HasCircWith G (b l) (s + 1) :=
    (hC.comp_proj (f := fun x => (x, view' (y l))) (by fun_prop)).op (· + ·) ((IsProj.const (hidden' (y l))).with (s := 0))
  let h (c : ℕ) : ℝ := max (-ρ) (min ρ (((M ^ 2 : ℕ) - 2 * c) / M ^ 2))
  have small := hard.abs_ex_count_le hb (h := h) (ρ := ρ) fun c =>
    abs_le.2 ⟨le_max_left .., max_le (by linarith [other.nonneg]) (min_le_left ..)⟩
  have close : |(μ.ex fun ω => T (view ω) * bitSign (hidden ω)) -
      μ.ex fun ω => h #{l | b l (view ω) = 1} * bitSign (hidden ω)| ≤ 1 / M := by
    refine le_trans (μ.abs_ex_sub_le fun ω => ?_) hy
    rw [← sub_mul, abs_mul, unit, mul_one, sum_bitSign_eq, Fintype.card_fin]
    exact abs_sub_clamp_le (hT (view ω)) (((M ^ 2 : ℕ) - 2 * (#{l | b l (view ω) = 1} : ℕ)) / M ^ 2)
  have goal : (μ.ex fun ω => ν.ex fun q => bitSign (C (view ω, view' q) + (hidden ω + hidden' q))) =
      μ.ex fun ω => T (view ω) * bitSign (hidden ω) := by
    simp only [T, ← Law.ex_mul_const, ← bitSign_add]
    exact μ.ex_congr fun ω => ν.ex_congr fun q => congrArg bitSign (by ring)
  simp only [Law.ex_prod]
  rw [goal]
  linarith [abs_sub_abs_le_abs_sub (μ.ex fun ω => T (view ω) * bitSign (hidden ω))
    (μ.ex fun ω => h #{l | b l (view ω) = 1} * bitSign (hidden ω))]

/-- **Yao's XOR lemma.** -/
theorem xor (hard : UncorrelatedWith G (M ^ 2 * (s + 1) + (M ^ 2 + 2) ^ 3) θ μ view hidden) (hM : 0 < M) (hθ : θ ≤ 1)
    (N : ℕ) :
    UncorrelatedWith G s (θ ^ N + N / M) (μ.iid (Fin N)) (fun ω i => view (ω i)) fun ω => ∑ i, hidden (ω i) := by
  induction N with
  | zero =>
    intro C _
    have unit (c : F2) : |bitSign c| = 1 := by rcases bitSign_eq_or c with h | h <;> simp [h]
    exact Law.abs_ex_le_const _ fun ω => by rw [unit]; simp
  | succ N ih =>
    intro C hC
    have step := hard.xor_pair hM ih (fun p => C (Fin.cons p.1 p.2)) (hC.comp_proj (IsProj.cons IsProj.id.fst IsProj.id.snd))
    have views (ω : Ω) (rest : Fin N → Ω) :
        (fun i => view ((Fin.cons ω rest : Fin (N + 1) → Ω) i)) = Fin.cons (view ω) fun i => view (rest i) :=
      funext fun i => by cases i using Fin.cases <;> simp
    simp only [Law.iid, Law.pi_finCons, Law.ex_prod, Law.ex_bind, Law.ex_map, views, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ] at step ⊢
    have : θ * (N / M) ≤ N / M := mul_le_of_le_one_left (by positivity) hθ
    rw [pow_succ', Nat.cast_succ, add_div]
    linarith

/-- A bit that cannot be predicted looks uniform. -/
theorem indistWith (h : UncorrelatedWith G s ρ μ view hidden) :
    (μ.map fun ω => (view ω, hidden ω)) ≈[G; s, ρ / 2] (μ.map view).prod (unif F2) := fun D hD => by
  have h0 := abs_le.1 (h _ (hD.comp_proj (f := fun x => (x, 0)) (by fun_prop)))
  have h1 := abs_le.1 (h _ (hD.comp_proj (f := fun x => (x, 1)) (by fun_prop)))
  have point (x : X) (b : F2) : (if D (x, b) = 1 then 1 else 0) - ((unif F2).pr fun u => D (x, u) = 1) =
      (bitSign (D (x, 1) + b) - bitSign (D (x, 0) + b)) / 4 := by
    simp only [Law.pr_eq, ex_unif_F2, bitSign_add]
    rcases F2.eq_zero_or_one b with rfl | rfl <;> rcases F2.eq_zero_or_one (D (x, 0)) with e0 | e0 <;>
      rcases F2.eq_zero_or_one (D (x, 1)) with e1 | e1 <;> norm_num [e0, e1, bitSign_zero, bitSign_one]
  change |(μ.pr fun ω => D (view ω, hidden ω) = 1) - μ.ex fun ω => (unif F2).pr fun u => D (view ω, u) = 1| ≤ _
  rw [Law.pr_eq, ← Law.ex_sub, μ.ex_congr fun ω => point (view ω) (hidden ω), Law.ex_div_const, Law.ex_sub]
  exact abs_le.2 ⟨by linarith [h0.2, h1.1], by linarith [h0.1, h1.2]⟩

end UncorrelatedWith
end Cryptography
