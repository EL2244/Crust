import PRFDepth.Statements
import PRFDepth.LowerBounds.Generators
import Shared.Probability.Birthday
/-!
# A pseudorandom function is a generator with a very long output (Theorem 4.1)

Evaluations at many points run side by side. So they stretch the key by any polynomial factor, with no further rounds.
-/
noncomputable section
namespace PRFDepth
open Cryptography Shared Filter Function

variable {m r : ℕ → ℕ} {F : Construction m}

/-- The first bit of a nonempty string. -/
def firstBit {o : ℕ} (y : Str o) : ZMod 2 := if h : 0 < o then y ⟨0, h⟩ else 0

/-- At distinct points, the first bits of a uniform function are uniform. -/
theorem law_firstBits {X : Type} [Finite X] {o M : ℕ} (pos : 0 < o) {xs : Fin M → X} (distinct : Injective xs) :
    (law fun (O : X → Str o) i => firstBit (O (xs i))) = unif (Str M) := by
  refine (law_comp (law_restrict distinct) fun (ys : Fin M → Str o) i => firstBit (ys i)).trans ?_
  rw [law_pi_eq_pi fun _ : Fin M => firstBit (o := o), unif_pi]
  exact congrArg Law.pi (funext fun _ => (law_congr fun y => dite_eq_left pos).trans (law_apply _))

/-- The generator that outputs the first bit of `F` at each of `M` points, which its public string determines. -/
abbrev Construction.atPoints (F : Construction m) (M : ℕ → ℕ) (C : ℕ → Type) [∀ n, Finite (C n)] [∀ n, Nonempty (C n)]
    (points : ∀ n, C n → Fin (M n) → F.Domain n) : Construction m where
  Domain := C
  keyLength := F.keyLength
  outputLength := M
  eval n f key c i := firstBit (F.eval n f key (points n c i))

/-- With few rounds and enough points, this output is too long. -/
theorem Construction.HasFewRounds.atPoints_tooLong (few : F.HasFewRounds) (key : PolyBounded F.keyLength) :
    ∃ c ≠ 0, ∀ (C : ℕ → Type) [∀ n, Finite (C n)] [∀ n, Nonempty (C n)] points,
      (F.atPoints (· ^ c) C points).TooLong := by
  obtain ⟨r, w, l, σ, d, within, hw, hσ, hm, often⟩ := few
  obtain ⟨c, enough⟩ := polyBounded_iff_eventually.1 (by fun_prop : PolyBounded fun n => n ^ d * (F.keyLength n + n))
  refine ⟨c + 1, c.succ_ne_zero, fun C _ _ points => ?_⟩
  obtain ⟨H, long⟩ := exists_rough_bounds (g := F.atPoints (· ^ (c + 1)) C points) (r := r)
    (w := fun n => n ^ (c + 1) * w n) (calls := fun n => n ^ d * (n ^ (c + 1) * w n))
    (fun n key c => .parallel fun i => (within n key (points n c i)).map firstBit) (by fun_prop) hσ hm
  refine ⟨H, (often.and_eventually (enough.and (eventually_ge_atTop 1))).mono fun n ⟨few, enough, pos⟩ => long n pos ?_ ?_⟩
  · exact Nat.mul_le_mul_right _
      ((Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by have := hσ n; omega) _)).trans few)
  · exact ((Nat.mul_le_mul_right _ few).trans enough).trans (Nat.pow_le_pow_right pos c.le_succ)

/-- **Weak pseudorandom functions.** The adversary hands the points and the first bits to the distinguisher. Random points
are almost always distinct, so the samples of a uniform function are almost a uniform pair. -/
theorem weakPRF_defeats (sizes : F.HasPRFSizes) {p : ℕ → ℕ} (hp : PolyBounded p) {c : ℕ} (hc : c ≠ 0)
    (H : (F.atPoints p (fun n => Fin (p n) → F.Domain n) fun _ xs => xs).TooLong) :
    (F.weakPRFGame p).Defeats c (pseudorandomness m) := by
  classical
  refine H.defeats hc (fun _ s => (fun i => (s i).1, fun i => firstBit (s i).2)) (fun _ _ b => b) ?_
  filter_upwards [sizes.output, sizes.domain.eventually_gt (by fun_prop : PolyBounded fun n => 4 * p n ^ 2)]
    with n pos large f T accepts half
  have := Fintype.ofFinite (F.Domain n)
  have collide : ((unif (Fin (p n) → F.Domain n)).pr fun xs => ¬Injective xs) ≤ 1 / 4 := by
    refine pr_not_injective.trans ?_
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, div_le_div_iff₀ (by exact_mod_cast (by omega)) (by norm_num)]
    exact_mod_cast (by omega : p n ^ 2 * 4 ≤ 1 * Nat.card (F.Domain n))
  have ideal : ((unif (F.Domain n → Str (F.outputLength n))).ex fun O => (unif (Fin (p n) → F.Domain n)).pr fun xs =>
      T n (xs, fun i => firstBit (O (xs i))) = true) ≤
        acceptance T n + (unif (Fin (p n) → F.Domain n)).pr fun xs => ¬Injective xs := by
    rw [acceptance, pr_unif_prod, Law.pr_eq _ fun xs => ¬Injective xs, ← Law.ex_add]
    refine (Law.ex_comm ..).trans_le (Law.ex_mono _ fun xs => ?_)
    split_ifs with distinct
    · exact (pr_unif_comp (law_firstBits pos distinct) fun y => T n (xs, y) = true).trans_le (add_zero _).ge
    · exact (Law.pr_le_one ..).trans (le_add_of_nonneg_left (Law.pr_nonneg ..))
  have real (key xs) : T n (xs, fun i => firstBit (F.eval n f key (xs i))) = true := accepts n key xs
  simp only [gap, examples, Law.pr_bind, ex_law, pr_law, real, Law.pr_true, Law.ex_const]
  linarith

/-- **Ordinary pseudorandom functions.** The adversary may simply ask fixed distinct points. -/
theorem prf_defeats (sizes : F.HasPRFSizes) {p : ℕ → ℕ} (hp : PolyBounded p) {c : ℕ} (hc : c ≠ 0)
    (long : ∀ points, (F.atPoints p (fun _ => Unit) points).TooLong) :
    (F.prfGame p).Defeats c (pseudorandomness m) := by
  have (n : ℕ) : ∃ xs : Fin (p n) → F.Domain n, p n < Nat.card (F.Domain n) → Injective xs := by
    by_cases room : p n < Nat.card (F.Domain n)
    · exact ⟨_, fun _ => (Finite.equivFin _).symm.injective.comp (Fin.castLE_injective room.le)⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h room⟩
  choose xs distinct using this
  refine (long fun n _ => xs n).defeats hc (fun n x => ((), fun i => firstBit (firstAnswers (p n) x.2 i)))
    (fun n x b => (nextPoint (xs n) x.2, b)) ?_
  filter_upwards [sizes.output, sizes.domain.eventually_gt hp] with n pos large f T accepts half
  have real (key) : T n ((), fun i => firstBit (F.eval n f key (xs n i))) = true := accepts n key ()
  have ideal := pr_unif_comp (law_firstBits pos (distinct n large)) fun y => T n ((), y) = true
  have uniform : acceptance T n = _ := pr_unif_snd fun y => T n ((), y) = true
  simp only [gap, interact_fixed (xs n) fun ys : Fin (p n) → Str (F.outputLength n) => T n ((), fun i => firstBit (ys i)),
    pr_law, real, Law.pr_true, Law.ex_const]
  linarith

/-! ## What counts as few rounds -/

/-- From `O(k)` output bits, `O(log n)` rounds are few. -/
theorem Construction.HasRounds.few_of_linear (rounds : F.HasRounds r) (hm : (fun k => (m k : ℝ)) =O[atTop] fun k => (k : ℝ))
    (shallow : ¬Superlogarithmic r) : F.HasFewRounds := by
  obtain ⟨w, l, hw, -, within⟩ := rounds
  obtain ⟨σ, hσ, linear⟩ : ∃ σ, 1 ≤ σ ∧ ∀ k, 1 ≤ k → m k ≤ σ * k := by
    obtain ⟨C, pos, bound⟩ := Asymptotics.bound_of_isBigO_nat_atTop hm
    refine ⟨⌈C⌉₊, Nat.ceil_pos.2 pos, fun k hk => ?_⟩
    have : (m k : ℝ) ≤ C * k := by simpa using bound (x := k) (by positivity)
    exact_mod_cast this.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) k.cast_nonneg)
  obtain ⟨c, often⟩ := not_forall.1 (mt superlogarithmic_iff.2 shallow)
  obtain ⟨d, hd⟩ := polyBounded_iff_eventually.1
    (PolyBounded.const_pow (f := fun n => c * Nat.log 2 n) (2 * σ) c fun n => Nat.mul_le_mul_left _ (Nat.le_succ _))
  exact ⟨r, w, l, fun _ => σ, d, within, hw, fun _ => hσ, fun _ k pos _ => linear k pos,
    ((not_eventually.1 often).and_eventually hd).mono fun n h =>
      (Nat.pow_le_pow_right (by positivity) (le_of_not_ge h.1)).trans h.2⟩

/-- From polynomially many output bits, `O(1)` rounds are few. -/
theorem Construction.HasRounds.few_of_polynomial (rounds : F.HasRounds r) (hm : PolyBounded m)
    (shallow : ¬Tendsto r atTop atTop) : F.HasFewRounds := by
  obtain ⟨w, l, hw, hl, within⟩ := rounds
  obtain ⟨M, hM, mono, le⟩ := hm.exists_monotone
  obtain ⟨c, often⟩ := not_forall.1 (mt tendsto_atTop.2 shallow)
  obtain ⟨d, hd⟩ := polyBounded_iff_eventually.1 (by fun_prop : PolyBounded fun n => (2 * (M (l n) + 1)) ^ c)
  exact ⟨r, w, l, fun n => M (l n) + 1, d, within, hw, fun _ => Nat.succ_pos _,
    fun n k pos hk => (Nat.le_succ_of_le ((le k).trans (mono hk))).trans (Nat.le_mul_of_pos_right _ pos),
    ((not_eventually.1 often).and_eventually hd).mono fun n h =>
      (Nat.pow_le_pow_right (by positivity) (le_of_not_ge h.1)).trans h.2⟩

end PRFDepth
