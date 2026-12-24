import LossyFunctions.Construction
import LossyFunctions.Hybrids.Tactic
import Shared.Cryptography.Levels
import Shared.Cryptography.Efficient

/-!
# From scales to ordinary statements, and back
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

/-- `n ^ Ω(1) ≤ r n ≤ n`. -/
def IsRoot (r : ℕ → ℕ) : Prop := ∃ e : ℕ, ∀ᶠ n in atTop, r n ≤ n ∧ n ≤ r n ^ e

section
variable [Regime]

/-- The attacker's size is a polynomial in `u`, which is fixed before `u` grows. -/
def Scale.BoundsAttacker (u : Scale) : Prop :=
  ∀ R : ℕ → ℕ → Prop, (∀ c, ∀ᶠ m in atTop, R c m) → ∀* i, ∃ c, T i ≤ u i ^ c ∧ R c (u i)

/-- The lengths in the proof: `u` of an instance of the hard problem, `r` of what a lossy key keeps, `n` of an input,
`k` of the key of a permutation, and `size` of a program. -/
structure Setting (u r n k size : Scale) : Prop where
  polynomial : u.BoundsAttacker
  ur : u ≪ r
  rn : r ≤ n
  nk : n ≪ k
  fits : k ≪ size

/-- Subexponential security, in the language of scales. -/
theorem of_subexponentially {P : ℕ → ℕ → ℝ → Prop} (h : Subexponentially P) (hP : Monotonic P) {s t : Scale} (st : s ≪ t)
    {k f : Index → ℕ} (long : ∀* i, t i ≤ k i) (hf : Exp s f) : ∀* i, P (k i) (f i) (1 / (f i + 1)) := by
  obtain ⟨q, hq⟩ := (subexponentially_iff hP).1 h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hq
  obtain ⟨p, hp, bound⟩ := hf.add (.const 1)
  filter_upwards [long, bound, (hp.pow q).le st, (Poly.const N).le st] with i long bound root large
  exact hP (hN (k i) (large.trans long) (p i) (root.trans long)) (by omega)
    (by simpa using one_div_natCast_le (f i).succ_pos bound)

end

theorem eventually_pow_le_two_pow (c : ℕ) : ∀ᶠ n in atTop, n ^ c ≤ 2 ^ n := by
  filter_upwards [(isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) c one_lt_two).eventuallyLE] with n h
  exact_mod_cast (by simpa using h : (n : ℝ) ^ c ≤ 2 ^ n)

/-- A choice of all the lengths. -/
structure Lengths where
  (u r n k size T : ℕ)

/-- The lengths increase, by a `d`th power wherever a `Setting` has `≪`, and all are below the `c`th power of the
first. -/
def Lengths.Spread (i : Lengths) (d c : ℕ) : Prop :=
  i.u ^ d ≤ i.r ∧ i.r ≤ i.n ∧ i.n ^ d ≤ i.k ∧ i.k ^ d ≤ i.size ∧ i.size ≤ i.T ∧ i.T ≤ i.u ^ c

/-- The order of the quantifiers in the paper: for large enough keys, for every attacker, and for all large lengths. -/
def Lengths.large : Filter Lengths where
  sets := {S | ∀ᶠ d in atTop, ∀ c, ∀ᶠ u in atTop, ∀ i : Lengths, i.u = u → i.Spread d c → i ∈ S}
  univ_sets := Eventually.of_forall fun _ _ => .of_forall fun _ _ _ _ => trivial
  sets_of_superset h le := Eventually.mono h fun _ h c => (h c).mono fun _ h i e spread => le (h i e spread)
  inter_sets h h' := (Eventually.and h h').mono fun _ h c =>
    ((h.1 c).and (h.2 c)).mono fun _ h i e spread => ⟨h.1 i e spread, h.2 i e spread⟩

theorem Lengths.eventually_iff {P : Lengths → Prop} :
    (∀ᶠ i in Lengths.large, P i) ↔ ∀ᶠ d in atTop, ∀ c, ∀ᶠ u in atTop, ∀ i : Lengths, i.u = u → i.Spread d c → P i := Iff.rfl

/-- If a claim failed infinitely often, its failures would form a setting. -/
theorem Lengths.eventually_of_settings (Q : (r n k size T : ℕ) → Prop)
    (h : ∀ [Regime] (u r n k size : Scale), Setting u r n k size → ∀* i, Q (r i) (n i) (k i) (size i) (Regime.T i)) :
    ∀ᶠ i in Lengths.large, Q i.r i.n i.k i.size i.T := by
  have bounded (R : ℕ → ℕ → Prop) (hR : ∀ c, ∀ᶠ m in atTop, R c m) : ∀ᶠ i in Lengths.large, ∃ c, i.T ≤ i.u ^ c ∧ R c i.u :=
    eventually_iff.2 (.of_forall fun _ c => (hR c).mono fun _ h i e spread => ⟨c, spread.2.2.2.2.2, e ▸ h⟩)
  have spread (e : ℕ) : ∀ᶠ i in Lengths.large,
      2 ≤ i.u ∧ i.u ^ e ≤ i.r ∧ i.r ≤ i.n ∧ i.n ^ e ≤ i.k ∧ i.k ^ e ≤ i.size ∧ i.size ≤ i.T := by
    refine eventually_iff.2 ((eventually_gt_atTop e).mono fun d lt c => (eventually_ge_atTop 2).mono ?_)
    rintro _ two i rfl ⟨h1, h2, h3, h4, h5, -⟩
    have self (x : ℕ) : x ≤ x ^ d := Nat.le_self_pow (by omega) x
    have up (x : ℕ) (pos : 0 < x) : x ^ e ≤ x ^ d := Nat.pow_le_pow_right pos lt.le
    have := self i.u; have := self i.n; have := up i.u; have := up i.n; have := up i.k
    omega
  have order : ∀ᶠ i in Lengths.large, i.T ≤ 2 ^ i.u ∧ 2 ≤ i.u ∧ i.u ≤ i.r ∧ i.r ≤ i.n ∧ i.n ≤ i.k ∧ i.k ≤ i.size ∧ i.size ≤ i.T :=
    ((bounded _ eventually_pow_le_two_pow).mono fun _ ⟨_, h⟩ => h.1.trans h.2).and (by simpa only [pow_one] using spread 1)
  by_contra fails
  have := notMem_iff_inf_principal_compl.1 fails
  obtain ⟨l, le⟩ := Ultrafilter.exists_le (Lengths.large ⊓ 𝓟 {i : Lengths | Q i.r i.n i.k i.size i.T}ᶜ)
  have pass {P : Lengths → Prop} (h : ∀ᶠ i in Lengths.large, P i) : ∀ᶠ i : Lengths in l, P i := h.filter_mono (le.trans inf_le_left)
  let _ : Regime := ⟨Lengths, l, Lengths.T, (pass order).mono (by omega)⟩
  let u : Scale := ⟨Lengths.u, (pass order).mono fun _ h => h.2.1,
    (pass order).mono fun i h => show Lengths.u i ≤ Lengths.T i by omega, (pass order).mono fun _ h => h.1⟩
  let scale (f : Lengths → ℕ) (h : ∀ᶠ i : Lengths in l, i.u ≤ f i ∧ f i ≤ i.T) : Scale := .between u ⊤ f h
  have holds : ∀ᶠ i : Lengths in l, Q i.r i.n i.k i.size i.T := h u (scale Lengths.r ((pass order).mono (by omega)))
    (scale Lengths.n ((pass order).mono (by omega))) (scale Lengths.k ((pass order).mono (by omega)))
    (scale Lengths.size ((pass order).mono (by omega)))
    ⟨fun R hR => pass (bounded R hR), fun e => (pass (spread e)).mono fun _ h => h.2.1, (pass (spread 1)).mono fun _ h => h.2.2.1,
      fun e => (pass (spread e)).mono fun _ h => h.2.2.2.1, fun e => (pass (spread e)).mono fun _ h => h.2.2.2.2.1⟩
  obtain ⟨i, yes, no⟩ := (holds.and (le_principal_iff.1 (le.trans inf_le_right))).exists
  exact no yes

theorem Sizes.Exceed.mono {S : Sizes} {d d' : ℕ} (h : S.Exceed d') (le : d ≤ d') : S.Exceed d := fun n =>
  ⟨(Nat.pow_le_pow_right (by omega) le).trans (h n).1,
    (Nat.pow_le_pow_right ((Nat.pow_pos (by omega)).trans_le (h n).1) le).trans (h n).2⟩

/-- What holds in every setting holds for all large enough sizes, against every attacker of polynomial size. -/
theorem polynomially_of_settings (Q : (r n k size T : ℕ) → ℝ → Prop)
    (mono : ∀ r k size : ℕ → ℕ, Monotonic fun n => Q (r n) n (k n) (size n))
    (h : ∀ [Regime] (u r n k size : Scale), Setting u r n k size → ∀* i, Q (r i) (n i) (k i) (size i) (T i) (1 / T i)) :
    ∀ᶠ d in atTop, ∀ S : Sizes, S.Exceed d → ∀ r, IsRoot r → Polynomially fun n => Q (r n) n (S.k n) (S.size n) := by
  filter_upwards [Lengths.eventually_iff.1 (Lengths.eventually_of_settings (fun r n k size T => Q r n k size T (1 / T)) h),
    eventually_gt_atTop 0] with d holds pos S exceeds r ⟨e, root⟩ c
  obtain ⟨a, bound⟩ := Shared.polyBounded_iff_eventually.1 (polyBounded_of_pbound S.size_polyTime.ptime.pbound)
  obtain ⟨N, holds⟩ := eventually_atTop.1 (holds (2 * d * e * (a + c)))
  refine AtSize.of_le (T := (· ^ (a + c))) ?_ (mono r S.k S.size)
    ((eventually_gt_atTop 0).mono fun n h => ⟨Nat.pow_pos h, Nat.pow_le_pow_right h (by omega)⟩)
  filter_upwards [root, bound, eventually_gt_atTop (((N + 2) ^ d) ^ e)] with n root bound large
  -- The size of an instance is the `d`th root of `r n`.
  have below := Nat.pow_nthRoot_le (n := d) (a := r n) (.inl pos.ne')
  have above := Nat.lt_pow_nthRoot_add_one pos.ne' (r n)
  have long : N + 2 ≤ Nat.nthRoot d (r n) :=
    (Nat.le_nthRoot_iff pos.ne').2 (not_lt.1 fun lt => absurd (root.2.trans (Nat.pow_le_pow_left lt.le e)) (not_le.2 large))
  generalize Nat.nthRoot d (r n) = u at *
  refine holds u (by omega) ⟨u, r n, n, S.k n, S.size n, n ^ (a + c)⟩ rfl ⟨below, root.1,
    (Nat.pow_le_pow_left (Nat.le_add_right n 2) d).trans (exceeds n).1, (exceeds n).2,
    bound.trans (Nat.pow_le_pow_right (by omega) (by omega)), ?_⟩
  have : u + 1 ≤ u ^ 2 := lt_self_pow₀ (show 1 < u by omega) one_lt_two
  show n ^ (a + c) ≤ u ^ (2 * d * e * (a + c))
  rw [pow_mul, pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (root.2.trans (Nat.pow_le_pow_left (above.le.trans (Nat.pow_le_pow_left this d)) e)) _

end LossyFunctions
