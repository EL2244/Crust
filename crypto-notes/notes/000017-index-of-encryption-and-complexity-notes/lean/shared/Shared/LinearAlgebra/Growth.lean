import Shared.LinearAlgebra.Definitions.Growth

/-! # Closure properties of polynomial, polylogarithmic and quasipolynomial bounds

The tactic `fun_prop` proves `PolyBounded f`, `PolylogBounded f` and `QuasiPolyBounded f` from these rules. -/

open Filter

namespace Shared

variable {f g x : ℕ → ℕ}

attribute [fun_prop] PolyBounded PolylogBounded QuasiPolyBounded

/-- `f` is at most a polynomial in `x`, in a form that is convenient for products. -/
private def PolyIn (x f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ n, f n ≤ (x n + 2) ^ c

private theorem PolyIn.mono (h : PolyIn x g) (hle : ∀ n, f n ≤ g n) : PolyIn x f :=
  h.imp fun _ hc n => (hle n).trans (hc n)

private theorem PolyIn.const (c : ℕ) : PolyIn x fun _ => c :=
  ⟨c, fun _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)⟩

private theorem PolyIn.self : PolyIn x x := ⟨1, fun _ => by simp⟩

private theorem PolyIn.mul : PolyIn x f → PolyIn x g → PolyIn x fun n => f n * g n
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, fun n => pow_add (x n + 2) a b ▸ Nat.mul_le_mul (ha n) (hb n)⟩

private theorem PolyIn.add : PolyIn x f → PolyIn x g → PolyIn x fun n => f n + g n
  | ⟨a, ha⟩, ⟨b, hb⟩ => ((PolyIn.const 2).mul ⟨a + b, fun _ => le_rfl⟩).mono fun n => by
    have h1 := (ha n).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have h2 := (hb n).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    omega

private theorem PolyIn.pow (k : ℕ) : PolyIn x f → PolyIn x fun n => f n ^ k
  | ⟨a, ha⟩ => ⟨a * k, fun n => pow_mul (x n + 2) a k ▸ Nat.pow_le_pow_left (ha n) k⟩

private theorem PolyIn.of_eventually_le (h : PolyIn x g) (hle : ∀ᶠ n in atTop, f n ≤ g n) : PolyIn x f := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hle
  refine (h.add (.const (∑ i ∈ Finset.range N, f i))).mono fun n => ?_
  rcases le_or_gt N n with hn | hn
  · exact (hN n hn).trans (Nat.le_add_right ..)
  · exact (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left ..)

private theorem polyIn_iff : (∃ c : ℕ, ∀ n, f n ≤ x n ^ c + c) ↔ PolyIn x f := by
  refine ⟨fun ⟨c, hc⟩ => ((PolyIn.self.pow c).add (.const c)).mono hc, fun ⟨c, hc⟩ => ?_⟩
  refine ⟨2 * c + 3 ^ c, fun n => (hc n).trans ?_⟩
  rcases le_or_gt (x n) 1 with h | h
  · exact (Nat.pow_le_pow_left (by omega : x n + 2 ≤ 3) c).trans ((Nat.le_add_left ..).trans (Nat.le_add_left ..))
  · calc (x n + 2) ^ c ≤ (x n ^ 2) ^ c := Nat.pow_le_pow_left (by nlinarith) c
      _ ≤ x n ^ (2 * c + 3 ^ c) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)
      _ ≤ _ := Nat.le_add_right ..

private theorem poly_iff : PolyBounded f ↔ PolyIn (fun n => n) f := polyIn_iff

private theorem polylog_iff : PolylogBounded f ↔ PolyIn (Nat.log 2) f := polyIn_iff

private theorem clog_le_log_succ (b n : ℕ) : Nat.clog b n ≤ Nat.log b n + 1 := by
  rcases le_or_gt b 1 with hb | hb
  · simp [Nat.clog_of_left_le_one hb]
  · exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self hb n).le

theorem polyBounded_iff_le_pow : PolyBounded f ↔ ∃ c : ℕ, ∀ n, f n ≤ (n + 2) ^ c := poly_iff

theorem polylogBounded_iff_le_pow : PolylogBounded f ↔ ∃ c : ℕ, ∀ n, f n ≤ (Nat.log 2 n + 2) ^ c := polylog_iff

theorem quasiPolyBounded_iff : QuasiPolyBounded f ↔ ∃ e, PolylogBounded e ∧ ∀ n, f n ≤ 2 ^ e n :=
  ⟨fun ⟨c, hc⟩ => ⟨_, ⟨c, fun _ => le_rfl⟩, hc⟩,
    fun ⟨_, ⟨c, hc⟩, h⟩ => ⟨c, fun n => (h n).trans (Nat.pow_le_pow_right two_pos (hc n))⟩⟩

/-! ## Polynomial bounds -/

namespace PolyBounded

theorem of_eventually_le (hg : PolyBounded g) (h : ∀ᶠ n in atTop, f n ≤ g n) : PolyBounded f :=
  poly_iff.2 ((poly_iff.1 hg).of_eventually_le h)

@[fun_prop] theorem const (c : ℕ) : PolyBounded fun _ => c := poly_iff.2 (.const c)

@[fun_prop] theorem add (hf : PolyBounded f) (hg : PolyBounded g) : PolyBounded fun n => f n + g n :=
  poly_iff.2 ((poly_iff.1 hf).add (poly_iff.1 hg))

@[fun_prop] theorem mul (hf : PolyBounded f) (hg : PolyBounded g) : PolyBounded fun n => f n * g n :=
  poly_iff.2 ((poly_iff.1 hf).mul (poly_iff.1 hg))

@[fun_prop] theorem pow (hf : PolyBounded f) (k : ℕ) : PolyBounded fun n => f n ^ k :=
  poly_iff.2 ((poly_iff.1 hf).pow k)

theorem mono (hg : PolyBounded g) (h : ∀ n, f n ≤ g n) : PolyBounded f := hg.of_eventually_le (.of_forall h)

@[fun_prop] theorem succ (hf : PolyBounded f) : PolyBounded fun n => (f n).succ := hf.add (const 1)

@[fun_prop] theorem sub (hf : PolyBounded f) : PolyBounded fun n => f n - g n := hf.mono fun _ => Nat.sub_le ..

@[fun_prop] theorem div (hf : PolyBounded f) : PolyBounded fun n => f n / g n := hf.mono fun _ => Nat.div_le_self ..

@[fun_prop] theorem mod (hf : PolyBounded f) : PolyBounded fun n => f n % g n := hf.mono fun _ => Nat.mod_le ..

@[fun_prop] theorem sqrt (hf : PolyBounded f) : PolyBounded fun n => (f n).sqrt := hf.mono fun _ => Nat.sqrt_le_self _

@[fun_prop] protected theorem max (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded fun n => max (f n) (g n) := (hf.add hg).mono fun _ => by omega

@[fun_prop] theorem min_left (hf : PolyBounded f) : PolyBounded fun n => min (f n) (g n) :=
  hf.mono fun _ => min_le_left ..

@[fun_prop] theorem min_right (hg : PolyBounded g) : PolyBounded fun n => min (f n) (g n) :=
  hg.mono fun _ => min_le_right ..

@[fun_prop] protected theorem id : PolyBounded fun n => n := poly_iff.2 .self

@[fun_prop] theorem comp (hf : PolyBounded f) (hg : PolyBounded g) : PolyBounded fun n => f (g n) :=
  let ⟨c, hc⟩ := hf
  ((hg.pow c).add (const c)).mono fun n => hc (g n)

@[fun_prop] theorem log (hf : PolyBounded f) (b : ℕ) : PolyBounded fun n => Nat.log b (f n) :=
  hf.mono fun _ => Nat.log_le_self ..

@[fun_prop] theorem log2 (hf : PolyBounded f) : PolyBounded fun n => (f n).log2 := hf.mono fun _ => Nat.log2_le_self _

@[fun_prop] theorem clog (hf : PolyBounded f) (b : ℕ) : PolyBounded fun n => Nat.clog b (f n) :=
  (hf.log b).succ.mono fun _ => clog_le_log_succ ..

@[fun_prop] theorem choose_const (hf : PolyBounded f) (k : ℕ) : PolyBounded fun n => (f n).choose k :=
  (hf.pow k).mono fun _ => Nat.choose_le_pow ..

/-- `b ^ O(log n)` is polynomial. -/
theorem const_pow (b c : ℕ) (h : ∀ n, f n ≤ c * (Nat.log 2 n + 1)) : PolyBounded fun n => b ^ f n := by
  refine ((PolyBounded.id.succ.mul (const 2)).pow (b * c)).mono fun n => ?_
  calc b ^ f n ≤ (2 ^ b) ^ f n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ ≤ (2 ^ b) ^ (c * (Nat.log 2 n + 1)) := Nat.pow_le_pow_right (Nat.two_pow_pos b) (h n)
    _ = (2 ^ Nat.log 2 n * 2) ^ (b * c) := by rw [← pow_succ, ← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_right 2 (Nat.pow_log_le_add_one 2 n)) _

theorem exists_monotone : PolyBounded f → ∃ g, PolyBounded g ∧ Monotone g ∧ ∀ n, f n ≤ g n
  | ⟨c, hc⟩ => ⟨_, ⟨c, fun _ => le_rfl⟩, fun _ _ h => Nat.add_le_add_right (Nat.pow_le_pow_left h c) c, hc⟩

theorem exists_le_pow (hf : PolyBounded f) : ∃ c : ℕ, ∀ n, 2 ≤ n → f n ≤ n ^ c :=
  let ⟨c, hc⟩ := polyBounded_iff_le_pow.1 hf
  ⟨2 * c, fun n hn => (hc n).trans (pow_mul n 2 c ▸ Nat.pow_le_pow_left (by nlinarith) c)⟩

end PolyBounded

theorem polyBounded_iff_eventually : PolyBounded f ↔ ∃ c : ℕ, ∀ᶠ n in atTop, f n ≤ n ^ c :=
  ⟨fun h => h.exists_le_pow.imp fun _ hc => eventually_atTop.2 ⟨2, hc⟩,
    fun ⟨c, hc⟩ => (PolyBounded.id.pow c).of_eventually_le hc⟩

theorem polyBounded_iff_le_mul_pow : PolyBounded f ↔ ∃ a d : ℕ, ∀ n, f n ≤ a * (n + 1) ^ d := by
  refine ⟨fun h => ?_, fun ⟨a, d, h⟩ => ((PolyBounded.const a).mul (PolyBounded.id.succ.pow d)).mono h⟩
  obtain ⟨c, hc⟩ := polyBounded_iff_le_pow.1 h
  exact ⟨2 ^ c, c, fun n => (hc n).trans (mul_pow 2 (n + 1) c ▸ Nat.pow_le_pow_left (by omega) c)⟩

theorem Superpolynomial.eventually_gt (hg : Superpolynomial g) (hf : PolyBounded f) : ∀ᶠ n in atTop, f n < g n :=
  let ⟨c, hc⟩ := polyBounded_iff_eventually.1 hf.succ
  (hc.and (hg c)).mono fun _ h => h.1.trans h.2

theorem Superpolynomial.not_polyBounded (hf : Superpolynomial f) : ¬PolyBounded f := fun h =>
  let ⟨_, hn⟩ := (hf.eventually_gt h).exists
  hn.false

/-! ## Polylogarithmic bounds -/

namespace PolylogBounded

theorem of_eventually_le (hg : PolylogBounded g) (h : ∀ᶠ n in atTop, f n ≤ g n) : PolylogBounded f :=
  polylog_iff.2 ((polylog_iff.1 hg).of_eventually_le h)

@[fun_prop] theorem const (c : ℕ) : PolylogBounded fun _ => c := polylog_iff.2 (.const c)

@[fun_prop] theorem add (hf : PolylogBounded f) (hg : PolylogBounded g) : PolylogBounded fun n => f n + g n :=
  polylog_iff.2 ((polylog_iff.1 hf).add (polylog_iff.1 hg))

@[fun_prop] theorem mul (hf : PolylogBounded f) (hg : PolylogBounded g) : PolylogBounded fun n => f n * g n :=
  polylog_iff.2 ((polylog_iff.1 hf).mul (polylog_iff.1 hg))

@[fun_prop] theorem pow (hf : PolylogBounded f) (k : ℕ) : PolylogBounded fun n => f n ^ k :=
  polylog_iff.2 ((polylog_iff.1 hf).pow k)

theorem mono (hg : PolylogBounded g) (h : ∀ n, f n ≤ g n) : PolylogBounded f := hg.of_eventually_le (.of_forall h)

@[fun_prop] theorem succ (hf : PolylogBounded f) : PolylogBounded fun n => (f n).succ := hf.add (const 1)

@[fun_prop] theorem sub (hf : PolylogBounded f) : PolylogBounded fun n => f n - g n := hf.mono fun _ => Nat.sub_le ..

@[fun_prop] theorem div (hf : PolylogBounded f) : PolylogBounded fun n => f n / g n := hf.mono fun _ => Nat.div_le_self ..

@[fun_prop] theorem mod (hf : PolylogBounded f) : PolylogBounded fun n => f n % g n := hf.mono fun _ => Nat.mod_le ..

@[fun_prop] theorem sqrt (hf : PolylogBounded f) : PolylogBounded fun n => (f n).sqrt := hf.mono fun _ => Nat.sqrt_le_self _

@[fun_prop] protected theorem max (hf : PolylogBounded f) (hg : PolylogBounded g) :
    PolylogBounded fun n => max (f n) (g n) := (hf.add hg).mono fun _ => by omega

@[fun_prop] theorem min_left (hf : PolylogBounded f) : PolylogBounded fun n => min (f n) (g n) :=
  hf.mono fun _ => min_le_left ..

@[fun_prop] theorem min_right (hg : PolylogBounded g) : PolylogBounded fun n => min (f n) (g n) :=
  hg.mono fun _ => min_le_right ..

theorem polyBounded : PolylogBounded f → PolyBounded f
  | ⟨c, hc⟩ => (((PolyBounded.id.log 2).pow c).add (.const c)).mono hc

end PolylogBounded

theorem PolyBounded.comp_polylog (hf : PolyBounded f) (hg : PolylogBounded g) : PolylogBounded fun n => f (g n) :=
  let ⟨c, hc⟩ := hf
  ((hg.pow c).add (.const c)).mono fun n => hc (g n)

/-! ## Quasipolynomial bounds -/

namespace QuasiPolyBounded

theorem of_eventually_le (hg : QuasiPolyBounded g) (h : ∀ᶠ n in atTop, f n ≤ g n) : QuasiPolyBounded f :=
  let ⟨_, he, hle⟩ := quasiPolyBounded_iff.1 hg
  quasiPolyBounded_iff.2 ⟨fun n => Nat.clog 2 (f n),
    he.of_eventually_le (h.mono fun n hn => Nat.clog_le_of_le_pow (hn.trans (hle n))), fun _ => Nat.le_pow_clog one_lt_two _⟩

@[fun_prop] theorem const (c : ℕ) : QuasiPolyBounded fun _ => c :=
  quasiPolyBounded_iff.2 ⟨_, .const c, fun _ => Nat.lt_two_pow_self.le⟩

@[fun_prop] protected theorem id : QuasiPolyBounded fun n => n :=
  ⟨1, fun n => by simpa using (Nat.lt_pow_succ_log_self one_lt_two n).le⟩

@[fun_prop] theorem mul (hf : QuasiPolyBounded f) (hg : QuasiPolyBounded g) : QuasiPolyBounded fun n => f n * g n :=
  let ⟨_, ha, h₁⟩ := quasiPolyBounded_iff.1 hf
  let ⟨_, hb, h₂⟩ := quasiPolyBounded_iff.1 hg
  quasiPolyBounded_iff.2 ⟨_, ha.add hb, fun n => (Nat.mul_le_mul (h₁ n) (h₂ n)).trans (pow_add ..).ge⟩

@[fun_prop] theorem add (hf : QuasiPolyBounded f) (hg : QuasiPolyBounded g) : QuasiPolyBounded fun n => f n + g n := by
  obtain ⟨a, ha, h₁⟩ := quasiPolyBounded_iff.1 hf
  obtain ⟨b, hb, h₂⟩ := quasiPolyBounded_iff.1 hg
  refine quasiPolyBounded_iff.2 ⟨_, (ha.add hb).add (.const 1), fun n => ?_⟩
  have := (h₁ n).trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right (a n) (b n)))
  have := (h₂ n).trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left (b n) (a n)))
  omega

@[fun_prop] theorem pow (hf : QuasiPolyBounded f) (hg : PolylogBounded g) : QuasiPolyBounded fun n => f n ^ g n :=
  let ⟨_, ha, h⟩ := quasiPolyBounded_iff.1 hf
  quasiPolyBounded_iff.2 ⟨_, ha.mul hg, fun n => (Nat.pow_le_pow_left (h n) _).trans (pow_mul ..).ge⟩

theorem mono (hg : QuasiPolyBounded g) (h : ∀ n, f n ≤ g n) : QuasiPolyBounded f := hg.of_eventually_le (.of_forall h)

@[fun_prop] theorem succ (hf : QuasiPolyBounded f) : QuasiPolyBounded fun n => (f n).succ := hf.add (const 1)

@[fun_prop] theorem sub (hf : QuasiPolyBounded f) : QuasiPolyBounded fun n => f n - g n := hf.mono fun _ => Nat.sub_le ..

@[fun_prop] theorem div (hf : QuasiPolyBounded f) : QuasiPolyBounded fun n => f n / g n := hf.mono fun _ => Nat.div_le_self ..

@[fun_prop] theorem mod (hf : QuasiPolyBounded f) : QuasiPolyBounded fun n => f n % g n := hf.mono fun _ => Nat.mod_le ..

@[fun_prop] theorem sqrt (hf : QuasiPolyBounded f) : QuasiPolyBounded fun n => (f n).sqrt := hf.mono fun _ => Nat.sqrt_le_self _

@[fun_prop] protected theorem max (hf : QuasiPolyBounded f) (hg : QuasiPolyBounded g) :
    QuasiPolyBounded fun n => max (f n) (g n) := (hf.add hg).mono fun _ => by omega

@[fun_prop] theorem min_left (hf : QuasiPolyBounded f) : QuasiPolyBounded fun n => min (f n) (g n) :=
  hf.mono fun _ => min_le_left ..

@[fun_prop] theorem min_right (hg : QuasiPolyBounded g) : QuasiPolyBounded fun n => min (f n) (g n) :=
  hg.mono fun _ => min_le_right ..

end QuasiPolyBounded

theorem PolyBounded.comp_quasiPoly (hf : PolyBounded f) (hg : QuasiPolyBounded g) : QuasiPolyBounded fun n => f (g n) :=
  let ⟨c, hc⟩ := hf
  ((hg.pow (.const c)).add (.const c)).mono fun n => hc (g n)

@[fun_prop] theorem PolyBounded.quasiPolyBounded (hf : PolyBounded f) : QuasiPolyBounded f := hf.comp_quasiPoly .id

@[fun_prop] theorem PolylogBounded.log (hf : QuasiPolyBounded f) (b : ℕ) : PolylogBounded fun n => Nat.log b (f n) := by
  obtain ⟨e, he, h⟩ := quasiPolyBounded_iff.1 hf
  refine he.mono fun n => ?_
  rcases le_or_gt b 1 with hb | hb
  · simp [Nat.log_of_left_le_one hb]
  · exact (Nat.log_mono_right ((h n).trans (Nat.pow_le_pow_left hb _))).trans (Nat.log_pow hb _).le

@[fun_prop] theorem PolylogBounded.log2 (hf : QuasiPolyBounded f) : PolylogBounded fun n => (f n).log2 :=
  (log hf 2).mono fun _ => Nat.log2_eq_log_two.le

@[fun_prop] theorem PolylogBounded.clog (hf : QuasiPolyBounded f) (b : ℕ) : PolylogBounded fun n => Nat.clog b (f n) :=
  (log hf b).succ.mono fun _ => clog_le_log_succ ..

@[fun_prop] theorem QuasiPolyBounded.comp (hf : QuasiPolyBounded f) (hg : QuasiPolyBounded g) :
    QuasiPolyBounded fun n => f (g n) :=
  let ⟨c, hc⟩ := hf
  quasiPolyBounded_iff.2 ⟨_, ((PolylogBounded.log hg 2).pow c).add (.const c), fun n => hc (g n)⟩

example (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded fun n => f (g n + 3 * n) ^ 2 * Nat.log 2 n / g n + max n (g n).sqrt - 2 ^ n := by fun_prop

example (hf : PolyBounded f) : QuasiPolyBounded fun n => f n ^ (Nat.log 2 (n + 1) ^ 3) + n := by fun_prop

end Shared
