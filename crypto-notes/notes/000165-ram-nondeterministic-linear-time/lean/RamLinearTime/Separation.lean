import RamLinearTime.Speedup
import RamLinearTime.Separation.Padding
import Shared.Complexity.WordRAM.Hierarchy

/-!
# The separation (Section 7)

Suppose that every language in `NTIME(n)` is easy. Take a computation of `t = Θ(n²)` steps, speed it up with two quantifiers, and remove
them one after the other. With `s = √(log* n)`, the running time changes as follows.

    t   —speed up→   t / s²   —remove ∀ u→   t / s   —remove ∃ y→   o(t)

This contradicts the time hierarchy theorem (Lemma 7.1), which the shared library proves.
-/

namespace RamLinearTime

open Complexity.WordRAM Filter

/-- `f(n)` is computed from `n` in time `O(n)`. -/
def Constructible (f : ℕ → ℕ) : Prop :=
  ∀ {α : Type} {input : α → List ℕ} {T : α → ℕ} (n : α → ℕ), Computed input T n → (∀ a, n a ≤ T a) → Computed input T fun a => f (n a)

theorem Constructible.le_pow {f : ℕ → ℕ} (h : Constructible f) : ∃ k, ∀ x : Input, f x.length ≤ (x.length + 2) ^ k := by
  simpa only [Input.scale_eq] using (h Input.length (listed_input Input.entries _).length fun _ => le_rfl).le_pow

/-- The certificate `y` passes every test of the verifier `V`, within `time` steps. -/
def Convinces (V : Machine) (time : ℕ) (x : Input) (t : ℕ) (y : List ℕ) : Prop :=
  ∀ u < 2 ^ V.wordLength x.entries, V.program.Outputs (V.wordLength x.entries) ([x.length, t] ++ x.entries ++ y ++ [u]) [] [1] time

section
variable (easy : ∀ L ∈ NTIME fun n => n, EventuallyEasy L)
include easy

/-- **Removing `∀ u`.** Whether a certificate `y` of `m` words passes every test of `V` is decided in time `o(T √(log* T))`,
where `T = m + n`. -/
theorem remove_forall (V : Machine) (K : ℕ) {t m : ℕ → ℕ} (ht : Constructible t) (hm : Constructible m) : ∃ F, Small F ∧
    Decided (fun a : Σ x : Input, strings (2 ^ V.wordLength x.entries) (m x.length) => join a.1.entries a.2)
      (fun a => F (m a.1.length + a.1.length)) fun a => Convinces V (K * m a.1.length) a.1 (t a.1.length) a.2 := by
  let α := Σ x : Input, strings (2 ^ V.wordLength x.entries) (m x.length)
  let z (a : α) := join a.1.entries a.2
  let T (a : α) := m a.1.length + a.1.length
  let R (a : α) := 2 ^ V.wordLength a.1.entries
  let query (a : α) (u : List ℕ) := [a.1.length, t a.1.length] ++ a.1.entries ++ a.2.1 ++ u
  let Fails (a : α) (u : List ℕ) := ¬ result V.program (V.wordLength a.1.entries) (query a u) (K * m a.1.length) = 1 + 1
  -- A failing test can be checked in linear time.
  have check : Decided (fun b : Σ a, strings (R a) 1 => join (z b.1) b.2) (fun b => T b.1) fun b => Fails b.1 b.2 := by
    obtain ⟨hz, hu⟩ := (listed_input (fun b : Σ a, strings (R a) 1 => join (z b.1) b.2) fun b => T b.1).unjoin
    obtain ⟨hx, hy⟩ := hz.unjoin
    let n (b : Σ a, strings (R a) 1) := b.1.1.length
    replace ht := ht n hx.length fun _ => Nat.le_add_left ..
    replace hm := hm n hx.length fun _ => Nat.le_add_left ..
    exact ((computed_result V.program (z := fun b => query b.1 b.2) (τ := fun b => K * m b.1.1.length)
      (Computed.words (x := fun b : Σ a, strings (R a) 1 => b.1.1) hx.length V) (by dsimp only [query]; const_time) (by const_time)
      ⟨K, fun _ => Nat.mul_le_mul_left K (by dsimp only [T]; omega)⟩).eq (ConstTime.const _ _)).not
  have hn : Computed z T (·.1.length) := (listed_input z T).unjoin.1.length
  have short : (polynomial T).Num fun a => scale (z a) := by
    have hn : (polynomial T).Num fun a => a.1.length := polynomial_of_le T (fun _ => Nat.le_add_left ..) (polynomial_self T)
    have hm : (polynomial T).Num fun a => m a.1.length := polynomial_of_le T (fun _ => Nat.le_add_right ..) (polynomial_self T)
    have words := polynomial_words hn V
    exact polynomial_scale_cons hn (polynomial_scale_append (hn.congr fun a => a.1.scale_eq)
      (polynomial_of_le _ fun a => scale_le_of_mem_strings a.2.2))
  have search : Search z R (fun _ => 1) T Fails :=
    { range := hn.words V, length := ConstTime.const _ 1, time := (hm _ hn fun _ => Nat.le_add_left ..).add hn
      range_pos := fun _ => Nat.two_pow_pos _, few := ⟨2, fun a => by simp [z, T, join, a.2.2.1, Input.length]; omega⟩, short, check }
  obtain ⟨F, small, decided⟩ := search.remove_quantifier easy
  refine ⟨F, small, decided.not.congr fun ⟨⟨x, y⟩, _⟩ => ?_⟩
  simp only [Fails, result_eq_succ, not_exists, not_and, not_not, forall_mem_strings_one]
  rfl

/-- **Removing `∃ y`.** If certificates of `m ≤ T` words are checked in time `O(T)`, whether a good one exists is decided in
time `o(T √(log* T))`. -/
theorem remove_exists (V : Machine) {m T : ℕ → ℕ} (hm : Constructible m) (hT : Constructible T) (le : ∀ n, m n + n ≤ T n)
    (Good : Input → List ℕ → Prop)
    (check : Decided (fun a : Σ x : Input, strings (2 ^ V.wordLength x.entries) (m x.length) => join a.1.entries a.2)
      (fun a => T a.1.length) fun a => Good a.1 a.2) : ∃ F, Small F ∧
    Decided Input.entries (fun x => F (T x.length)) fun x => ∃ y ∈ strings (2 ^ V.wordLength x.entries) (m x.length), Good x y := by
  have hn : Computed Input.entries (fun x => T x.length) Input.length := (listed_input ..).length
  have time (x : Input) : x.length ≤ T x.length := (Nat.le_add_left ..).trans (le _)
  exact Search.remove_quantifier (P := Good) (easy := easy)
    { range := hn.words V, length := hm _ hn time, time := hT _ hn time, range_pos := fun _ => Nat.two_pow_pos _
      few := .of_le fun x => (add_comm ..).trans_le (le x.length)
      short := polynomial_of_le _ (fun x => x.scale_eq.trans_le (time x)) (polynomial_self _), check }

/-- If every language in `NTIME(n)` is easy, then the outcome of `O(n²)` steps is found in `o(n²)` steps. -/
theorem subquadratic (U : Machine) (K₀ : ℕ) : ∃ T : ℕ → ℕ, (∀ C, ∃ B, ∀ x : Input, C * T x.length ≤ x.length ^ 2 + B) ∧
    Decided Input.entries (fun x => T x.length) fun x => U.Outputs x.entries [1] ((K₀ + 1) * x.length ^ 2) := by
  let t (n : ℕ) := (K₀ + 1) * n ^ 2
  have ht : Constructible t := fun _ _ _ => by dsimp only [t]; const_time
  have lower (n : ℕ) : n ≤ t n := (Nat.le_self_pow two_ne_zero n).trans (Nat.le_mul_of_pos_left _ K₀.succ_pos)
  obtain ⟨d, upper⟩ := exists_lt_pow (n := Input.length) Input.two_le _ ht.le_pow
  -- Step 1: the speedup, with certificates of `m₁ = O(t / s²)` words.
  obtain ⟨V, C₁, K, certifies⟩ := speedup U d
  let s (n : ℕ) := (logStar n).sqrt
  let m₁ (n : ℕ) := certificateLength C₁ (t n)
  let m₂ (n : ℕ) := (m₁ n + n) * (s n + 1)
  have hm₁ : Constructible m₁ := fun n hn time => by
    replace ht := ht n hn time
    have star := ht.logStar
    simp only [m₁, certificateLength_eq]
    const_time
  have hm₂ : Constructible m₂ := fun n hn time => ((hm₁ n hn time).add hn).mul ((hn.logStar.sqrt ⟨1, fun a => by
    have := ((Nat.sqrt_le_self _).trans (logStar_le_self _)).trans (time a); dsimp only; omega⟩).add (ConstTime.const _ 1))
  -- Step 2: without `∀ u`, a certificate is checked in time `O(m₂) = O(t / s)`.
  obtain ⟨F₁, small₁, checks⟩ := remove_forall easy V K ht hm₁
  obtain ⟨B, within_m₂⟩ : ∃ B, ∀ x : Input, F₁ (m₁ x.length + x.length) ≤ B * (m₂ x.length + 1) := by
    obtain ⟨k, poly⟩ := Constructible.le_pow (f := fun n => m₁ n + n) fun n hn time => (hm₁ n hn time).add hn
    obtain ⟨B, bound⟩ := small₁.uniform k 1
    refine ⟨B + 1, fun x => ?_⟩
    have : (m₁ x.length + x.length) * (logStar x.length).sqrt ≤ m₂ x.length := Nat.mul_le_mul_left _ (Nat.le_succ _)
    linarith [bound _ _ (poly x), Nat.zero_le (B * m₂ x.length)]
  -- Step 3: without `∃ y`, the time is `o(m₂ s) = o(t)`.
  obtain ⟨F₂, small₂, finds⟩ := remove_exists easy V hm₁ hm₂ (fun n => Nat.le_mul_of_pos_right _ (s n).succ_pos)
    (fun x => Convinces V (K * m₁ x.length) x (t x.length)) (checks.mono ⟨B, fun a => within_m₂ a.1⟩)
  refine ⟨fun n => F₂ (m₂ n), fun C => ?_, finds.congr fun q => (certifies q.1 _ (lower _) (upper _).le).2⟩
  have quadratic (x : Input) : m₂ x.length * s x.length ≤ 2 * ((C₁ + 1) * (K₀ + 1) + 1) * x.length ^ 2 := by
    generalize x.length = n
    have square : s n * s n ≤ logStar n := Nat.sqrt_le _
    calc m₂ n * s n ≤ 2 * (m₁ n * (s n * s n) + n * (s n * s n)) := by
          have := Nat.mul_le_mul_left (m₁ n + n) (Nat.le_mul_self (s n)); dsimp only [m₂]; linarith
      _ ≤ 2 * (m₁ n * logStar (t n) + n * n) := by
          gcongr; exacts [square.trans (logStar_mono (lower n)), square.trans (logStar_le_self n)]
      _ ≤ 2 * (C₁ * t n + t n + n * n) := by linarith [certificateLength_mul_le (C := C₁) (t := t n)]
      _ = _ := by dsimp only [t]; ring
  obtain ⟨k, poly⟩ := hm₂.le_pow
  obtain ⟨B, bound⟩ := small₂.uniform k (2 * ((C₁ + 1) * (K₀ + 1) + 1) * C)
  refine ⟨B, fun x => Nat.le_of_mul_le_mul_left (c := 2 * ((C₁ + 1) * (K₀ + 1) + 1)) ?_ (by omega)⟩
  rw [← mul_assoc, mul_add _ (x.length ^ 2)]
  exact (bound _ _ (poly x)).trans (Nat.add_le_add (quadratic x) (Nat.le_mul_of_pos_left _ (by omega)))

end

/-- Some language in `NTIME(n)` is hard, even for machines that may be wrong on short inputs. -/
theorem exists_hard : ∃ L ∈ NTIME fun n => n, ¬ EventuallyEasy L := by
  by_contra! easy
  obtain ⟨D, bit, ⟨U, K₀, decides⟩, hard⟩ := time_hierarchy (e := 2) Nat.two_pos
  obtain ⟨T, fast, decided⟩ := subquadratic easy U (2 * K₀)
  obtain ⟨M, K, outputs⟩ := decided.exists_machine
  obtain ⟨C, n₀, hard⟩ := hard M
  obtain ⟨B, fast⟩ := fast (2 * K * C)
  -- The machine `M` computes the diagonal function `D`, in too few steps.
  have computes (x : Input) : M.Outputs x.entries [D x.entries] (K * (T x.length + x.length.log2 + 1)) := by
    have same : [D x.entries] = verdict (D x.entries = 1) := by have := bit x.entries; clear * - this; grind [verdict]
    have one : 1 ≤ x.length ^ 2 := Nat.one_le_pow _ _ (Nat.zero_lt_of_lt x.two_le)
    have accepts : U.Outputs x.entries [1] ((2 * K₀ + 1) * x.length ^ 2) ↔ D x.entries = 1 :=
      outputs_one_iff ((same ▸ decides x.entries).mono (by linarith [Nat.mul_le_mul_left K₀ one]))
    simpa only [accepts, same, x.scale_eq] using outputs x
  obtain ⟨n, large⟩ : ∃ n, n₀ + 4 * K * C + B + 2 ≤ n := ⟨_, le_rfl⟩
  obtain ⟨entries, length, small, slow⟩ := hard n (by omega)
  let x : Input := ⟨entries, by omega, length ▸ small⟩
  replace slow := slow _ (computes x)
  replace fast := fast x
  rw [show x.length = n from length] at slow fast
  have log := Nat.mul_le_mul_left (K * C) (show n.log2 + 1 ≤ 2 * n by have := n.log2_le_self; omega)
  have large := Nat.mul_le_mul_left n (show 4 * K * C + B ≤ n by omega)
  linarith [Nat.le_mul_of_pos_left B (show 0 < n by omega)]

theorem Easy.eventuallyEasy {L : Language} : Easy L → EventuallyEasy L := fun ⟨M, T, decides, small⟩ =>
  ⟨M, T, 0, small, fun x _ => decides x⟩

/-- **Theorem 1.1.** -/
theorem separation : Separation :=
  let ⟨L, mem, hard⟩ := exists_hard
  ⟨L, mem, fun easy => hard easy.eventuallyEasy⟩

/-- **Theorem 1.1, spelled out.** -/
theorem worstCase : WorstCase := by
  obtain ⟨L, mem, hard⟩ := exists_hard
  refine ⟨L, mem, fun M => ?_⟩
  by_contra! fast
  let enough (n : ℕ) := {t | ∀ x : Input, x.length = n → M.Outputs x.entries (verdict (x ∈ L)) t}
  have suffice (ε : ℝ) (pos : 0 < ε) : ∀ᶠ n : ℕ in atTop, ⌊ε * (n * √(logStar n))⌋₊ ∈ enough n := by
    obtain ⟨n₀, fast⟩ := fast ε pos
    filter_upwards [eventually_ge_atTop n₀]
    rintro _ large x rfl
    obtain ⟨t, outputs, lt⟩ := fast x large
    exact outputs.mono (Nat.le_floor lt.le)
  obtain ⟨n₀, halts⟩ := eventually_atTop.1 (suffice 1 one_pos)
  refine hard ⟨M, fun n => sInf (enough n), n₀, .of_bound fun ε pos => (suffice ε pos).mono fun n mem => ?_,
    fun x large => Nat.sInf_mem ⟨_, halts _ large⟩ x rfl⟩
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact (Nat.cast_le.2 (Nat.sInf_le mem)).trans (Nat.floor_le (by positivity))

theorem easy_of_mem_DTIME {L : Language} : L ∈ (DTIME fun n => n) → Easy L := fun ⟨M, K, decides⟩ => ⟨M, _, decides, small_id.const_mul K⟩

theorem DTIME_subset_NTIME : (DTIME fun n => n) ⊆ NTIME fun n => n := by
  rintro L ⟨M, K, decides⟩
  convert mem_NTIME_of_decided (c := 0) (k := 0) (R := fun x _ => x ∈ L) <| decided_of_outputs (x := Prod.fst) (fun a => decides a.1)
    (listed_input (fun a : Input × List ℕ => join a.1.entries a.2) _).unjoin.1 ⟨K, fun _ => Nat.mul_le_mul_left K (Nat.le_succ _)⟩
  exact Set.ext fun x => ⟨fun mem => ⟨[], by simp [strings], mem⟩, fun ⟨_, _, mem⟩ => mem⟩

/-- **The title.** -/
theorem linearTime : LinearTime :=
  let ⟨_, mem, hard⟩ := separation
  ⟨DTIME_subset_NTIME, fun all => hard (easy_of_mem_DTIME (all mem))⟩

end RamLinearTime
