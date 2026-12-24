import PRFDepth.Statements
import PRFDepth.Constructions.Leaves
import PRFDepth.Constructions.Levin
import PRFDepth.Constructions.Plain
import PRFDepth.Constructions.Blocks
/-!
# The classical constructions, in both models

Each construction has one security proof. In the paper's model its reduction takes the parameters as advice, and as a machine
it computes them.
-/
namespace PRFDepth
open Complexity Cryptography Shared Filter Function

variable {m b r : ℕ → ℕ}

/-! ## The leaves of the tree -/

theorem tree_attains_stretch : TreeAttainsStretch := by
  intro σ r hσ leaves
  have : NeZero σ := ⟨by omega⟩
  obtain ⟨advice, short, hk, read⟩ := exists_advice [r, fun n => σ ^ r n]
    (by simpa using ⟨leaves.mono fun n => (Nat.lt_pow_self hσ).le, leaves⟩)
  exact ⟨allLeaves σ r, fun _ => ⟨rfl, rfl, rfl⟩, allLeaves_within σ, fun c =>
    (allLeaves_isPRG σ hk (read _ (by simp)).1 (read _ (by simp)).1 c).reducesTo short ((PTime.const σ).mulNat hk)⟩

theorem allLeaves_inPolyTime (σ : ℕ) [NeZero σ] (hr : PolyTime r) (few : PolyBounded fun n => σ ^ r n) :
    PolyTimePRGInRounds (fun k => σ * k) (fun n => σ ^ r n * n) r :=
  have leaves : PTime enc fun n => σ ^ r n := .powNat (.const σ) hr.ptime (pbound_of_polyBounded few)
  ⟨_, allLeaves_runsInPolyTime σ hr leaves.polyTime, fun c =>
    (allLeaves_isPRG σ .self hr.ptime leaves c).inPolyTime (by dsimp only; ptime)⟩

/-! ## GGM with Levin's hashing -/

theorem polyBounded_arity (room : ∀ k, 2 ^ b k * k ≤ m k) (hm : PolyBounded m) : PolyBounded fun k => 2 ^ b k :=
  hm.of_eventually_le ((eventually_gt_atTop 0).mono fun k pos => (Nat.le_mul_of_pos_right _ pos).trans (room k))

theorem Construction.function_sizes (F : ∀ n, Oracle m → Str n → Str n → Str n) : (function F).HasPRFSizes where
  key := .id
  domain := by simpa using superlogarithmic_id.superpolynomial
  output := eventually_gt_atTop 0

theorem tree_attains_depth : TreeAttainsDepth := by
  intro m b r room stretch rounds deep
  have wide := polyBounded_arity room stretch
  obtain ⟨advice, short, hk, read⟩ := exists_advice [m, fun k => 2 ^ b k, r] (by simpa using ⟨stretch, wide, rounds⟩)
  simp only [List.forall_mem_cons] at read
  obtain ⟨⟨hm, -⟩, ⟨arity, -⟩, ⟨hr, -⟩, -⟩ := read
  exact ⟨hashedTree m b r, fun _ => ⟨rfl, rfl, rfl⟩, Construction.function_sizes _, hashedTree_within,
    fun c => (hashedTree_isPRF hk hm arity hr room (deep.pred_mul wide) c).reducesTo short hm,
    fun c => (hashedTree_isWeakPRF hk hm arity hr room (deep.pred_mul wide) c).reducesTo short hm⟩

theorem tree_in_poly_time : TreeInPolyTime := fun m b r room hm hb hr deep =>
  have wide := polyBounded_arity room (polyBounded_of_polyTime hm)
  have arity : PTime enc fun k => 2 ^ b k := .powNat (.const 2) hb.ptime (pbound_of_polyBounded wide)
  ⟨_, hashedTree_within, hashedTree_runsInPolyTime (m := m) arity.polyTime hr, fun c =>
    ⟨(hashedTree_isPRF .self hm.ptime arity hr.ptime room (deep.pred_mul wide) c).inPolyTime (by dsimp only; ptime),
      (hashedTree_isWeakPRF .self hm.ptime arity hr.ptime room (deep.pred_mul wide) c).inPolyTime (by dsimp only; ptime)⟩⟩

theorem hashedTree_inPolyTime (room : ∀ k, 2 ^ b k * k ≤ m k) (hm : PolyTime m) (hb : PolyTime b) (hr : PolyTime r)
    (deep : Superlogarithmic fun n => r n * b n) : PolyTimePRFInRounds m r ∧ PolyTimeWeakPRFInRounds m r :=
  let ⟨F, _, time, secure⟩ := tree_in_poly_time m b r room hm hb hr deep
  ⟨⟨F, time, fun c => (secure c).1⟩, F, time, fun c => (secure c).2⟩

/-! ## Feeding the generator its own output -/

theorem iteration_attains_stretch : IterationAttainsStretch := by
  intro m r grows stretch rounds length
  obtain ⟨advice, short, hk, read⟩ := exists_advice [m, r, fun n => m^[r n] n] (by simpa using ⟨stretch, rounds, length⟩)
  simp only [List.forall_mem_cons] at read
  obtain ⟨⟨hm, -⟩, ⟨-, hr⟩, ⟨-, hM⟩, -⟩ := read
  exact ⟨iterated m r, fun _ => ⟨rfl, rfl, rfl⟩, iterated_within, fun c =>
    (iterated_isPRG grows stretch rounds hk hm hr hM c).reducesTo short hm⟩

theorem iteration_in_poly_time : IterationInPolyTime := by
  intro m r grows hm hr length
  have hM : PolyTime fun n => m^[r n] n := PTime.polyTime <|
    .iterate_of_invariant (.le (pbound_of_polyBounded length))
      (fun n _ le => monotone_iterate_of_id_le grows le n) (hm.onVar _) hr.ptime .self
  exact ⟨_, iterated_within, iterated_runsInPolyTime hr hM, fun c =>
    (iterated_isPRG grows (polyBounded_of_polyTime hm) (polyBounded_of_polyTime hr) .self hm.ptime (hr.call (by ptime))
      (hM.call (x := fun p : Σ _ : ℕ, ℕ => min p.2 p.1) (by ptime)) c).inPolyTime (by have := hM.ptime; dsimp only; ptime)⟩

/-- Multiplying `r` times by `σ` and rounding up gives about `σ ^ r n`. -/
theorem iterate_ceil {σ : ℝ} (hσ : 1 ≤ σ) (r n : ℕ) : σ ^ r * n ≤ ((fun k : ℕ => ⌈σ * k⌉₊)^[r] n : ℕ) ∧
    ((fun k : ℕ => ⌈σ * k⌉₊)^[r] n : ℕ) ≤ σ ^ r * (n + r) := by
  have pos : 0 ≤ σ := by linarith
  induction r with
  | zero => simp
  | succ r ih =>
    have one : 1 ≤ σ * σ ^ r := one_le_mul_of_one_le_of_one_le hσ (one_le_pow₀ hσ)
    rw [iterate_succ_apply', pow_succ', Nat.cast_succ]
    refine ⟨le_trans ?_ (Nat.le_ceil _), (Nat.ceil_lt_add_one (mul_nonneg pos (Nat.cast_nonneg _))).le.trans ?_⟩
    · linarith [mul_le_mul_of_nonneg_left ih.1 pos]
    · linarith [mul_le_mul_of_nonneg_left ih.2 pos]

theorem base_is_exact : BaseIsExact := by
  intro σ r hσ hr power
  have grows (k : ℕ) : k ≤ ⌈σ * k⌉₊ := Nat.cast_le.1 ((le_mul_of_one_le_left k.cast_nonneg hσ).trans (Nat.le_ceil _))
  have polynomial : PolyBounded fun n => (fun k : ℕ => ⌈σ * k⌉₊)^[r n] n := (power.mul (.add .id hr)).mono fun n => by
    exact_mod_cast (iterate_ceil hσ (r n) n).2.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have stretch : PolyBounded fun k : ℕ => ⌈σ * k⌉₊ := ((PolyBounded.const ⌈σ⌉₊).mul .id).mono fun k => Nat.ceil_le.2 <| by
    exact_mod_cast mul_le_mul_of_nonneg_right (Nat.le_ceil σ) k.cast_nonneg
  obtain ⟨G, sizes, within, secure⟩ := iteration_attains_stretch _ r grows stretch hr polynomial
  exact ⟨G, fun n => ⟨(sizes n).1, (sizes n).2.1, (sizes n).2.2 ▸ (iterate_ceil hσ (r n) n).1⟩,
    ⟨_, _, .const 1, polynomial, within⟩, secure⟩

/-! ## Short blocks -/

theorem round_limit_is_exact : RoundLimitIsExact := by
  intro d
  let b (n : ℕ) := 2 ^ (n.log2 / (d + 1))
  have pos (n : ℕ) : 0 < b n := by positivity
  have few (n : ℕ) (hn : 1 ≤ n) : b n ^ (d + 1) ≤ n := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self ..)).trans (Nat.log2_self_le (by omega))
  have long (n : ℕ) : n ≤ (2 * b n) ^ (d + 1) := by
    rw [← pow_succ', ← pow_mul]
    exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right two_pos (by
      have := Nat.lt_div_mul_add (a := n.log2) (b := d + 1) d.succ_pos; rw [add_mul]; omega))
  have hb : PolyTime b := PTime.polyTime <| .powNat (.const 2) (by ptime) <| pbound_of_polyBounded <|
    PolyBounded.id.of_eventually_le ((eventually_ge_atTop 1).mono fun n hn => (Nat.le_self_pow d.succ_ne_zero _).trans (few n hn))
  refine ⟨b, fun n => n / b n * (b n + b n), fun n hn => (Nat.pow_le_pow_right (pos n) d.le_succ).trans (few n hn),
    fun n => ?_, _, doubledBlocks_runsInPolyTime hb, fun c => (doubledBlocks_isPRG hb long c).inPolyTime ?_⟩
  · have := Nat.lt_div_mul_add (a := n) (pos n)
    simp only [mul_add]
    omega
  · have := hb.ptime
    dsimp only
    ptime

end PRFDepth
