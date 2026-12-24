import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Standards.Rfc9497Second
import Theorems.Field

/-! The definitions of the second text over a vector space: sums, least elements and the functions that the protocols compute. -/
namespace Standards.Rfc9497Second.Mathematics
open Context

section
variable {S G : Type} [Field S] [DecidableEq S] [AddCommGroup G] [Module S G] [DecidableEq G] {m : ℕ}
  (Γ : Context S G)

omit [DecidableEq S] [DecidableEq G] in
theorem combination_eq (d : Vector S m) (P : Vector G m) : combination d P = ∑ i : Fin m, d[i] • P[i] := by
  rw [combination, ← Vector.sum_toList, Vector.toList_ofFn, List.sum_ofFn]

section
variable [Batch m] {x : Statement G m} {k : S}

omit [DecidableEq S] [DecidableEq G] in
/-- 2.2.1: the optimization is one. -/
theorem compositesFast_eq (h : x.Holds k) : Γ.compositesFast k x = Γ.composites x := by
  simp only [compositesFast, composites, combination_eq, Finset.smul_sum, ← h.2, smul_comm k]

omit [DecidableEq S] [DecidableEq G] in
/-- 2.2.2: a proof is accepted if it is `(c, r - c k)` for the challenge `c` to the commitments with some `r`, and a true
statement has no other accepted proof. -/
theorem accepts_iff (h : x.Holds k) (π : Proof S) : Γ.Accepts x π ↔ ∃ r, π.s = r - π.c * k ∧
    let M := ∑ i : Fin m, (Γ.weights x)[i] • x.C[i]
    π.c = Γ.challenge x.B M (k • M) (r • x.A) (r • M) := by
  have (P : G) : π.s • P + π.c • k • P = (π.s + π.c * k) • P := by rw [add_smul, mul_smul]
  simp only [Accepts, ← compositesFast_eq Γ h, compositesFast, combination_eq]
  rw [← h.1, this, this]
  exact ⟨fun e => ⟨_, by ring, e.symm⟩, fun ⟨r, e, e'⟩ => by rw [e, sub_add_cancel]; exact e'.symm⟩

omit [DecidableEq S] [DecidableEq G] in
theorem accepts_prove (h : x.Holds k) (r) : Γ.Accepts x (Γ.prove k x r) :=
  (accepts_iff Γ h _).2 ⟨r, rfl, by simp only [prove, compositesFast, combination_eq]⟩

end

omit [DecidableEq G] in
/-- 3.2.1. -/
theorem deriveFrom_eq_ok {seed info key} : Γ.deriveFrom seed info = .ok key ↔
    ∃ c, IsLeast {c : Fin 256 | Γ.candidate seed info (.ofFin c) ≠ 0} c ∧ key = Γ.keyPair (Γ.candidate seed info (.ofFin c)) := by
  have some_iff (s) : ((List.finRange 256).findSome? fun c =>
      if Γ.candidate seed info (.ofFin c) = 0 then none else some (Γ.candidate seed info (.ofFin c))) = some s ↔
      ∃ c, IsLeast {c : Fin 256 | Γ.candidate seed info (.ofFin c) ≠ 0} c ∧ s = Γ.candidate seed info (.ofFin c) := by
    rw [← List.head?_filterMap, List.head?_filterMap, List.findSome?_eq_some_iff]
    constructor
    · rintro ⟨l, c, l', e, hc, hl⟩
      have sorted := e ▸ List.pairwise_lt_finRange 256
      refine ⟨c, ⟨by grind, fun d hd => not_lt.1 fun lt => ?_⟩, by grind⟩
      have := e ▸ List.mem_finRange d
      rw [List.pairwise_append, List.pairwise_cons] at sorted
      grind
    · rintro ⟨c, ⟨hc, least⟩, rfl⟩
      obtain ⟨l, l', e⟩ := List.append_of_mem (List.mem_finRange c)
      have sorted := e ▸ List.pairwise_lt_finRange 256
      refine ⟨l, c, l', e, if_no hc .., fun d hd => if_yes (by_contra fun ne => ?_) ..⟩
      exact not_lt.2 (least ne) ((List.pairwise_append.1 sorted).2.2 d hd c (by simp))
  simp only [deriveFrom]
  generalize List.findSome? _ _ = found at some_iff
  rcases found with _ | s
  · exact ⟨nofun, fun ⟨c, hc, _⟩ => nomatch (some_iff _).2 ⟨c, hc, rfl⟩⟩
  · obtain ⟨c, hc, rfl⟩ := (some_iff s).1 rfl
    exact ⟨fun e => ⟨c, hc, (Except.ok.inj e).symm⟩, fun ⟨_, hd, e⟩ => by rw [e, hd.unique hc]; rfl⟩

/-- 3: the functions `F(skS, input)` and `F(skS, input, info)`. -/
def F (k : S) (input : Input) : Vector Byte Γ.Nh := Γ.output input none (k • Γ.toGroup input.within)

def F' (k : S) (input info : Input) : Vector Byte Γ.Nh :=
  Γ.output input (some info) ((k + POPRF.tweak Γ info)⁻¹ • Γ.toGroup input.within)

omit [DecidableEq S] in
theorem blind_eq_ok {input r x} : Γ.blind input r = .ok x ↔
    Γ.toGroup input.within ≠ 0 ∧ x = ⟨input, r, r.val • Γ.toGroup input.within⟩ := by
  simp only [blind, inputElement]; split
  · exact ⟨nofun, fun h => absurd ‹_› h.1⟩
  · exact ⟨fun e => ⟨‹_›, (Except.ok.inj e).symm⟩, fun h => h.2 ▸ rfl⟩

omit [DecidableEq S] in
theorem evaluate_eq (k input) : OPRF.evaluate Γ k input =
    if Γ.toGroup input.within = 0 then .error .invalidInput else .ok (F Γ k input) := by
  simp only [OPRF.evaluate, inputElement]; split <;> rfl

theorem evaluate_eq' (k input info) : POPRF.evaluate Γ k input info =
    if Γ.toGroup input.within = 0 then .error .invalidInput
    else if k + POPRF.tweak Γ info = 0 then .error .inverse else .ok (F' Γ k input info) := by
  simp only [POPRF.evaluate, inputElement, POPRF.tweakedSecret]; split <;> split <;> rfl

/-- What a client holds after `Blind`. -/
def Honest (x : Blinded S G) : Prop := Γ.blind x.input x.blind = .ok x

omit [DecidableEq S] in
private theorem unblind_eq {x} (h : Honest Γ x) (info) (k : S) :
    Γ.unblind info x (k • x.element) = Γ.output x.input info (k • Γ.toGroup x.input.within) := by
  rw [unblind, congrArg Blinded.element ((blind_eq_ok Γ).1 h).2, smul_comm k, inv_smul_smul₀ x.blind.property]

omit [DecidableEq S] in
/-- Figure 1. -/
theorem oprf {x} (h : Honest Γ x) (k : S) : OPRF.finalize Γ x (OPRF.blindEvaluate k x.element) = F Γ k x.input :=
  unblind_eq Γ h none k

variable [Batch m] {xs : Vector (Blinded S G) m}

/-- Figure 2. -/
theorem voprf (h : ∀ i : Fin m, Honest Γ xs[i]) (k r) :
    let (evaluated, π) := VOPRF.blindEvaluate Γ (Γ.keyPair k) (xs.map (·.element)) r
    VOPRF.finalize Γ xs evaluated (k • Γ.generator) π = .ok (xs.map fun x => F Γ k x.input) := by
  refine (if_yes (accepts_prove Γ (k := k) ⟨rfl, by simp [Suite.keyPair]⟩ r) ..).trans (congrArg Except.ok ?_)
  ext1 i hi; simpa [Suite.keyPair, F] using unblind_eq Γ (h ⟨i, hi⟩) none k

/-- 3.3.3: the client refuses the values of `info` on which the server would fail. -/
theorem tweakedKey_eq (hg : Γ.generator ≠ 0) (k info) : (POPRF.tweakedKey Γ (k • Γ.generator) info).toOption =
    (POPRF.tweakedSecret Γ k info).toOption.map (·.val • Γ.generator) := by
  simp only [POPRF.tweakedKey, POPRF.tweakedSecret, ← add_smul, add_comm _ k, smul_eq_zero_iff_left hg]
  split <;> rfl

/-- Figure 3. -/
theorem poprf (h : ∀ i : Fin m, Honest Γ xs[i]) {k info} (ht : k + POPRF.tweak Γ info ≠ 0) (r) :
    ∃ evaluated π, POPRF.blindEvaluate Γ k (xs.map (·.element)) info r = .ok (evaluated, π) ∧
      POPRF.finalize Γ xs evaluated π info (POPRF.tweak Γ info • Γ.generator + k • Γ.generator) =
        .ok (xs.map fun x => F' Γ k x.input info) := by
  refine ⟨_, _, by simp only [POPRF.blindEvaluate, POPRF.tweakedSecret, dif_no ht]; rfl, ?_⟩
  rw [← add_smul, add_comm _ k]
  refine (if_yes (accepts_prove Γ ⟨rfl, by simp [smul_inv_smul₀ ht]⟩ r) ..).trans (congrArg Except.ok ?_)
  ext1 i hi; simpa [F'] using unblind_eq Γ (h ⟨i, hi⟩) (some info) _

end

/-! ## 4.7 -/

/-- 4.7.1: the result is that of the first draw that is not rejected. -/
theorem rejectionSampling_eq_some {p : ℕ} [NeZero p] {G : Type} (X : Suite (GF p) G) (R draws) {i j : ℕ}
    (h : IsLeast {j | i ≤ j ∧ ∀ buf ∈ draws j, ∃ s ∈ X.scalar? buf, R.Contains s} j) :
    X.rejectionSampling R draws i = some ((draws j).bind X.scalar?) := by
  obtain ⟨⟨le, ok⟩, least⟩ := h
  induction le using Nat.decreasingInduction with
  | self =>
    rw [Suite.rejectionSampling]
    rcases e : draws j with _ | buf; · rfl
    obtain ⟨s, hs, c⟩ := ok buf e
    simp [Option.mem_def.1 hs, c, Option.filter]
  | of_succ i lt ih =>
    have : ¬∀ buf ∈ draws i, ∃ s ∈ X.scalar? buf, R.Contains s := fun c => not_lt.2 (least ⟨le_rfl, c⟩) lt
    push Not at this
    obtain ⟨buf, e, no⟩ := this
    have : (X.scalar? buf).filter (R.Contains ·) = none := by simpa using no
    rw [Suite.rejectionSampling, Option.mem_def.1 e, Option.map_some, this]
    exact ih fun k hk => least ⟨by have := hk.1; omega, hk.2⟩

theorem nearPower_iff (p b : ℕ) : NearPower p b ↔ |(p : ℝ) - 2 ^ b| < 2 ^ (b / 2 : ℝ) := by
  rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt' (by positivity), ← Real.rpow_natCast (2 ^ (b / 2 : ℝ)),
    ← Real.rpow_mul (by positivity), NearPower, ← sq]
  norm_num; norm_cast

theorem extraLength_eq {p : ℕ} : extraLength p = ⌈(3 * Nat.clog 2 p / 2 / 8 : ℚ)⌉₊ ∧
    extraLength' p = ⌈(⌊(3 * Nat.clog 2 p / 2 : ℚ)⌋₊ / 8 : ℚ)⌉₊ := by
  have c : Sec1.clog2 p = Nat.clog 2 p := by
    refine le_antisymm ?_ ((Nat.clog_le_iff_le_pow (by omega)).2 (Sec1.le_two_pow_clog2 p))
    unfold Sec1.clog2; split
    · omega
    · exact (Nat.lt_clog_iff_pow_lt (by omega)).2 (by have := Nat.log2_self_le (show p - 1 ≠ 0 by omega); omega)
  have ceil (a n : ℕ) [NeZero n] : ceilDiv a n = ⌈(a / n : ℚ)⌉₊ := by
    have pos : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_neZero n
    refine eq_of_forall_ge_iff fun k => ?_
    rw [Nat.ceil_le, div_le_iff₀ pos]; norm_cast
    exact ⟨fun h => (le_ceilDiv_mul a n).trans (Nat.mul_le_mul_right _ h), ceilDiv_le⟩
  have floor := Nat.floor_div_eq_div (K := ℚ) (3 * Nat.clog 2 p) 2
  simp only [extraLength, extraLength', c, ceil, ← floor]
  constructor <;> congr 1 <;> push_cast <;> ring

/-- The two readings of `L` agree for the five suites, and the optimization applies to three of them. -/
theorem orders : let orders := [ristretto255.order, decaf448.order, P256.order, P384.order, P521.order]
    orders.map extraLength = [48, 84, 48, 72, 98] ∧ orders.map extraLength' = [48, 84, 48, 72, 98] ∧
    NearPower ristretto255.order 252 ∧ ¬NearPower decaf448.order 446 ∧ ¬NearPower P256.order 256 ∧
    NearPower P384.order 384 ∧ NearPower P521.order 521 := by decide +kernel

theorem withExtraBits_contains {p : ℕ} [NeZero p] (hp : 1 < p) (R integer random) :
    ∀ s ∈ withExtraBits p R integer random, R.Contains s := by
  rintro s hs
  obtain ⟨buf, -, rfl⟩ := Option.mem_map.1 hs
  cases R
  · trivial
  · have := Nat.mod_lt (integer buf) (show 0 < p - 1 by omega)
    intro e
    have := congrArg GF.val e
    rw [GF.val_ofNat, Nat.mod_eq_of_lt (by omega), show (0 : GF p).val = 0 from Nat.zero_mod p] at this
    omega

end Standards.Rfc9497Second.Mathematics
