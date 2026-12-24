import QuantumSponge.Attack.Distinguisher
import QuantumSponge.Parties.Runs
import QuantumSponge.Parties.Mean

/-! # Length extension

A distinguisher hashes a random message, hands the hash to the primitive, and compares the answer with the hash of a longer message.
The simulator does not see the message. Many messages have the same hash, so no number of queries tells it which one is meant. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum Distinguisher
open scoped Kronecker

namespace Attack
variable {K F Kind W : Type} {R : Kind → Type} [Fintype F] [∀ κ, Fintype (R κ)] {S : Party K F} {k : K} {O : ∀ κ, Op (R κ)} {t : ℕ}

/-- Measuring a state that does not depend on the memory gives each outcome with its probability. -/
theorem probFrom_observe_tensor [Fintype W] [DecidableEq W] (χ : Ket W) (next : W → Distinguisher F R Unit) (ψ : Ket (Unit × S.Memory t)) :
    (observe fun x : W × Unit => next x.1).probFrom S k O true t (fun x => χ x.1.1 * ψ ((), x.2)) =
      ∑ w, ‖χ w‖ ^ 2 * (next w).probFrom S k O true t ψ := by
  rw [probFrom_observe, Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_unique, ← probFrom_smul]
  rfl

variable {Msg : Type} [DecidableEq Msg]

/-- The first `n` bits of the hash of `M`. -/
def digest (H : Hash Msg) (M : Msg) (n : ℕ) : Word n := fun i => H (M, i)

/-- Asks for these bits by a classical query. -/
def readDigest (M : Msg) (n : ℕ) (next : Word n → HashDistinguisher F Msg) : HashDistinguisher F Msg :=
  startWith (ket ((⟨_, mem_singleton_self _⟩, 0) : HashRegister {(M, n)})) (isState_ket _)
    (.hash {(M, n)} (observe fun x => next fun i => x.1.2.bit i))

theorem cost_readDigest {Φ : Type} (C : Mode Φ Msg) (M : Msg) {n m : ℕ} {next : Word n → HashDistinguisher F Msg}
    (h : ∀ y, (next y).cost 1 C.cost ≤ m) : (readDigest M n next).cost 1 C.cost ≤ C.evaluations (M, n) + m := by
  rw [readDigest, startWith, cost_isometry]
  exact Nat.add_le_add sup_singleton.le (Finset.sup_le fun _ _ => h _)

theorem probFrom_readDigest {length : Msg → ℕ∞} {H : Hash Msg} {M : Msg} {n : ℕ} (long : n ≤ length M)
    (next : Word n → HashDistinguisher F Msg) (ψ : Ket (Unit × S.Memory t)) :
    (readDigest M n next).probFrom S k (hashQuery length H) true t ψ = (next (digest H M n)).probFrom S k (hashQuery length H) true t ψ := by
  let request : HashRegister {(M, n)} := (⟨_, mem_singleton_self _⟩, 0)
  obtain ⟨reply, answered, bits⟩ : ∃ reply : HashRegister {(M, n)},
      hashQuery length H _ *ᵥ ket request = ket reply ∧ (fun i : Fin n => reply.2.bit i) = digest H M n :=
    ⟨_, basisMap_mulVec_ket _ _, funext fun i => by
      simp [Word.bit, request, digest, (show (i.val : ℕ∞) < length M from (Nat.cast_lt.2 i.2).trans_le long)]⟩
  have state : applyOuter (hashQuery length H _ ⊗ₖ (1 : Op (S.Memory t)))
      (fun y : (_ × Unit) × _ => ket request y.1.1 * ψ ((), y.2)) = fun x => ket reply x.1.1 * ψ ((), x.2) := funext fun x => by
    show _ = tensor (ket reply) (fun m => ψ ((), m)) (x.1.1, x.2)
    rw [← answered, ← one_mulVec fun m => ψ ((), m), ← kronecker_mulVec_tensor]
    rfl
  rw [readDigest, probFrom_startWith, probFrom, state,
    probFrom_observe_tensor (ket reply) fun w : HashRegister {(M, n)} => next fun i => w.2.bit i, sum_eq_single reply]
  · rw [bits, ket_self, norm_one, one_pow, one_mul]
  · exact fun w _ ne => by simp [ket_def, ne]
  · simp

variable {Z : Type} [Fintype Z] [DecidableEq Z] {c : ℕ}

/-- Calls the party at the point `z`, and accepts if the answer is `a`. -/
def expect (z : Z) (a : Word c) : Distinguisher (Z × Word c) R Unit :=
  startWith (ket (z, 0)) (isState_ket _) (.call (observe fun x => .output (x.1.2 = a)))

theorem cost_expect (z : Z) (a : Word c) (price : Kind → ℕ) : (expect (R := R) z a).cost 1 price ≤ 1 := by
  rw [expect, startWith, cost_isometry]
  exact Nat.add_le_add le_rfl (Finset.sup_le fun _ _ => le_rfl : _ ≤ 0)

theorem sum_expect {S : Party K (Z × Word c)} {k : K} (hS : IsIsometry (S.call k 0)) (z : Z) :
    ∑ a, (expect z a).acceptance S k O = 1 := by
  simp only [acceptance, expect, probFrom_startWith, probFrom, probFrom_observe, decide_eq_true_eq]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  have slice (χ : Ket (((Z × Word c) × Unit) × S.Memory 1)) : ∑ w, normSq (fun x : Unit × S.Memory 1 => χ (w, x.2)) = normSq χ := by
    simp [normSq, Fintype.sum_prod_type]
  rw [slice, normSq_applyOuter hS.normSq_mulVec]
  simp [normSq, Fintype.sum_prod_type, ket_def, apply_ite]
  exact card_eq_one.2 ⟨((z, 0), ()), by ext; simp [Prod.ext_iff]⟩

theorem expect_oracle {Φ : Type} (answer : Φ → Z → Word c) (φ : Φ) (z : Z) :
    (expect z (answer φ z)).acceptance (.oracle answer) φ O = 1 := by
  have state : applyOuter (standardOracle (answer φ) ⊗ₖ (1 : Op Unit))
      (fun y : ((Z × Word c) × Unit) × Unit => ket (z, 0) y.1.1 * ket ((), ()) ((), y.2)) =
      fun x => ket (z, answer φ z) x.1.1 * ket ((), ()) ((), x.2) := funext fun x => by
    show _ = tensor (ket (z, answer φ z)) (fun m => ket ((), ()) ((), m)) (x.1.1, x.2)
    rw [← zero_add (answer φ z), ← basisMap_mulVec_ket (fun p : Z × Word c => (p.1, p.2 + answer φ p.1)) (z, 0),
      ← one_mulVec fun m => ket ((), ()) ((), m), ← kronecker_mulVec_tensor]
    rfl
  rw [acceptance, expect, probFrom_startWith, probFrom]
  refine (congrArg _ state).trans ((probFrom_observe_tensor (S := .oracle answer) (ket (z, answer φ z))
    (fun w => .output (w.2 = answer φ z)) _).trans ?_)
  rw [sum_eq_single (z, answer φ z)]
  · simp [probFrom, normSq_ket]
  · exact fun w _ ne => by simp [ket_def, ne]
  · simp

/-- Guessing the second half of `f v` from the first succeeds often only if `f` has many collisions. -/
theorem sum_guess_le {V Y : Type} [Fintype V] [Fintype Y] [DecidableEq Y] (f : V → Y × Y) {P : Y × Y → ℝ} (nonneg : ∀ a, 0 ≤ P a)
    (total : ∀ y, ∑ z, P (y, z) = 1) :
    ∑ v, P (f v) ≤ (∑ v, ∑ v', if f v = f v' then (1 : ℝ) else 0) / 8 + 2 * Fintype.card Y := by
  let N (a : Y × Y) : ℝ := ∑ v, if f v = a then 1 else 0
  have regroup (g : Y × Y → ℝ) : ∑ v, g (f v) = ∑ a, N a * g a := by
    simp only [N, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    simp
  have pairs : (∑ v, ∑ v', if f v = f v' then (1 : ℝ) else 0) = ∑ a, N a * N a := by
    rw [← regroup N]
    exact sum_congr rfl fun v _ => sum_congr rfl fun v' _ => if_congr eq_comm rfl rfl
  have all : ∑ a, P a = Fintype.card Y := by simp [Fintype.sum_prod_type, total]
  have le_one (a : Y × Y) : P a ≤ 1 := total a.1 ▸ single_le_sum (f := fun z => P (a.1, z)) (fun _ _ => nonneg _) (mem_univ a.2)
  rw [regroup, pairs, ← all, sum_div, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun a _ => by nlinarith [sq_nonneg (N a - 4 * P a), nonneg a, le_one a]

/-- The hashes that belong to two different values agree with the probability that two random strings do. -/
theorem ex_collision {V : Type} {msg : V × Bool → Msg} (inj : msg.Injective) {s : Finset (Msg × ℕ)}
    (covers : ∀ x (i : Fin c), (msg x, i.val) ∈ s) {v v' : V} (ne : v ≠ v') :
    let both (H : s → Bit) (v : V) := (digest (Function.updateFinset 0 s H) (msg (v, false)) c,
      digest (Function.updateFinset 0 s H) (msg (v, true)) c)
    (unif (s → Bit)).ex (fun H => if both H v = both H v' then 1 else 0) = 1 / 4 ^ c := by
  intro both
  have value (H : s → Bit) (x) (i : Fin c) : digest (Function.updateFinset 0 s H) (msg x) c i = H ⟨_, covers x i⟩ := by
    simp [digest, Function.updateFinset, covers]
  have add (H H' v) : both (H + H') v = both H v + both H' v :=
    Prod.ext (funext fun i => by simp [both, value]) (funext fun i => by simp [both, value])
  have uniform := ex_comp_of_additive (fun H => both H v - both H v') (fun _ _ => by rw [add, add]; abel)
    (fun a => ⟨fun y => if y.1.1 = msg (v, false) then a.1.bit y.1.2 else if y.1.1 = msg (v, true) then a.2.bit y.1.2 else 0,
      Prod.ext (funext fun i => by simp [both, value, inj.eq_iff, ne.symm, Word.bit])
        (funext fun i => by simp [both, value, inj.eq_iff, ne.symm, Word.bit])⟩) fun a => if a = 0 then 1 else 0
  simp only [sub_eq_zero] at uniform
  rw [uniform, ex_unif]
  simp [← mul_pow]

end Attack

open Attack in
/-- Suppose that the primitive turns the hash of `msg (v, false)` into that of `msg (v, true)`, for 4^c values of `v`. Then two hash queries
and one call have the advantage 1/2 against every simulator, however many queries it makes. -/
theorem half_le_of_extension {Φ Z Msg V : Type} [Finite Φ] [Nonempty Φ] [Fintype Z] [DecidableEq Z] [DecidableEq Msg] [Fintype V]
    {c capacity n L : ℕ} {answer : Φ → Z → Word c} {C : Mode Φ Msg} (h : Indifferentiable answer C capacity n)
    (msg : V × Bool → Msg) (inj : msg.Injective) (large : 3 ≤ c) (many : Fintype.card V = 4 ^ c) (long : ∀ x, c ≤ C.length (msg x))
    (cheap : ∀ x, C.evaluations (msg x, c) ≤ L) (point : Word c → Z)
    (extend : ∀ φ v, digest (C.hash φ) (msg (v, true)) c = answer φ (point (digest (C.hash φ) (msg (v, false)) c))) :
    1 / 2 ≤ 15 * theta capacity (2 * L + 1) := by
  classical
  obtain ⟨S, -, bounds⟩ := h
  have : Nonempty V := Fintype.card_pos_iff.1 (many ▸ by positivity)
  let test (v : V) : HashDistinguisher (Z × Word c) Msg :=
    readDigest (msg (v, false)) c fun y => readDigest (msg (v, true)) c fun a => expect (point y) a
  let D : HashDistinguisher (Z × Word c) Msg := startWith (uniformKet V) isState_uniformKet (observe fun x => test x.1)
  have cost : D.cost 1 C.cost ≤ 2 * L + 1 := by
    rw [show D.cost 1 C.cost = _ from cost_isometry _ _ _]
    refine Finset.sup_le fun x _ => (cost_readDigest C _ fun _ => cost_readDigest C _ fun _ => cost_expect _ _ _).trans ?_
    linarith [cheap (x.1, false), cheap (x.1, true)]
  have accepts (K) (P : Party K (Z × Word c)) (k H) : D.acceptance P k (hashQuery C.length H) =
      (∑ v, (expect (point (digest H (msg (v, false)) c)) (digest H (msg (v, true)) c)).acceptance P k (hashQuery C.length H)) / 4 ^ c := by
    rw [acceptance, probFrom_startWith, probFrom_observe_tensor (uniformKet V) test, sum_div]
    refine sum_congr rfl fun v _ => ?_
    rw [probFrom_readDigest (long _), probFrom_readDigest (long _), norm_uniformKet_sq, many, acceptance]
    push_cast
    ring
  have real : pReal C (.oracle answer) D = 1 := by
    simp only [pReal, accepts, extend, expect_oracle, sum_const, card_univ, many, Law.ex_const]
    simp
  have ideal : pIdeal S D ≤ 1 / 2 := by
    obtain ⟨s, finite⟩ := S.exists_bits D
    obtain ⟨s, finite, covers⟩ : ∃ s : Finset (Msg × ℕ), DependsOn (fun H => D.acceptance S.toParty H (hashQuery C.length H)) s ∧
        ∀ x (i : Fin c), (msg x, i.val) ∈ s :=
      ⟨s ∪ univ.image fun x : (V × Bool) × Fin c => (msg x.1, x.2.val), finite.mono (coe_subset.2 subset_union_left),
        fun x i => mem_union_right _ (mem_image_of_mem _ (mem_univ (x, i)))⟩
    let both (H : Hash Msg) (v : V) := (digest H (msg (v, false)) c, digest H (msg (v, true)) c)
    have each (H : Hash Msg) : D.acceptance S.toParty H (hashQuery C.length H) ≤
        ((∑ v, ∑ v', if both H v = both H v' then (1 : ℝ) else 0) / 8 + 2 * Fintype.card (Word c)) / 4 ^ c := by
      have isometry : IsIsometry (S.call H 0) :=
        (S.usesQueries 0).queryImplements.isIsometry (k := H) (isUnitary_one.either (isUnitary_standardOracle _))
      rw [accepts]
      exact div_le_div_of_nonneg_right (sum_guess_le (both H)
        (P := fun a => (expect (point a.1) a.2).acceptance S.toParty H (hashQuery C.length H)) (fun _ => probFrom_nonneg _ _ _ _)
        fun y => sum_expect isometry (point y)) (by positivity)
    rw [pIdeal, integral_randomOracle finite]
    refine (Law.ex_mono _ fun H => each _).trans ?_
    simp only [Law.ex_div_const, Law.ex_add, Law.ex_const, Law.ex_sum]
    have pairs := sum_le_sum (s := univ) fun (v : V) _ => sum_le_sum (s := univ) fun (v' : V) _ =>
      show (unif (s → Bit)).ex (fun H => if both (Function.updateFinset 0 s H) v = both (Function.updateFinset 0 s H) v' then 1 else 0) ≤
          (if v = v' then 1 else 0) + 1 / 4 ^ c by
        by_cases same : v = v'
        · simp [same]
        · rw [ite_eq_right same, zero_add]
          exact (ex_collision inj covers same).le
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, many, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_one, mul_one_div_cancel (by positivity : (4 : ℝ) ^ c ≠ 0)] at pairs
    have size : (Fintype.card (Word c) : ℝ) = 2 ^ c := by simp
    have eight : (2 : ℝ) ^ 3 ≤ 2 ^ c := pow_le_pow_right₀ one_le_two large
    have square : (4 : ℝ) ^ c = 2 ^ c * 2 ^ c := by rw [← mul_pow]; norm_num
    rw [div_le_iff₀ (by positivity), size]
    nlinarith
  linarith [(abs_le.1 (bounds _ D cost).2).2]

end QuantumSponge
