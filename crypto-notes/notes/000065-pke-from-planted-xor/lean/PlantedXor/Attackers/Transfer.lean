import PlantedXor.Attackers.Algorithms
import PlantedXor.Attackers.Circuits
import PlantedXor.Attackers.Tables
import Shared.Complexity.Machines.Time

/-!
# From the assumption to indistinguishability

Two laws that are `Connected` are indistinguishable in each of three senses: with concrete bounds, for circuits of
polynomial size, and for algorithms without advice. The last two hold for all small enough exponents `α`.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Shared Topology

variable {δ α : ℝ}

theorem one_le_tableSize (δ : ℝ) (w : ℕ) : (1 : ℝ) ≤ tableSize δ w := by exact_mod_cast Nat.one_le_two_pow

/-- What holds for all small exponents holds for one in the range of Assumption 9.2. -/
theorem exists_exponent (pos : 0 < δ) {P : ℝ → Prop} (h : ∀ᶠ α in 𝓝[>] 0, P α) : ∃ α, 0 < α ∧ α < δ / 2 ∧ P α :=
  let ⟨α, holds, range⟩ := (h.and (Ioo_mem_nhdsGT (half_pos pos))).exists
  ⟨α, range.1, range.2, holds⟩

/-! ## Sizes near the security parameter -/

theorem Sizes.Near.le_digit {x : Sizes} {c n : ℕ} (h : x.Near c n) : n ≤ (2 ^ x.u) ^ c :=
  h.large.trans (Nat.pow_le_pow_left h.weight c)

theorem eventually_near (c b : ℕ) : ∀ᶠ n in atTop, ∀ x : Sizes, x.Near c n → b ≤ x.u :=
  (eventually_gt_atTop ((2 ^ b) ^ c)).mono fun _ lt _ near => not_lt.1 fun h =>
    lt.not_ge (near.le_digit.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos h.le) c))

/-- For a small enough `α`, the `M ^ α` summands of the assumption are at most `t` at all the lengths in use. -/
theorem eventually_few_summands (δ : ℝ) (c top : ℕ) : ∀ᶠ α : ℝ in 𝓝[>] 0, ∀ (x : Sizes) (n w t : ℕ), x.Near c n → 2 ≤ n →
    w ≤ top → t ≤ (tableSize δ (x.u * w) : ℝ) ^ α → t ≤ x.t := by
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < ((c * (c * (ratio δ * top)) + 1 : ℕ) : ℝ)⁻¹ by positivity)]
    with α small x n w t near two le few
  replace few := few.trans (Real.rpow_le_rpow_of_exponent_le (one_le_tableSize δ _) small.2)
  have pos : 0 < x.t := Nat.pos_of_ne_zero fun zero => by
    have := near.large.trans (Nat.pow_le_pow_left (zero.trans_le zero_le_one) c)
    rw [one_pow] at this
    omega
  have digit : 2 ^ x.u ≤ x.total := by unfold Sizes.total; omega
  have many : tableSize δ (x.u * w) ≤ x.t ^ (c * (c * (ratio δ * top)) + 1) := calc
    _ ≤ (2 ^ x.u) ^ (ratio δ * w) := tableSize_le_pow_ratio δ _ _
    _ ≤ ((x.t ^ c) ^ c) ^ (ratio δ * w) := by grw [digit, near.small, near.large]
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right pos (Nat.le_succ_of_le (by gcongr))
  refine Nat.cast_le.1 (few.trans ?_)
  rw [Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity)]
  exact_mod_cast many

variable {top : ℕ} {Good : Sizes → Prop} {Y : Sizes → Type} [∀ x, Coded (Y x)] {μ ν : ∀ x, Law (Y x)}

/-! ## Circuits -/
section
variable [∀ x, Bits (Y x)] [∀ x, Coded (Idx (Y x))]

/-- **With concrete bounds.** The loss is a fixed power of any bound `B` on the sizes. -/
theorem Connected.concrete (h : Connected δ top Good μ ν) (pos : 0 < δ) (lt : δ < 1)
    (hY : PSpace code fun a : Tabled δ top Good => Y a.sizes) :
    ∃ C : ℕ, ∀ (x : Sizes) (B S : ℕ) (ε : ℝ), Good x → 0 < x.u → x.t ≤ 2 ^ x.u → x.total ≤ B → 1 / 2 ^ 2 ^ x.u ≤ ε →
      (∀ w, 0 < w → w ≤ top → ∃ t ≤ x.t, DecisionHard (2 ^ (x.u * w)) (tableSize δ (x.u * w)) t (S + B ^ C) ε) →
      μ x ≈[S, (B : ℝ) ^ C * ε] ν x := by
  obtain ⟨N, hN, indist⟩ := Hybrid.indist h hY
  have total : PBound (fun a : Tabled δ top Good => enc a.sizes.total) fun a => a.sizes.total := PTime.pbound PTree.self
  have short := Tabled.code_induction (fun a : Tabled δ top Good => a)
    (P := fun e => PBound (fun a : Tabled δ top Good => enc a.sizes.total) fun a => (e a).size)
    (fun _ _ h h' => (h.add h').add (.const 1)) fun _ k le => ((total.pow k).of_le le).size_enc_nat
  obtain ⟨C, loss⟩ := (hN.pull_of_size _ short).exists_le_pow fun a =>
    (two_le_q a).trans (by rw [Tabled.q_eq, Sizes.total]; omega)
  refine ⟨C, fun x B S ε good hu weight below floor hard => ?_⟩
  choose! t few hard using hard
  let a : Tabled δ top Good := ⟨x, good, hu, t⟩
  have loss : N a ≤ B ^ C := (loss a).trans (Nat.pow_le_pow_left below C)
  refine (indist a S ε floor fun w ⟨hw, le⟩ => ?_).mono le_rfl
    (mul_le_mul_of_nonneg_right (by exact_mod_cast loss) (le_trans (by positivity) floor))
  rw [a.instance_eq pos lt hw le (few w hw le) weight DecisionHard]
  exact Indist.mono (hard w hw le) (Nat.add_le_add_left loss S) le_rfl

/-- **For circuits of polynomial size,** as in the proof of Corollary 10.4. -/
theorem Connected.polynomially (h : Connected δ top Good μ ν) (pos : 0 < δ) (lt : δ < 1)
    (hY : PSpace code fun a : Tabled δ top Good => Y a.sizes) (c : ℕ) :
    ∀ᶠ α in 𝓝[>] 0, Assumption δ α → Polynomially fun n S ε => ∀ x, Good x → x.Near c n → μ x ≈[S, ε] ν x := by
  obtain ⟨C, concrete⟩ := Connected.concrete h pos lt hY
  filter_upwards [eventually_few_summands δ c top] with α few assumption k
  obtain ⟨w₀, hard⟩ := eventually_atTop.1 (assumption (c * (k + c * C + 1)))
  obtain ⟨q₀, floor⟩ := eventually_atTop.1 (Negligible.inv_two_pow.abs_le_inv_pow (c * (k + c * C + 1)))
  filter_upwards [eventually_near c (w₀ + q₀ + 1), eventually_ge_atTop 2] with n large two x good near
  have large := large x near
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast one_le_two.trans two
  have beats {M : ℕ} (le : 2 ^ x.u ≤ M) : n ^ (k + c * C + 1) ≤ M ^ (c * (k + c * C + 1)) := by
    grw [near.le_digit, le, pow_mul]
  have beats' {M : ℕ} (le : 2 ^ x.u ≤ M) : 1 / (M : ℝ) ^ (c * (k + c * C + 1)) ≤ 1 / (n : ℝ) ^ (k + c * C + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast beats le)
  refine (concrete x (n ^ c) (n ^ k) (1 / (n : ℝ) ^ (k + c * C + 1)) good (by omega) near.weight near.small
    ((le_abs_self _).trans ((floor (2 ^ x.u) (le_trans (by omega) Nat.lt_two_pow_self.le)).trans (beats' le_rfl)))
    fun w hw le => ?_).mono le_rfl ?_
  · have long := Nat.le_mul_of_pos_right x.u hw
    have many := (Nat.pow_le_pow_right two_pos long).trans (length_le_tableSize pos lt _)
    obtain ⟨t, ht, hard⟩ := hard (x.u * w) (by omega)
    refine ⟨t, few x n w t near two le ht, Indist.mono hard (le_trans ?_ (beats many)) (beats' many)⟩
    exact add_le_pow_succ two (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)) (pow_mul n c C).ge
      (Nat.le_add_left _ _)
  · have eq : ((n ^ c : ℕ) : ℝ) ^ C * (1 / (n : ℝ) ^ (k + c * C + 1)) = 1 / ((n ^ k : ℕ) : ℝ) / n := by
      push_cast
      rw [pow_succ, pow_add, pow_mul]
      field_simp
    exact eq.trans_le (div_le_self (by positivity) hn)

end

/-! ## Algorithms -/

theorem sampled_planted {β : Type} {e : β → Tree} {L M t : β → ℕ} (hL : PTime e L) (hM : PTime e M) (ht : PTime e t) :
    PApprox e fun b => planted (L b) (M b) (t b) := by
  unfold planted withSolution syndromeDecoding
  ptime

theorem UniformAssumption.sampledAndHard (h : UniformAssumption δ α) (pos : 0 < δ) (lt : δ < 1) :
    ∃ t : ℕ → ℕ, (∀ᶠ w in atTop, t w ≤ (tableSize δ w : ℝ) ^ α) ∧
      SampledAndHard (fun w => planted (2 ^ w) (tableSize δ w) (t w)) fun _ => unif _ := by
  obtain ⟨t, ht, few, hard⟩ := h
  -- The attacker reads the sizes off its input.
  have hL : PTime (ext enc fun w => Instance (2 ^ w) (tableSize δ w)) fun p => 2 ^ p.1 := .of_listed_fin PTime.var.snd.listed
  have hM : PTime (ext enc fun w => Instance (2 ^ w) (tableSize δ w)) fun p => tableSize δ p.1 :=
    .of_listed_fin (PTime.app _ (fun p => ⟨0, Nat.two_pow_pos _⟩) PTime.var.fst.rows (PTime.finMk (.const 0))).listed
  have ht := ht.ptime PTime.self.weaken hL.pbound
  refine ⟨t, few, hL, sampled_planted hL hM ht, .unif ((PUniform.matrix (.fin hL) (.fin hM) .bit).prod (.str hL)),
    fun A hA j => (hard A hA j).mono fun w small => small.trans (one_div_le_one_div_of_le (by positivity) ?_)⟩
  exact_mod_cast Nat.pow_le_pow_left (length_le_tableSize pos lt w) j

/-- **For algorithms without advice,** as in the proof of Corollary 10.5. The sizes need not even be computable. -/
theorem Connected.uniformly (h : Connected δ top Good μ ν) (pos : 0 < δ) (lt : δ < 1) (c : ℕ) :
    ∀ᶠ α in 𝓝[>] 0, UniformAssumption δ α → ∀ x : ℕ → Sizes, (∀ n, Good (x n)) → (∀ n, 0 < (x n).u) →
      (∀ᶠ n in atTop, (x n).Near c n) → LogIndistinguishable (fun n => μ (x n)) fun n => ν (x n) := by
  filter_upwards [eventually_few_summands δ c top] with α few assumption x good hu near
  obtain ⟨t, ht, hard⟩ := assumption.sampledAndHard pos lt
  obtain ⟨w₀, ht⟩ := eventually_atTop.1 ht
  let a (n : ℕ) : Tabled δ top Good := ⟨x n, good n, hu n, fun w => t ((x n).u * w)⟩
  have total : PolyBounded fun n => (x n).total := polyBounded_iff_eventually.2 ⟨c, near.mono fun _ h => h.small⟩
  refine Hybrid.logIndistinguishable h a
    (Tabled.code_induction a (fun _ _ => .node) fun _ k le => .nat ((total.pow k).mono le))
    (Negligible.inv_two_pow.comp (near.mono fun _ h => h.le_digit)) fun w ⟨hw, le⟩ => ?_
  have long (n) := Nat.le_mul_of_pos_right (x n).u hw
  refine hard.logIndistinguishable (fun n => (x n).u * w) c
    (near.mono fun n h => h.le_digit.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos (long n)) c)) ?_
  filter_upwards [near, eventually_near c w₀, eventually_ge_atTop 2] with n near large two
  have same := (a n).instance_eq (β := Law Tree) pos lt hw le
    (few _ n w _ near two le (ht _ ((large _ near).trans (long n)))) near.weight
  exact ⟨same fun L M t => (planted L M t).map enc, same fun L M _ => (unif (Instance L M)).map enc⟩

end PlantedXor
