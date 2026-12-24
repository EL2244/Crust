import Theorems.BinaryField.Polynomials
import Theorems.Sp800186.NormalBasis
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.IntervalCases

/-!
G.3 and 3.3 for the four fields. The top row of Δ is the Gaussian period of a root of unity `γ`, which is given by a
polynomial `g` over the field. The powers of `γ` are computed modulo `g`, as lists of coefficients, the highest first.
-/
namespace Standards.Sp800186
open Spaced Polynomial

section
variable (mul : ℕ → ℕ → ℕ) (M : ℕ)

private def shift {α : Type} (t : ℕ) : List ℕ → List ℕ → (List ℕ → α) → α
  | c :: cs, g :: gs, k => seq (Nat.xor c (mul t g)) fun x => shift t cs gs fun l => k (x :: l)
  | [], g :: _, k => seq (mul t g) fun x => k [x]
  | _, [], k => k []

private def sum {α : Type} : List ℕ → List ℕ → (List ℕ → α) → α
  | a :: as, b :: bs, k => seq (Nat.xor a b) fun x => sum as bs fun l => k (x :: l)
  | _, _, k => k []

private def isConst (y : ℕ) : List ℕ → Bool
  | [] => false
  | [x] => Nat.beq (Nat.land x M) (Nat.land y M)
  | x :: xs => Nat.beq (Nat.land x M) (Nat.land 0 M) && isConst y xs

/-- `k` steps. The state is `γ^n` and the sum of the `γ^j` with `j < n` in `J`. -/
private def powers (g J : List ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | 0, _, s, a => (s, a)
  | _ + 1, _, [], a => ([], a)
  | k + 1, n, t :: cs, a => seq (n + 1) fun n' => shift mul t cs g fun s =>
    cond (J.contains n) (sum a (t :: cs) fun a => powers g J k n' s a) (powers g J k n' s a)

/-- `b` times `k` steps. -/
private def blocks (g J : List ℕ) (k : ℕ) : ℕ → ℕ → List ℕ × List ℕ → List ℕ × List ℕ
  | 0, _, x => x
  | b + 1, n, (s, a) => seq (n + k) fun n' => blocks g J k b n' (powers mul g J k n s a)

/-- The sum of the `β^(2^i)` over the bits of `x`, the highest first. -/
private def value (x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | k + 1, β, a => seq (mul β β) fun β' => seq (cond (x.testBit k) (Nat.xor a β) a) fun a => value x k β' a
end

variable {m : ℕ} {r : BitVec m} [Fact (Irreducible (modulus r))] {L : Type} [Field L] (ι : GF2 m r →+* L) (γ : L)

private inductive Ev : List ℕ → ℕ → L → Prop
  | nil : Ev [] 0 0
  | cons {x a xs n v} : Has x a → Ev xs n v → Ev (x :: xs) (n + 1) (ι a * γ ^ n + v)

variable {ι γ} {mul : ℕ → ℕ → ℕ} (hmul : ∀ {u v} {a b : GF2 m r}, Has u a → Has v b → Has (mul u v) (a * b))

include hmul in
private theorem shift_ev {t a cs gs n v w} (ht : Has t a) (hc : Ev ι γ cs n v) (hg : Ev ι γ gs (n + 1) w) :
    ∃ l, Ev ι γ l (n + 1) (γ * v + ι a * w) ∧ ∀ k : List ℕ → List ℕ × List ℕ, shift mul t cs gs k = k l := by
  induction hc generalizing gs w with
  | nil =>
    obtain _ | ⟨hx, ⟨⟩⟩ := hg
    exact ⟨_, by simpa using Ev.cons (ι := ι) (γ := γ) (hmul ht hx) .nil, fun k => seq_eq ..⟩
  | cons hc _ ih =>
    obtain _ | ⟨hx, hg⟩ := hg
    obtain ⟨l, hl, e⟩ := ih hg
    exact ⟨_, by convert Ev.cons (hc.xor (hmul ht hx)) hl using 1; simp; ring, fun k => (seq_eq ..).trans (e _)⟩

private theorem sum_ev {as bs n v w} (ha : Ev ι γ as n v) (hb : Ev ι γ bs n w) :
    ∃ l, Ev ι γ l n (v + w) ∧ ∀ k : List ℕ → List ℕ × List ℕ, sum as bs k = k l := by
  induction ha generalizing bs w with
  | nil => cases hb; exact ⟨_, by simpa using Ev.nil, fun _ => rfl⟩
  | cons hx _ ih =>
    obtain _ | ⟨hy, hb⟩ := hb
    obtain ⟨l, hl, e⟩ := ih hb
    exact ⟨_, by convert Ev.cons (hx.xor hy) hl using 1; simp; ring, fun k => (seq_eq ..).trans (e _)⟩

private theorem isConst_ev {y b xs n v} (hy : Has y b) (h : Ev ι γ xs n v) (e : isConst (mask m) y xs) : v = ι b := by
  induction h with
  | nil => cases e
  | cons hx h ih =>
    cases h with
    | nil => simp [(hx.eq_iff hy).1 e]
    | cons => simp only [isConst, Bool.and_eq_true] at e; rw [(hx.eq_iff .zero).1 e.1, ih e.2]; simp

variable (ι γ) in
private def State (J : List ℕ) (d n : ℕ) (x : List ℕ × List ℕ) : Prop :=
  Ev ι γ x.1 (d + 1) (γ ^ n) ∧ Ev ι γ x.2 (d + 1) (∑ j ∈ Finset.range n with j ∈ J, γ ^ j)

include hmul in
private theorem powers_ev {g J d} (hg : Ev ι γ g (d + 1) (γ ^ (d + 1))) (k n s a) (h : State ι γ J d n (s, a)) :
    State ι γ J d (n + k) (powers mul g J k n s a) := by
  induction k generalizing n s a with
  | zero => exact h
  | succ k ih =>
    obtain ⟨hs, ha⟩ := h
    generalize hv : γ ^ n = v at hs
    have hs' := hs
    obtain _ | ⟨ht, hc⟩ := hs
    obtain ⟨l, hl, e₁⟩ := shift_ev @hmul ht hc hg
    obtain ⟨l', hl', e₂⟩ := sum_ev ha hs'
    simp only [powers, seq_eq, e₁, e₂]
    rw [← add_assoc, add_right_comm]
    rw [add_comm (γ * _), pow_succ', mul_left_comm, ← mul_add, ← hv, ← pow_succ'] at hl
    by_cases hJ : n ∈ J <;> simp only [List.contains_eq_mem, hJ, decide_true, decide_false, cond] <;>
      refine ih _ _ _ ⟨hl, ?_⟩ <;> simp only [Finset.range_add_one, Finset.filter_insert, hJ, ite_true, ite_false]
    · rwa [Finset.sum_insert (by simp), add_comm (γ ^ n), hv]
    · exact ha

include hmul in
private theorem blocks_ev {g J d} (hg : Ev ι γ g (d + 1) (γ ^ (d + 1))) (k b n x) (h : State ι γ J d n x) :
    State ι γ J d (n + b * k) (blocks mul g J k b n x) := by
  induction b generalizing n x with
  | zero => simpa [blocks]
  | succ b ih =>
    rw [blocks, seq_eq, show n + (b + 1) * k = n + k + b * k by ring]
    exact ih _ _ (powers_ev @hmul hg _ _ _ _ h)

include hmul in
private theorem value_has (x k : ℕ) {β a} {β' a' : GF2 m r} (hβ : Has β β') (ha : Has a a') :
    Has (value mul x k β a) (a' + ∑ i ∈ Finset.range k, if x.testBit (k - 1 - i) then β' ^ 2 ^ i else 0) := by
  induction k generalizing β a β' a' with
  | zero => simpa [value]
  | succ k ih =>
    have : Has (cond (x.testBit k) (Nat.xor a β) a) (a' + if x.testBit k then β' else 0) := by
      cases x.testBit k; exacts [by simpa, ha.xor hβ]
    simp only [value, seq_eq]
    convert ih (hmul hβ hβ) this using 1
    rw [Finset.sum_range_succ', add_assoc, add_comm (ite ..)]
    simp [mul_pow, pow_succ 2, pow_mul, sq, Nat.sub_sub, add_comm 1]

omit [Fact (Irreducible (modulus r))] in
private def isElement (β : GF2 m r) (x : BitVec m) (a : GF2 m r) : Bool :=
  seq (mask m) fun M => seq (11 * m) fun w => seq (spread r.toNat m) fun r => seq (spread β.val m) fun β =>
  seq x.toNat fun x => Nat.beq (Nat.land (value (Spaced.mul M w r) x m β 0) M) (Nat.land (spread a.val m) M)

private theorem element_eq (fits : Fits r) {β a : GF2 m r} {x} (h : isElement β x a) : element β (bitsMsb x) = a := by
  simp only [isElement, seq_eq] at h
  rw [← ((value_has (Has.mul fits) x.toNat m (.spread β) .zero).eq_iff (.spread a)).1 h, zero_add, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by simp [bitsMsb, bitsLsb, BitVec.getElem_eq_testBit_toNat]

omit [Fact (Irreducible (modulus r))] in
private def isPeriod (B : NormalBasis m) (β : GF2 m r) (g : List (GF2 m r)) : Bool :=
  seq (mask m) fun M => seq (11 * m) fun w => seq (spread r.toNat m) fun r =>
  let powers := blocks (Spaced.mul M w r) (g.map fun c => spread c.val m) ((List.range B.T).map (B.u ^ · % B.p))
  match powers m B.T 1 (powers 1 1 0 (.replicate (g.length - 1) 0 ++ [1], .replicate g.length 0)) with
  | (s, a) => isConst M 1 s && isConst M (spread β.val m) a

private theorem mul_of_isPeriod [NeZero m] (fits : Fits r) {B : NormalBasis m} (h : B.Exists) {β : GF2 m r} (g : List (GF2 m r))
    (nodup : ((List.range B.T).map (B.u ^ · % B.p)).Nodup) (hg : g ≠ []) (e : isPeriod B β g) (a b) :
    element β (B.mul a b) = element β a * element β b := by
  let ι := algebraMap (GF2 m r) (AlgebraicClosure (GF2 m r))
  obtain ⟨P, deg, ev⟩ : ∃ P : (GF2 m r)[X], P.degree < g.length ∧
      ∀ γ, Ev ι γ (g.map fun c => spread c.val m) g.length (aeval γ P) := by
    clear nodup hg e
    induction g with
    | nil => exact ⟨0, by simp, fun _ => by simpa using .nil⟩
    | cons c g ih =>
      obtain ⟨P, deg, ev⟩ := ih
      exact ⟨C c * X ^ g.length + P, (degree_add_le ..).trans_lt (max_lt ((degree_C_mul_X_pow_le ..).trans_lt
        (by exact_mod_cast Nat.lt_succ_self _)) (deg.trans (by exact_mod_cast Nat.lt_succ_self _))),
        fun γ => by simpa using .cons (.spread c) (ev γ)⟩
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (GF2 m r)) (X ^ g.length - P) (by
    rw [degree_sub_eq_left_of_degree_lt (by simpa), degree_X_pow]; simpa)
  have zeros (n : ℕ) {l k v} (h : Ev ι γ l k v) : Ev ι γ (.replicate n 0 ++ l) (k + n) v := by
    induction n with
    | zero => exact h
    | succ n ih => simpa [List.replicate_succ, ← add_assoc] using Ev.cons .zero ih
  simp only [isPeriod, seq_eq] at e
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_one.2 (List.length_pos_iff.2 hg)
  have hg : Ev ι γ (g.map fun c => spread c.val m) (d + 1) (γ ^ (d + 1)) := by convert ev γ <;> [exact hd.symm; simpa [sub_eq_zero, hd] using hγ]
  have := blocks_ev (Has.mul fits) hg m B.T 1 _ (blocks_ev (J := (List.range B.T).map (B.u ^ · % B.p)) (Has.mul fits) hg 1 1 0
    (.replicate (g.length - 1) 0 ++ [1], .replicate g.length 0)
    ⟨by convert zeros (g.length - 1) (.cons (.one (GF2.pos r)) .nil) using 1 <;> [omega; simp],
     by simpa [hd] using zeros (d + 1) .nil⟩)
  generalize blocks .. = x at this e
  rw [Bool.and_eq_true] at e
  rw [add_comm] at this
  have one : γ ^ B.p = 1 := (isConst_ev (.one (GF2.pos r)) this.1 e.1).trans ι.map_one
  have per := isConst_ev (.spread β) this.2 e.2
  have : B.period γ = ι β := by
    rw [← per, show Finset.filter _ _ = ((List.range B.T).map (B.u ^ · % B.p)).toFinset by
      ext; simp; rintro _ _ rfl; exact Nat.le_of_lt_succ (Nat.mod_lt _ h.1.pos), List.sum_toFinset _ nodup, List.map_map]
    exact Finset.sum_congr rfl fun _ _ => pow_eq_pow_mod _ one
  have map (a : Vector Bool m) : ι (element β a) = element (B.period γ) a := by simp [element, this, apply_ite ι]
  exact ι.injective (by rw [map_mul, map, map, map, NormalBasis.element_mul h one])

private theorem exists_basis (B : NormalBasis m) (hm : m.Prime) (hp : B.p.Prime) (h : 2 ^ B.T % B.p ≠ 1) : B.Exists := by
  have := Fact.mk hm; have := Fact.mk hp
  refine ⟨hp, orderOf_eq_prime ?_ fun e => h ?_⟩
  · rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one fun e => by
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 _).1 e)
      have := B.parity; have := Nat.mul_mod B.T m 2; simp only [NormalBasis.p] at *; grind
  · rw [← Nat.mod_eq_of_lt hp.one_lt, ← ZMod.natCast_eq_natCast_iff']; exact_mod_cast e

/-- 3.1.3: no smaller type has a prime `p`. -/
theorem least_T : ∀ c ∈ [(163, F163.T), (233, F233.T), (283, F283.T), (409, F409.T), (571, F571.T)],
    ∀ T < c.2, ¬(T * c.1 + 1).Prime := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, F163.T, F233.T, F283.T, F409.T,
    F571.T]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro T _ <;> interval_cases T <;> norm_num

private theorem ones : bitsMsb (.allOnes m) = .replicate m true := by ext; simp [bitsMsb, bitsLsb]

theorem F163.exists_basis : F163.normalBasis.Exists :=
  Sp800186.exists_basis _ (by norm_num) (show Nat.Prime 653 by norm_num) (by decide +kernel)

theorem F163.element_mul : ∀ a b, element topRow (normalBasis.mul a b) = element topRow a * element topRow b :=
  mul_of_isPeriod (by decide +kernel) exists_basis
    [0x715169c109c612e390d347c748342bcd3b02a0bef#163,
     0x3e37c07fb82820838ed22a1c86a89a1e40287b102#163,
     0x715169c109c612e390d347c748342bcd3b02a0bef#163,
     0x1#163]
    (by decide +kernel) (List.cons_ne_nil _ _) (by decide +kernel)

theorem F163.inverse : Inverse normalBasis secondToLastRow topRow :=
  inverse_of_mul (by decide) element_mul (element_eq (by decide +kernel) (by decide +kernel))
    (ones ▸ element_eq (by decide +kernel) (by decide +kernel))

theorem F163.normal_values : K163.normalG.map (element topRow) (element topRow) = K163.G ∧
    element topRow B163.normalb = B163.b ∧ B163.normalG.map (element topRow) (element topRow) = B163.G := by
  simp only [K163.normalG, B163.normalb, B163.normalG, Prod.map]
  refine ⟨Prod.ext ?_ ?_, ?_, Prod.ext ?_ ?_⟩ <;> exact element_eq (by decide +kernel) (by decide +kernel)

theorem F233.exists_basis : F233.normalBasis.Exists :=
  Sp800186.exists_basis _ (by norm_num) (show Nat.Prime 467 by norm_num) (by decide +kernel)

theorem F233.element_mul : ∀ a b, element topRow (normalBasis.mul a b) = element topRow a * element topRow b :=
  mul_of_isPeriod (by decide +kernel) exists_basis
    [0x1499e398ac5d79e368559b35ca49bb7305da6c0390bcf9e2300253203c9#233,
     0x1#233]
    (by decide +kernel) (List.cons_ne_nil _ _) (by decide +kernel)

theorem F233.inverse : Inverse normalBasis secondToLastRow topRow :=
  inverse_of_mul (by decide) element_mul (element_eq (by decide +kernel) (by decide +kernel))
    (ones ▸ element_eq (by decide +kernel) (by decide +kernel))

theorem F233.normal_values : K233.normalG.map (element topRow) (element topRow) = K233.G ∧
    element topRow B233.normalb = B233.b ∧ B233.normalG.map (element topRow) (element topRow) = B233.G := by
  simp only [K233.normalG, B233.normalb, B233.normalG, Prod.map]
  refine ⟨Prod.ext ?_ ?_, ?_, Prod.ext ?_ ?_⟩ <;> exact element_eq (by decide +kernel) (by decide +kernel)

theorem F283.exists_basis : F283.normalBasis.Exists :=
  Sp800186.exists_basis _ (by norm_num) (show Nat.Prime 1699 by norm_num) (by decide +kernel)

theorem F283.element_mul : ∀ a b, element topRow (normalBasis.mul a b) = element topRow a * element topRow b :=
  mul_of_isPeriod (by decide +kernel) exists_basis
    [0x138e16e25328faa6d014bb3b2ec3c958773ddf3d2ed7f2e5ba8c99e491a52889d36900c#283,
     0x1#283]
    (by decide +kernel) (List.cons_ne_nil _ _) (by decide +kernel)

theorem F283.inverse : Inverse normalBasis secondToLastRow topRow :=
  inverse_of_mul (by decide) element_mul (element_eq (by decide +kernel) (by decide +kernel))
    (ones ▸ element_eq (by decide +kernel) (by decide +kernel))

theorem F283.normal_values : K283.normalG.map (element topRow) (element topRow) = K283.G ∧
    element topRow B283.normalb = B283.b ∧ B283.normalG.map (element topRow) (element topRow) = B283.G := by
  simp only [K283.normalG, B283.normalb, B283.normalG, Prod.map]
  refine ⟨Prod.ext ?_ ?_, ?_, Prod.ext ?_ ?_⟩ <;> exact element_eq (by decide +kernel) (by decide +kernel)

theorem F409.exists_basis : F409.normalBasis.Exists :=
  Sp800186.exists_basis _ (by norm_num) (show Nat.Prime 1637 by norm_num) (by decide +kernel)

theorem F409.element_mul : ∀ a b, element topRow (normalBasis.mul a b) = element topRow a * element topRow b :=
  mul_of_isPeriod (by decide +kernel) exists_basis
    [0xdfa06be206aa97b7a41fffb9b0c55f8f048062fbe8381b4248adf92912ccc8e3f91a24e1cfb3950532b988971c23042e85708d#409,
     0x12831a7f7eef681c63200324cce6f6c93af0748f34d964a152e12f8c639d68da89b4b12c0dcb806b8d49c79c47b66019c77f541#409,
     0xdfa06be206aa97b7a41fffb9b0c55f8f048062fbe8381b4248adf92912ccc8e3f91a24e1cfb3950532b988971c23042e85708d#409,
     0x1#409]
    (by decide +kernel) (List.cons_ne_nil _ _) (by decide +kernel)

theorem F409.inverse : Inverse normalBasis secondToLastRow topRow :=
  inverse_of_mul (by decide) element_mul (element_eq (by decide +kernel) (by decide +kernel))
    (ones ▸ element_eq (by decide +kernel) (by decide +kernel))

theorem F409.normal_values : K409.normalG.map (element topRow) (element topRow) = K409.G ∧
    element topRow B409.normalb = B409.b ∧ B409.normalG.map (element topRow) (element topRow) = B409.G := by
  simp only [K409.normalG, B409.normalb, B409.normalG, Prod.map]
  refine ⟨Prod.ext ?_ ?_, ?_, Prod.ext ?_ ?_⟩ <;> exact element_eq (by decide +kernel) (by decide +kernel)

theorem F571.exists_basis : F571.normalBasis.Exists :=
  Sp800186.exists_basis _ (by norm_num) (show Nat.Prime 5711 by norm_num) (by decide +kernel)

theorem F571.element_mul : ∀ a b, element topRow (normalBasis.mul a b) = element topRow a * element topRow b :=
  mul_of_isPeriod (by decide +kernel) exists_basis
    [0x46f20821edf989cb7c707d778e8f27783cecbf4b2a3eef854d7895336b37053ea8e94fc648b6596080e08820609d8a0a4610a6cad7ba6951f3c7404e5250b53f824c28732c085e9#571]
    (by decide +kernel) (List.cons_ne_nil _ _) (by decide +kernel)

theorem F571.inverse : Inverse normalBasis secondToLastRow topRow :=
  inverse_of_mul (by decide) element_mul (element_eq (by decide +kernel) (by decide +kernel))
    (ones ▸ element_eq (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 2000 in
theorem F571.normal_values : K571.normalG.map (element topRow) (element topRow) = K571.G ∧
    element topRow B571.normalb = B571.b ∧ B571.normalG.map (element topRow) (element topRow) = B571.G := by
  simp only [K571.normalG, B571.normalb, B571.normalG, Prod.map]
  refine ⟨Prod.ext ?_ ?_, ?_, Prod.ext ?_ ?_⟩ <;> exact element_eq (by decide +kernel) (by decide +kernel)

end Standards.Sp800186
