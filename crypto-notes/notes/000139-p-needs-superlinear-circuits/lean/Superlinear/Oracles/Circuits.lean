import Superlinear.Oracles.Runs

/-! # Signed oracle circuits (Definition 17.1 and Lemma 17.2)

An oracle circuit is a signed sum over the questions and answers of all its calls, with one further factor for each
call. Its norm stays bounded when the oracle is replaced by arbitrary kernels of norm 1, a different one at each call.
This matters because the oracle will be replaced by an approximation, and a wrong answer to one call may become the
question of another.

In the paper a circuit computes the questions and answers from the summation variables. Here they are summation
variables themselves, which is paid for by the price of a call. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {O : Oracle} {α β γ δ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {s t c c' M : ℕ}

/-! ## Signed sums with calls -/

/-- A kernel in place of the oracle at each of the calls `ι`. -/
abbrev Answers (O : Oracle) (ι : Type) : Type := ι → O.In → O.Out → ℝ

/-- `V K x` is a sum over a question and an answer `q i` for each call `i`. A term is a signed sum of size `s`, times
the weight that the kernel `K i` gives to `q i` for each `i`. The paper writes `P[K]` for `V K`. -/
def Multilinear [Bits γ] (V : Answers O ι → γ → ℝ) (s : ℕ) : Prop :=
  ∃ core : γ × (ι → O.In × O.Out) → ℝ, IsSignedSum core s ∧
    ∀ K x, V K x = ∑ q, core (x, q) * ∏ i, K i (q i).1 (q i).2

namespace Multilinear
variable [Bits γ] [Bits δ] {V : Answers O ι → γ → ℝ}

/-- A signed sum makes no calls. -/
theorem of_signedSum {w : γ → ℝ} (h : IsSignedSum w s) : Multilinear (fun (_ : Answers O Empty) x => w x) s :=
  ⟨_, h.comp (Circ.fst Circ.id), fun K x => by simp⟩

/-- A single call tests that its question and answer are the given pair. -/
theorem call : Multilinear (fun (K : Answers O Unit) (p : O.In × O.Out) => K () p.1 p.2)
    (2 * (len O.In + len O.Out)) := by
  have asks : HasCirc (fun p : (O.In × O.Out) × (Unit → O.In × O.Out) => p.2 () = p.1)
    (2 * (len O.In + len O.Out)) := by gates
  refine ⟨_, .test asks, fun K x => ?_⟩
  rw [← (Equiv.funUnique Unit _).symm.sum_comp]
  exact (sum_ind_eq x fun p => K () p.1 p.2).symm.trans (sum_congr rfl fun p _ => by rw [Fintype.prod_unique]; rfl)

/-- Gates prepare the input. -/
theorem comp (h : Multilinear V s) (f : δ → γ) (circuit : HasCirc f t := by gates) :
    Multilinear (fun K x => V K (f x)) (s + t) := by
  obtain ⟨core, cheap, value⟩ := h
  exact ⟨fun p => core (f p.1, p.2), cheap.comp (by gates), fun K x => value K _⟩

theorem mul_signedSum {w : γ → ℝ} (h : Multilinear V s) (hw : IsSignedSum w t) :
    Multilinear (fun K x => V K x * w x) (s + t + 2) := by
  obtain ⟨core, cheap, value⟩ := h
  refine ⟨fun p => core p * w p.1, cheap.mul (hw.comp (Circ.fst Circ.id)), fun K x => ?_⟩
  simp only [value, sum_mul]
  exact sum_congr rfl fun q _ => by ring

/-- Summing over part of the input, and dividing by at most the number of terms. -/
theorem sum_div [Strings β] [Fintype β] {V : Answers O ι → γ × β → ℝ} (h : Multilinear V s) {e : ℕ} (he : e ≤ len β) :
    Multilinear (fun K x => (∑ y, V K (x, y)) / 2 ^ e) (s + len β) := by
  obtain ⟨core, cheap, value⟩ := h
  have wiring : HasCirc (fun p : (γ × (ι → O.In × O.Out)) × β => ((p.1.1, p.2), p.1.2)) 0 := by gates
  refine ⟨_, (cheap.comp wiring).sum_div he, fun K x => ?_⟩
  simp only [value, Finset.sum_div, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun y _ => by ring

/-- A product makes the calls of both factors. -/
theorem mul {V' : Answers O κ → γ → ℝ} (h : Multilinear V s) (h' : Multilinear V' t) :
    Multilinear (fun (K : Answers O (ι ⊕ κ)) x => V (fun i => K (.inl i)) x * V' (fun i => K (.inr i)) x)
      (s + t + 2) := by
  obtain ⟨core, cheap, value⟩ := h
  obtain ⟨core', cheap', value'⟩ := h'
  have left : HasCirc (fun p : γ × (ι ⊕ κ → O.In × O.Out) => (p.1, fun i => p.2 (.inl i))) 0 := by gates
  have right : HasCirc (fun p : γ × (ι ⊕ κ → O.In × O.Out) => (p.1, fun i => p.2 (.inr i))) 0 := by gates
  refine ⟨_, (cheap.comp left).mul (cheap'.comp right), fun K x => ?_⟩
  simp only [value, value']
  rw [sum_mul_sum, ← Fintype.sum_prod_type', ← (Equiv.sumArrowEquivProdArrow ι κ _).sum_comp]
  refine sum_congr rfl fun q _ => ?_
  rw [Fintype.prod_sum_type]
  exact mul_mul_mul_comm _ _ _ _

/-- Each of many copies makes its own calls. -/
theorem prod (h : Multilinear V s) (κ : Type) [Fintype κ] [DecidableEq κ] :
    Multilinear (fun (K : Answers O (κ × ι)) (x : κ → γ) => ∏ k, V (fun i => K (k, i)) (x k))
      (Fintype.card κ * (s + 2)) := by
  obtain ⟨core, cheap, value⟩ := h
  have wiring (k : κ) :
      HasCirc (fun p : (κ → γ) × (κ × ι → O.In × O.Out) => (p.1 k, fun i => p.2 (k, i))) 0 := by gates
  refine ⟨_, IsSignedSum.prod univ fun k _ => cheap.comp (wiring k), fun K x => ?_⟩
  simp only [value]
  rw [Fintype.prod_sum, ← (Equiv.curry κ ι _).sum_comp]
  refine sum_congr rfl fun q _ => ?_
  rw [Fintype.prod_prod_type, prod_mul_distrib]
  rfl

/-- A Fourier coefficient is an average, with a character as a further factor. -/
theorem transform [Strings β] [Fintype β] {V : Answers O ι → γ × β → ℝ} (h : Multilinear V s) :
    Multilinear (fun K (p : γ × β) => coefficient (fun z => V K (p.1, z)) p.2) (s + 2 * len β + 2 + len β) := by
  have sign : IsSignedSum (fun p : (γ × β) × β => character p.1.2 p.2) (2 * len β) :=
    (isSignedSum_character (Circ.snd (Circ.fst Circ.id)) (Circ.snd Circ.id)).mono (by omega)
  have term := (h.comp (t := 0) fun p : (γ × β) × β => (p.1.1, p.2)).mul_signedSum sign
  simpa only [coefficient, ex_unif, card_strings, Nat.cast_pow, Nat.cast_ofNat, Nat.add_zero] using term.sum_div le_rfl

end Multilinear

/-! ## Oracle circuits -/

variable [Strings α] [Strings β] [Strings γ] [Strings δ]

/-- **Definition 17.1.** An oracle circuit for the kernel `F` whose gates, calls and norm each cost at most `c`. -/
structure OracleCircuit (O : Oracle) (F : α → β → ℝ) (c : ℕ) : Type 1 where
  /-- The calls, which the paper names oracle gates. -/
  Call : Type
  [finiteCalls : Fintype Call]
  [distinctCalls : DecidableEq Call]
  /-- The value at an input and an output, when the calls are answered by the given kernels. -/
  value : Answers O Call → α × β → ℝ
  /-- The paper's circuit size. -/
  size : ℕ
  /-- The paper's norm exponent. -/
  exponent : ℕ
  multilinear : Multilinear value size
  /-- The paper's (Norm bound). -/
  norm_le : ∀ K, (∀ i, NormLE (K i) 1) → NormLE (fun x y => value K (x, y)) (2 ^ exponent)
  /-- With the true oracle at each call, the value is `F`. -/
  correct : ∀ x y, F x y = value (fun _ => O.kernel) (x, y)
  size_le : size + len β + 2 ≤ c
  calls_le : O.price * Fintype.card Call ≤ c
  exponent_le : O.guessPrice * exponent ≤ c

attribute [instance] OracleCircuit.finiteCalls OracleCircuit.distinctCalls

theorem len_le_of_injective {g : γ → β} (h : Function.Injective g) : len γ ≤ len β := by
  have := @Fintype.ofFinite β (finite_strings β)
  have := @Fintype.ofFinite γ (finite_strings γ)
  have le := Fintype.card_le_of_injective g h
  rw [card_strings, card_strings] at le
  exact (Nat.pow_le_pow_iff_right (by omega)).1 le

/-- By Parseval's identity, the products of the Fourier coefficients of two bounded functions have a bounded sum,
although there are exponentially many of them. -/
theorem sum_abs_coefficient_mul_le [Fintype β] {f g : β → ℝ} {a : ℝ} (hf : ∀ z, |f z| ≤ a) (hg : ∀ z, |g z| ≤ a) :
    ∑ y, |coefficient f y * coefficient g y| ≤ a ^ 2 := by
  have energy {f : β → ℝ} (bounded : ∀ z, |f z| ≤ a) : ∑ y, coefficient f y ^ 2 ≤ a ^ 2 := by
    rw [parseval]
    exact Law.ex_le_const _ fun z => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (bounded z) 2
  calc _ ≤ √(∑ y, coefficient f y ^ 2) * √(∑ y, coefficient g y ^ 2) := by
        simpa only [abs_mul, sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt univ (|coefficient f ·|) (|coefficient g ·|)
    _ ≤ a ^ 2 := by grw [energy hf, energy hg, Real.mul_self_sqrt (sq_nonneg a)]

/-! ## The rules of Lemma 17.2 -/

namespace OracleCircuit
variable {F G : α → β → ℝ}

/-- The same circuit, for an equal kernel and a larger cost. -/
def finish (P : OracleCircuit O F c) (eq : ∀ x y, G x y = F x y) (le : c ≤ c') : OracleCircuit O G c' :=
  { P with
    correct := fun x y => (eq x y).trans (P.correct x y)
    size_le := P.size_le.trans le
    calls_le := P.calls_le.trans le
    exponent_le := P.exponent_le.trans le }

/-- The same circuit, at a larger cost. -/
def le (P : OracleCircuit O F c) (le : c ≤ c') : OracleCircuit O F c' := P.finish (fun _ _ => rfl) le

/-- One call. -/
def oracle : OracleCircuit O O.kernel O.price where
  Call := Unit
  value K p := K () p.1 p.2
  size := 2 * (len O.In + len O.Out)
  exponent := 0
  multilinear := .call
  norm_le K unit := by simpa using unit ()
  correct _ _ := rfl
  size_le := by have := O.short; omega
  calls_le := by simp
  exponent_le := by simp

/-- Rule (a): no calls. -/
def signedSum (h : IsSignedSum (fun p : α × β => F p.1 p.2) s) (norm : NormLE F (2 ^ M)) :
    OracleCircuit O F (s + len β + 2 + O.guessPrice * M) where
  Call := Empty
  value _ p := F p.1 p.2
  size := s
  exponent := M
  multilinear := .of_signedSum h
  norm_le _ _ := norm
  correct _ _ := rfl
  size_le := by omega
  calls_le := by simp
  exponent_le := by omega

/-- Rule (b): substitution. -/
def substitute (P : OracleCircuit O F c) {f : γ → α} {g : δ → β} (hf : HasCirc f t) (hg : HasCirc g 0)
    (injective : Function.Injective g) : OracleCircuit O (fun x y => F (f x) (g y)) (c + t) where
  Call := P.Call
  value K p := P.value K (f p.1, g p.2)
  size := P.size + t
  exponent := P.exponent
  multilinear := P.multilinear.comp fun p : γ × δ => (f p.1, g p.2)
  norm_le K unit := (P.norm_le K unit).comp f injective
  correct _ _ := P.correct _ _
  size_le := by linarith [P.size_le, len_le_of_injective injective]
  calls_le := Nat.le_add_right_of_le P.calls_le
  exponent_le := Nat.le_add_right_of_le P.exponent_le

/-- Rule (c): composition. The intermediate result becomes a summation variable. -/
def bind [Fintype β] {H : α × β → γ → ℝ} (P : OracleCircuit O F c) (Q : OracleCircuit O H c') :
    OracleCircuit O (fun x z => ∑ y, F x y * H (x, y) z) (c + c') where
  Call := P.Call ⊕ Q.Call
  value K p := ∑ y, P.value (fun i => K (.inl i)) (p.1, y) * Q.value (fun i => K (.inr i)) ((p.1, y), p.2)
  size := P.size + Q.size + 2 + len β
  exponent := P.exponent + Q.exponent
  multilinear := by
    have first := P.multilinear.comp (t := 0) fun p : (α × γ) × β => (p.1.1, p.2)
    have second := Q.multilinear.comp (t := 0) fun p : (α × γ) × β => ((p.1.1, p.2), p.1.2)
    simpa only [pow_zero, div_one, Nat.add_zero] using (first.mul second).sum_div (Nat.zero_le _)
  norm_le K unit := by
    rw [pow_add]
    exact (P.norm_le _ fun i => unit (.inl i)).bind
      (fun x => (Q.norm_le _ fun i => unit (.inr i)).pre fun y => (x, y)) (by positivity)
  correct x z := by simp only [P.correct, Q.correct]
  size_le := by linarith [P.size_le, Q.size_le]
  calls_le := by rw [Fintype.card_sum]; linarith [P.calls_le, Q.calls_le]
  exponent_le := by linarith [P.exponent_le, Q.exponent_le]

/-- Rule (g): Fourier transforms. The two factors of the square make separate calls. -/
def fourier [Fintype β] {Φ : α × β → Unit → ℝ} (P : OracleCircuit O Φ c) :
    OracleCircuit O (fun x y => coefficient (fun z => Φ (x, z) ()) y ^ 2) (2 * c + 7 * len β + 4) where
  Call := P.Call ⊕ P.Call
  value K p := coefficient (fun z => P.value (fun i => K (.inl i)) ((p.1, z), ())) p.2 *
    coefficient (fun z => P.value (fun i => K (.inr i)) ((p.1, z), ())) p.2
  size := (P.size + 2 * len β + 2 + len β) + (P.size + 2 * len β + 2 + len β) + 2
  exponent := P.exponent * 2
  multilinear :=
    have factor := (P.multilinear.comp (t := 0) fun p : α × β => (p, ())).transform
    factor.mul factor
  norm_le K unit := .of_sum fun x => by
    rw [pow_mul]
    exact sum_abs_coefficient_mul_le (fun z => (P.norm_le _ fun i => unit (.inl i)).abs_le (x, z) ())
      fun z => (P.norm_le _ fun i => unit (.inr i)).abs_le (x, z) ()
  correct x y := by simp only [P.correct, sq]
  size_le := by have := P.size_le; omega
  calls_le := by have := P.calls_le; rw [Fintype.card_sum, Nat.mul_add]; omega
  exponent_le := by have := P.exponent_le; rw [← Nat.mul_assoc]; omega

/-- Rule (d), for copies of one circuit. -/
def copies (P : OracleCircuit O F c) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] :
    OracleCircuit O (tensor Λ F) (Fintype.card Λ * (2 * c)) where
  Call := Λ × P.Call
  value K p := ∏ l, P.value (fun i => K (l, i)) (p.1 l, p.2 l)
  size := Fintype.card Λ * (P.size + 2)
  exponent := P.exponent * Fintype.card Λ
  multilinear := (P.multilinear.prod Λ).comp (t := 0) fun (p : (Λ → α) × (Λ → β)) l => (p.1 l, p.2 l)
  norm_le K unit := by
    have := @Fintype.ofFinite β (finite_strings β)
    rw [pow_mul]
    exact NormLE.prod fun l => P.norm_le _ fun i => unit (l, i)
  correct _ _ := prod_congr rfl fun _ _ => P.correct _ _
  size_le := by lengths; nlinarith [P.size_le, Fintype.card_pos (α := Λ)]
  calls_le := by lengths; nlinarith [P.calls_le]
  exponent_le := by nlinarith [P.exponent_le]

end OracleCircuit

end Superlinear.Recursion
