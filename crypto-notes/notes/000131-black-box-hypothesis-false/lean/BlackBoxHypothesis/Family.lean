import BlackBoxHypothesis.Sizes
import ApproximateObfuscation.Definitions
import Shared.Cryptography.Efficient

/-!
# What we need of the unobfuscatable functions (Section 4)

Note 000130's `CheckedFamily` consists of functions `eval n k ρ`, which are the `f_{k,ρ}`, and a test for errors that makes two
queries and knows only the key `k`. We bundle it with its extractor, and represent its functions by Boolean functions that take the
index of an output bit as a further argument (Section 5.1).

A key `k : F.Key n` is a pair of strings: `k.1` consists of its first `n` bits, and `k.2` of the rest. The notation for running times is
explained in `Circuits`.
-/

noncomputable section

namespace BlackBoxHypothesis

open Complexity Cryptography ApproximateObfuscation

/-- An efficient family of functions whose key can be read from any circuit with a low error rate. That oracle access hides the
beginning of the key (Proposition 4.2) is the separate claim `F.Hides`. -/
structure ExtractableFamily extends CheckedFamily where
  efficient : toCheckedFamily.IsEfficient
  /-- The error rate is zero on the family, and satisfies (4.1). -/
  measures : toCheckedFamily.MeasuresErrors
  /-- The extractor tolerates the error rate `δ = 1 / q`. -/
  q : ℕ → ℕ
  q_pos : ∀ n, 0 < q n
  q_efficient : PolyTime q
  /-- The number of random bits that the extractor uses on a given circuit. -/
  coins : (Σ n, Netlist (Fin (inputs n)) (Fin (outputs n))) → ℕ
  coins_efficient : PolyTime coins
  extract : ∀ C, Str (coins C) → toCheckedFamily.Key C.1
  extract_efficient : Efficient extract
  /-- **Proposition 4.1.** -/
  extracts : ∀ n (k : toCheckedFamily.Key n) C, toCheckedFamily.errorRate k C.run ≤ 1 / q n →
    9 / 10 ≤ (unif _).pr fun r => extract ⟨n, C⟩ r = k

namespace ExtractableFamily

variable (F : ExtractableFamily) {n : ℕ}

/-- The Boolean function `err_{k,f}`, which marks the errors of `f` that can be recognized from `k`. -/
def err (k : F.Key n) (f : Str (F.inputs n) → Str (F.outputs n)) : BoolFun :=
  ⟨F.inputs n, fun x => F2.ofBool (F.errs n k x (f x) (f (F.partner n k x)))⟩

theorem acceptance_err (k : F.Key n) (f) : (F.err k f).acceptance = F.errorRate k f :=
  Law.pr_congr _ fun _ => F2.ofBool_eq_one

/-- The members of the family have no errors. -/
theorem err_eval (k : F.Key n) (ρ) (x) : (F.err k (F.eval n k ρ)).eval x = 0 := by
  refine (F2.eq_zero_or_one _).resolve_right fun one => ?_
  exact (Law.pr_pos_iff.2 ⟨x, by simp, one⟩).ne' ((F.acceptance_err k _).trans (F.measures.zero n k ρ))

/-! ## Many outputs from one -/

/-- The number of bits in the index of an output. It is made to grow with `n`. -/
def indexBits (n : ℕ) : ℕ := (Finset.range (n + 1)).sup fun m => Nat.clog 2 (F.outputs m)

/-- The number `N'` of inputs of the Boolean functions: an input of the family, and an index. -/
def arity (n : ℕ) : ℕ := F.inputs n + F.indexBits n

/-- The number of inputs determines `n`. -/
theorem arity_strictMono : StrictMono F.arity := fun _ _ lt =>
  Nat.add_lt_add_of_lt_of_le (F.efficient.grows lt) (Finset.sup_mono (Finset.range_mono (by omega)))

theorem outputs_le (n : ℕ) : F.outputs n ≤ 2 ^ F.indexBits n :=
  (Nat.le_pow_clog one_lt_two _).trans <| Nat.pow_le_pow_right two_pos <|
    Finset.le_sup (f := fun m => Nat.clog 2 (F.outputs m)) (Finset.self_mem_range_succ n)

/-- The string that asks for the output bit `i` at the input `x`. -/
def address (n : ℕ) (x : Str (F.inputs n)) (i : ℕ) : List F2 := List.ofFn (Fin.append x (bin (F.indexBits n) i))

/-- The function `h̃` with many outputs that a Boolean function `h` represents. -/
def vector (n : ℕ) (h : BoolFun) (x : Str (F.inputs n)) : Str (F.outputs n) := fun i => h.onString (F.address n x i)

/-- The input part of an address. -/
def point (n : ℕ) (z : Str (F.arity n)) : Str (F.inputs n) := fun t => z (Fin.castAdd (F.indexBits n) t)

/-- The bit of `y` that an address asks for, or zero if the index is too large. -/
def select (n : ℕ) (z : Str (F.arity n)) (y : Str (F.outputs n)) : F2 :=
  if ∃ i : Fin (F.outputs n), (fun t => z (Fin.natAdd (F.inputs n) t)) = bin (F.indexBits n) i ∧ y i = 1 then 1 else 0

/-- The Boolean function `h_{k,ρ}` that represents `f_{k,ρ}`. -/
def member (k : F.Key n) (ρ : Str (F.seed n)) : BoolFun := ⟨F.arity n, fun z => F.select n z (F.eval n k ρ (F.point n z))⟩

theorem vector_member (k : F.Key n) (ρ) : F.vector n (F.member k ρ) = F.eval n k ρ := by
  funext x i
  have index (j : Fin (F.outputs n)) : bin (F.indexBits n) i = bin (F.indexBits n) j ↔ i = j :=
    ⟨fun same => Fin.ext (bin_injOn (i.2.trans_le (F.outputs_le n)) (j.2.trans_le (F.outputs_le n)) same), by rintro rfl; rfl⟩
  have input : F.point n (Fin.append x (bin (F.indexBits n) i)) = x := funext fun t => Fin.append_left ..
  refine ((F.member k ρ).onString_ofFn (Fin.append x (bin (F.indexBits n) i))).trans ?_
  obtain bit | bit := F2.eq_zero_or_one (F.eval n k ρ x i) <;> simp [member, select, input, index, bit]

/-! ## Running times -/

section
variable {α : Type} {e : α → Tree} {n : α → ℕ} {k : ∀ a, F.Key (n a)} {x : ∀ a, Str (F.inputs (n a))}
  {y y' : ∀ a, Str (F.outputs (n a))} {z : ∀ a, Str (F.arity (n a))}

@[ptime] theorem ptime_rest (hn : PTime e n) : PTime e fun a => F.rest (n a) := F.efficient.rest.call hn
@[ptime] theorem ptime_seed (hn : PTime e n) : PTime e fun a => F.seed (n a) := F.efficient.seed.call hn
@[ptime] theorem ptime_inputs (hn : PTime e n) : PTime e fun a => F.inputs (n a) := F.efficient.inputs.call hn
@[ptime] theorem ptime_outputs (hn : PTime e n) : PTime e fun a => F.outputs (n a) := F.efficient.outputs.call hn
@[ptime] theorem ptime_q (hn : PTime e n) : PTime e fun a => F.q (n a) := F.q_efficient.call hn

@[ptime] theorem ptime_eval {ρ : ∀ a, Str (F.seed (n a))} (hn : PTime e n) (hk : PTime e k) (hρ : PTime e ρ) (hx : PTime e x) :
    PTime e fun a => F.eval (n a) (k a) (ρ a) (x a) := F.efficient.eval.call hn (hk.pair (hρ.pair hx))

@[ptime] theorem ptime_partner (hn : PTime e n) (hk : PTime e k) (hx : PTime e x) :
    PTime e fun a => F.partner (n a) (k a) (x a) := F.efficient.partner.call hn (hk.pair hx)

@[ptime] theorem ptime_errs (hn : PTime e n) (hk : PTime e k) (hx : PTime e x) (hy : PTime e y) (hy' : PTime e y') :
    PTime e fun a => F.errs (n a) (k a) (x a) (y a) (y' a) := F.efficient.errs.call hn (hk.pair (hx.pair (hy.pair hy')))

@[ptime] theorem ptime_indexBits (hn : PTime e n) : PTime e fun a => F.indexBits (n a) := by unfold indexBits; ptime

@[ptime] theorem ptime_arity (hn : PTime e n) : PTime e fun a => F.arity (n a) := by unfold arity; ptime

@[ptime] theorem ptime_address {i : α → ℕ} (hn : PTime e n) (hx : PTime e x) (hi : PTime e i) :
    PTime e fun a => F.address (n a) (x a) (i a) := by unfold address; ptime

@[ptime] theorem ptime_vector {C : α → BoolCircuit} (hn : PTime e n) (hC : PTime e C) (hx : PTime e x) :
    PTime e fun a => F.vector (n a) (C a).fn (x a) := by unfold vector; ptime [BoolCircuit.ptime_onString]

@[ptime] theorem ptime_point (hn : PTime e n) (hz : PTime e z) : PTime e fun a => F.point (n a) (z a) :=
  .lam (by ptime) (hz.weaken.app _ _ (PTime.var (ι := fun a => Fin (F.inputs (n a)))))

@[ptime] theorem ptime_select (hn : PTime e n) (hz : PTime e z) (hy : PTime e y) :
    PTime e fun a => F.select (n a) (z a) (y a) := by unfold select; unfold arity at *; ptime

end

/-- Keys are short. -/
theorem smallIf_key : SmallIf enc fun (s : ℕ) (k : Σ n, F.Key n) => k.1 < s := by
  obtain ⟨length, polynomial, le⟩ : Bounded (enc : ℕ → Tree) fun s => Σ n : Fin s, F.Key n := by ptime
  exact ⟨length, polynomial, fun s k lt => le s ⟨⟨k.1, lt⟩, k.2⟩⟩

end ExtractableFamily

end BlackBoxHypothesis
