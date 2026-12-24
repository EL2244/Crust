import Shared.Cryptography.OneWay.Generator
import Shared.Cryptography.Pseudorandom.Functions
import Shared.Cryptography.PublicKey.Obfuscation
import Deniable.Hybrids.Alike

/-!
# Obfuscation and pseudorandomness (Section 5.2)

Generators, puncturable pseudorandom functions and obfuscators, in the forms that the proofs use. The shared library proves
that one-way functions give the first two.
-/

noncomputable section
namespace Deniable
open Complexity Cryptography Filter Shared

/-- The assumptions of Theorem 1.1. -/
structure Assumptions : Prop where
  obfuscation : PerfectObfuscationExists Polynomially
  oneWay : OneWayFunctionExists Polynomially

variable {K X Y Z : ℕ → Type} [∀ n, Coded (K n)] [∀ n, Coded (X n)] [∀ n, Coded (Y n)] [∀ n, Coded (Z n)]

/-! ## Rare events -/

section
variable {A B : ℕ → Type} [∀ n, Finite (A n)] [∀ n, Finite (B n)] [∀ n, Nonempty (B n)]

/-- A uniform value is almost never in the image of a map that adds `n` bits. -/
theorem rare_image (g : ∀ n, A n → B n) (longer : ∀ n, 2 ^ n * Nat.card (A n) ≤ Nat.card (B n)) :
    Negligible fun n => (unif (B n)).pr fun y => ∃ x, y = g n x := by
  refine Negligible.inv_two_pow.of_le (.of_forall fun n => ?_)
  have := Fintype.ofFinite (A n)
  rw [abs_of_nonneg (Law.pr_nonneg _ _)]
  refine (Law.pr_exists_le_card_mul_const _ fun x => (mass_unif' (g n x)).le).trans ?_
  rw [mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 Nat.card_pos) (by positivity), ← Nat.card_eq_fintype_card, one_mul, mul_comm]
  exact_mod_cast longer n

/-- The union bound, over polynomially many uniform values. -/
theorem rare_exists (d : Length) {E : ∀ n, B n → Prop} (h : Negligible fun n => (unif (B n)).pr (E n)) :
    Negligible fun n => (unif (Fin (d n) → B n)).pr fun y => ∃ j, E n (y j) := by
  refine (h.poly_mul (polyBounded_of_pbound d.time.pbound)).of_le (.of_forall fun n => ?_)
  rw [abs_of_nonneg (Law.pr_nonneg _ _)]
  simpa using Law.pr_exists_le_card_mul_const _ fun j : Fin (d n) => (pr_unif_comp (law_apply (K := fun _ => B n) j) (E n)).le

end

/-! ## The coins of an algorithm -/

/-- `run (x, ρ)` is the output of `f` on the input `x` and the coins `ρ`. -/
structure Coins (f : ∀ n, X n → Law (Y n)) (length : Length) where
  run : Algorithm (fun n => X n × Str (length n)) Y
  eq : ∀ n x, f n x = law fun ρ => run (x, ρ)

theorem exists_coins {f : ∀ n, X n → Law (Y n)} (h : PSample (ext enc X) fun p => f p.1 p.2)
    (bounded : Bounded enc X := by polytime) : ∃ length, Nonempty (Coins f length) :=
  let ⟨r, g, hr, _, eq⟩ := h.common (Z := fun n _ => Y n) bounded
  ⟨⟨r, hr⟩, ⟨⟨fun {n} p => g n p.1 p.2, by ptime⟩, eq⟩⟩

/-! ## Generators -/

abbrev Seed (n : ℕ) : Type := Str n

/-- Strings of `2n` bits, the outputs of the generator that the paper calls `G`. -/
abbrev Tag (n : ℕ) : Type := Seed n × Seed n

variable (Y) in
/-- A pseudorandom generator with values in `Y`. -/
structure Generator [∀ n, Finite (Y n)] [∀ n, Nonempty (Y n)] where
  expand : Algorithm Seed Y
  secure : (fun n => law fun s : Seed n => expand s) ≋ fun n => unif (Y n)

instance [∀ n, Finite (Y n)] [∀ n, Nonempty (Y n)] : CoeFun (Generator Y) fun _ => ∀ {n}, Seed n → Y n :=
  ⟨fun G => @Algorithm.toFun _ _ _ _ G.expand⟩

theorem Assumptions.generator (h : Assumptions) (Y : ℕ → Type) [∀ n, Coded (Y n)] [∀ n, Bits (Y n)] [∀ n, Coded (Idx (Y n))]
    [∀ n, AddCommGroup (Y n)] [∀ n, LinearBits (Y n)] [∀ n, Finite (Y n)] (hY : PSpace enc Y := by ptime) :
    Nonempty (Generator Y) :=
  let ⟨G, time, secure⟩ := h.oneWay.generatorExists.into Y hY
  ⟨⟨G _, efficient_iff.1 time⟩, .of_indistinguishable secure hY hY.bounded⟩

theorem Generator.sparse (G : Generator Tag) : Negligible fun n => (unif (Tag n)).pr fun τ => ∃ s, τ = G s :=
  rare_image (fun _ s => G s) fun n => by simp

theorem Generator.secure_many (G : Generator Tag) (d : Length) :
    (fun n => law fun (s : Fin (d n) → Seed n) j => G (s j)) ≋ fun n => unif (Fin (d n) → Tag n) := by
  have := Alike.of_indistinguishable (G.secure.indistinguishable.iid (fun n => Fin (d n))
    (by simpa using polyBounded_of_pbound d.time.pbound))
  exact ((Alike.of_eq fun n => law_pi_eq_pi fun _ (s : Seed n) => G s).trans this).trans (.of_eq fun n => (unif_fun _ _).symm)

/-! ## Puncturable pseudorandom functions -/

/-- A key of a pseudorandom function is either a seed or a punctured key. -/
structure KeySpace where
  punctured : Length

abbrev KeySpace.Key (keys : KeySpace) (n : ℕ) : Type := Seed n ⊕ Str (keys.punctured n)

/-- A random key. -/
def KeySpace.gen (keys : KeySpace) : Sampler keys.Key := ⟨fun n => law fun κ : Seed n => .inl κ, by ptime⟩

variable (X Y) in
/-- A puncturable pseudorandom function from `X` to `Y`. -/
structure PuncturablePRF [∀ n, Finite (Y n)] [∀ n, Nonempty (Y n)] (keys : KeySpace) where
  eval : Algorithm (fun n => keys.Key n × X n) Y
  puncture : ∀ {n}, Seed n → X n → Str (keys.punctured n)
  agree : ∀ {n} κ {x x' : X n}, x' ≠ x → eval (.inr (puncture κ x), x') = eval (.inl κ, x')
  secure : ∀ x : ∀ n, X n, (fun n => law fun κ => (puncture κ (x n), eval (.inl κ, x n))) ≋
    fun n => (law fun κ => puncture κ (x n)).prod (unif (Y n))

theorem Assumptions.puncturable (h : Assumptions) (X Y : ℕ → Type) [∀ n, Coded (X n)] [∀ n, Bits (X n)] [∀ n, Coded (Idx (X n))]
    [∀ n, Faithful (X n)] [∀ n, Finite (X n)] [∀ n, Coded (Y n)] [∀ n, Bits (Y n)] [∀ n, Coded (Idx (Y n))]
    [∀ n, AddCommGroup (Y n)] [∀ n, LinearBits (Y n)] [∀ n, Finite (Y n)] (hX : PSpace enc X := by ptime)
    (hY : PSpace enc Y := by ptime) : ∃ keys, Nonempty (PuncturablePRF X Y keys) := by
  obtain ⟨p, F, hp, time, secure, -⟩ := h.oneWay.generatorExists.puncturable_on X Y hX hY
  have hp := hp.ptime
  have := hY.bounded
  refine ⟨⟨p, hp⟩, ⟨⟨fun {n} q => q.1.elim (fun κ => (F n).eval κ q.2) fun κ => (F n).evalPunctured κ q.2, ?_⟩,
    (F _).puncture, fun κ _ _ => (F _).correct κ _ _, fun x => .of_indistinguishable ?_⟩⟩
  · ptime [time.eval.call₂, time.evalPunctured.call₂]
  · exact secure.imp (.of_forall fun n _ _ h => h (x n))

namespace PuncturablePRF
variable [∀ n, Finite (Y n)] [∀ n, Nonempty (Y n)] {keys : KeySpace} (F : PuncturablePRF X Y keys)

/-- **Puncture the key, replace the value, and restore the key.** Suppose that an experiment `H` is given a key and a value, and
that one cannot notice a change of the key that affects only the value at `x`. Then the value at `x` may be replaced by a
uniform one. -/
theorem replace (x : ∀ n, X n) {H : ∀ n, keys.Key n → Y n → Law (Z n)} {μ : ∀ n, Law (Z n)}
    (time : Feasible fun n (p : keys.Key n × Y n) => H n p.1 p.2)
    (unnoticed : ∀ (κ κ' : ∀ n, keys.Key n) (y : ∀ n, Y n), (∀ n, ∀ x' ≠ x n, F.eval (κ n, x') = F.eval (κ' n, x')) →
      (fun n => H n (κ n) (y n)) ≋ fun n => H n (κ' n) (y n))
    (left : ∀ n, μ n = keys.gen n >>= fun κ => H n κ (F.eval (κ, x n)) := by intro; rfl) :
    μ ≋ fun n => keys.gen n >>= fun κ => unif (Y n) >>= H n κ :=
  calc μ
    _ ≋ fun n => unif (Seed n) >>= fun κ => H n (.inl κ) (F.eval (.inl κ, x n)) := .of_eq left
    _ ≋ fun n => unif (Seed n) >>= fun κ => H n (.inr (F.puncture κ (x n))) (F.eval (.inl κ, x n)) :=
      .fix fun κ _ => unnoticed _ _ _ fun n _ ne => (F.agree (κ n) ne).symm
    _ ≋ fun n => unif (Seed n) >>= fun κ => unif (Y n) >>= H n (.inr (F.puncture κ (x n))) :=
      (F.secure x).reduce (fun n p => H n (.inr p.1) p.2) (by advice [time])
    _ ≋ fun n => unif (Seed n) >>= fun κ => unif (Y n) >>= H n (.inl κ) :=
      .fix fun κ _ => .fix fun y _ => unnoticed _ _ y fun n _ ne => F.agree (κ n) ne

end PuncturablePRF

/-! ## Obfuscation -/

/-- An obfuscator for a family of programs. A program is given by a description `k`, and computes `P k`. The family includes the
variants that occur only in a proof; this is what the paper means by padding a circuit to the size of its variants. -/
structure Obfuscator (P : ∀ {n}, K n → X n → Y n) (length : Length) where
  obfuscate : Randomized K fun n => Str (length n)
  run : Algorithm (fun n => Str (length n) × X n) Y
  correct : ∀ {n} {k : K n} {p}, p ∈ (obfuscate k).support → ∀ x, run (p, x) = P k x
  hides : ∀ k k' : ∀ n, K n, (∀ᶠ n in atTop, ∀ x, P (k n) x = P (k' n) x) →
    (fun n => obfuscate (k n)) ≋ fun n => obfuscate (k' n)

/-- The program is compiled to a circuit, which is padded and then obfuscated. -/
theorem Assumptions.obfuscator (h : Assumptions) (P : ∀ {n}, K n → X n → Y n) (input : Writable X)
    (output : Writable Y) (time : PTime (ext enc fun n => K n × X n) fun p => P p.2.1 p.2.2 := by polytime)
    (bounded : Bounded enc K := by polytime) : ∃ length, Nonempty (Obfuscator @P length) := by
  obtain ⟨a, ⟨input⟩⟩ := input
  obtain ⟨b, ⟨output⟩⟩ := output
  obtain ⟨s, C, hs, hC, circuit⟩ := Efficient.exists_netlist
    (F := fun n (k : K n) (x : Str (a n)) => output.write (P k (input.read x))) (by efficient) bounded
  obtain ⟨p, O, hp, hO, correct, hides⟩ := h.obfuscation.programs (fun n => Str (a n)) (fun n => Str (b n)) hs
  refine ⟨⟨p, hp⟩, ⟨⟨fun {n} k => (O n).obf (C n k), ?_⟩, ⟨fun {n} q => output.read ((O n).eval q.1 (input.write q.2)), ?_⟩,
    fun {n k _} mem x => ?_, fun k k' same => .of_indistinguishable (hides.imp (same.mono fun n same _ _ hides => ?_))⟩⟩
  · ptime [hO.obf.call, hC.call]
  · ptime [hO.eval.call₂]
  · simp [(correct n).eval_eq (circuit n k).1 (circuit n k).2 mem]
  · exact hides _ _ _ (circuit n _).1 (circuit n _).1 (circuit n _).2 (by simpa only [same] using (circuit n (k' n)).2)

end Deniable
