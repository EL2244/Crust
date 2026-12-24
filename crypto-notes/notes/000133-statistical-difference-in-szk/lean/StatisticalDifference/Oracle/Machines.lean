import StatisticalDifference.Oracle.Queries
import StatisticalDifference.Oracle.Sampling
import Shared.Complexity.Machines.Universal
import Shared.LinearAlgebra.Growth

/-!
# The machines to be defeated

A sampler is a randomized machine that runs in polynomial time with every oracle. The diagonalization needs three facts about
samplers: there are countably many, each reads a finite part of the oracle on each input, and each is a black box.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography Filter Shared Topology

section
variable {X Q A Y : Type} [Coded X] [Coded Q] [Coded A] [Coded Y]

/-- A function is determined by the description of a machine that computes it. -/
instance : Countable {f : X → Y // PolyTime f} := by
  have described (f : {f : X → Y // PolyTime f}) :
      ∃ d : List Bool, ∀ x, ∃ t, (TuringMachine.ofString d).Outputs (encode x) (encode (f.1 x)) t :=
    let ⟨M, _, computes⟩ := f.2
    let ⟨d, eq⟩ := M.exists_description
    ⟨d ++ [], fun x => ⟨_, (eq []).symm ▸ computes x⟩⟩
  choose d t computes using described
  exact Function.Injective.countable (f := d) fun f g eq =>
    Subtype.ext (funext fun x => encode_injective ((computes f x).unique (eq ▸ computes g x)))

instance : Countable {M : OracleAlgorithm X Q A Y // M.IsPolyTime} :=
  Function.Injective.countable (f := fun M => (Subtype.mk _ M.2.rounds, Subtype.mk _ M.2.query, Subtype.mk _ M.2.output)) <| by
    rintro ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ eq
    simpa [funext_iff] using eq

end

/-- A machine with fair coins and an oracle that runs in polynomial time. -/
structure Sampler (ι : Type) [Coded ι] where
  coins : ι → ℕ
  few_coins : PolyTime coins
  machine : OracleAlgorithm (Σ x, Str (coins x)) (List Bool) Bool Tree
  fast : machine.IsPolyTime

variable {ι : Type} [Coded ι]

/-- The distribution of the output on the input `x`, with the oracle `O`. -/
def Sampler.output (S : Sampler ι) (O : Oracle) (x : ι) : Law Tree := law fun r => S.machine.run O ⟨x, r⟩

/-- Whatever can be sampled with an oracle is the output of a sampler. -/
theorem SamplableWith.exists_sampler {O : Oracle} {μ : ι → Law Tree} (h : SamplableWith O μ) :
    ∃ S : Sampler ι, S.output O = μ := by
  have : Nonempty Tree := ⟨.nil⟩
  obtain ⟨coins, g, hcoins, hg, eq⟩ := samplableWith_iff.1 h
  obtain ⟨M, fast, run, -⟩ : PolyTimeWith O fun p : Σ x, Str (coins x) => g p.1 p.2 := OTime.polyTimeWith hg
  exact ⟨⟨coins, hcoins.polyTime, M, fast⟩, funext fun x => by simp only [Sampler.output, run, eq]⟩

namespace Sampler

instance : Countable (Sampler ι) :=
  Function.Surjective.countable
    (f := fun S : Σ coins : {f : ι → ℕ // PolyTime f},
      {M : OracleAlgorithm (Σ x, Str (coins.1 x)) (List Bool) Bool Tree // M.IsPolyTime} => ⟨S.1.1, S.1.2, S.2.1, S.2.2⟩)
    fun S => ⟨⟨⟨S.coins, S.few_coins⟩, S.machine, S.fast⟩, rfl⟩

/-- On each input, a sampler reads a finite part of the oracle, so its output is the same with all oracles nearby. -/
theorem eventually_output_eq (S : Sampler ι) (O : Oracle) (x : ι) : ∀ᶠ O' in 𝓝 O, S.output O' x = S.output O x := by
  choose A _ run using fun r => hasQueries_run S.machine ⟨x, r⟩
  have agree : ∀ᶠ O' : Oracle in 𝓝 O, ∀ r, ∀ w ∈ (A r).asked O, O' w = O w :=
    eventually_all.2 fun r => (eventually_all_finite (List.finite_toSet _)).2 fun w _ =>
      ((IsLocallyConstant.iff_continuous _).2 (continuous_apply w)).eventually_eq O
  filter_upwards [agree] with O' agree
  exact congrArg law <| funext fun r => (run r O').symm.trans ((QueryAlg.run_congr (agree r)).trans (run r O))

/-- When the oracle is built from a pair of functions, a sampler makes polynomially many queries to the pair. -/
theorem exists_query_bound (S : Sampler ι) : ∃ q : ℕ → ℕ, PolyBounded q ∧ ∀ {m n : ℕ} (O : FunctionPair m → Oracle) (x : ι),
    (∀ w, HasQueries (O · w) 1) → codeLength x ≤ n → DrawnWithQueries (fun C => S.output (O C) x) (q n) := by
  obtain ⟨c, drawn⟩ := drawnWithQueries_of_isPolyTime S.fast
  have input : PSample enc fun x : ι => law fun r => (⟨x, r⟩ : Σ x, Str (S.coins x)) :=
    .law (.cube S.few_coins.ptime) PTree.self
  obtain ⟨ℓ, hℓ, short⟩ := input.exists_codeLength_le
  obtain ⟨d, bound⟩ := hℓ.pbound
  refine ⟨fun n => ((n + 1) ^ d + 1) ^ c, by fun_prop, fun O x one le => drawn O (law fun r => ⟨x, r⟩) one fun p mem => ?_⟩
  exact ((short x p mem).trans (bound x)).trans (Nat.pow_le_pow_left (Nat.succ_le_succ (codeLength_eq x ▸ le)) d)

end Sampler
end StatisticalDifference
