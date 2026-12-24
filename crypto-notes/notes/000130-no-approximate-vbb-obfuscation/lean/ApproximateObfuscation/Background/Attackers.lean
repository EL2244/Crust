import ApproximateObfuscation.Definitions
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Cryptography.Approximate.Loops
import Shared.Cryptography.Efficient
import Shared.Cryptography.Monotonic
import Shared.Cryptography.Spaces

/-!
# Indistinguishability, with and without advice

Every reduction in this project is one Turing machine without advice, which uses the attacker as a black box. So one proof
serves both kinds of attacker. In the library's calculus of polynomial time, what an algorithm knows at the security
parameter `n` is a code `e n`. For a uniform attacker this is just `n`, and for a nonuniform one it includes the advice.
-/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography Shared Filter

/-- An attacker of the kind `𝒜` may start from the code `e n`. -/
structure Attackers.Knows (𝒜 : Attackers) (e : ℕ → Tree) : Prop where
  parameter : PTime e fun n => n
  short : PBound enc fun n => (e n).size
  noAdvice : 𝒜 = .uniform → PTree enc e

/-- How much more often the test `D` accepts a sample of `μ` than a sample of `ν`. -/
def gap {X : Type} (D : X → Law F2) (μ ν : Law X) : ℝ :=
  (μ.ex fun x => (D x).pr (· = 1)) - ν.ex fun x => (D x).pr (· = 1)

theorem gap_bind {X Z : Type} (ζ : Law Z) (D : Z → X → Law F2) (μ ν : Law X) :
    gap (fun x => ζ.bind fun z => D z x) μ ν = ζ.ex fun z => gap (D z) μ ν := by
  simp only [gap, Law.pr_bind, Law.ex_sub]
  rw [μ.ex_comm, ν.ex_comm]

/-- No attacker tells the two ensembles apart. -/
def Attackers.Indist (𝒜 : Attackers) {X : ℕ → Type} [∀ n, Coded (X n)] (μ ν : ∀ n, Law (X n)) : Prop :=
  ∀ e, 𝒜.Knows e → ∀ D : ∀ n, X n → Law F2, (PSample (ext e X) fun p => D p.1 p.2) →
    Negligible fun n => gap (D n) (μ n) (ν n)

variable {𝒜 : Attackers} {e : ℕ → Tree}

/-! ## Codes -/

theorem Attackers.knows_enc (𝒜 : Attackers) : 𝒜.Knows enc := ⟨.self, .size, fun _ => .self⟩

/-- What is polynomial in the code is polynomial in `n`. -/
theorem Attackers.Knows.polyBounded (he : 𝒜.Knows e) {s : ℕ → ℕ} (hs : PBound e s) : PolyBounded s :=
  polyBounded_of_pbound (hs.pull_of_size id he.short)

/-- What can be computed from `n` can be computed from the code. -/
theorem Attackers.Knows.ptime (he : 𝒜.Knows e) {X : ℕ → Type} [∀ n, Coded (X n)] {x : ∀ n, X n} (hx : PTime enc x) :
    PTime e x := hx.pull id he.parameter

/-! ## Negligible functions -/

/-- A polynomial over `2 ^ n` is negligible. -/
theorem negligible_div_two_pow {s : ℕ → ℕ} (hs : PolyBounded s) : Negligible fun n => s n / 2 ^ n :=
  (Negligible.inv_two_pow.poly_mul hs).congr fun _ => mul_one_div _ _

/-! ## Choosing a hybrid at random -/

theorem two_pow_clog_le (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * n + 1 := by
  rcases Nat.lt_or_ge 1 n with h | h
  · have := Nat.pow_pred_clog_lt_self one_lt_two h
    exact (Nat.pow_le_pow_right two_pos (Nat.le_succ_of_pred_le le_rfl)).trans (by rw [Nat.pow_succ]; omega)
  · simp [Nat.clog_of_right_le_one h]

/-- So the strings of length `⌈log n⌉` are a set of at least `n` elements that can be both listed and sampled. -/
@[ptime] theorem pbound_two_pow_clog {α : Type} {e : α → Tree} {n : α → ℕ} (hn : PTime e n) :
    PBound e fun a => 2 ^ Nat.clog 2 (n a) :=
  (((PBound.const 2).mul hn.pbound).add (.const 1)).of_le fun _ => two_pow_clog_le _

/-- Fair coins can pick each element of a listed type with the same inverse polynomial probability, if they may also pick
nothing. -/
theorem exists_picker {α : Type} {e : α → Tree} {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] (h : Listed e ι) :
    ∃ (pick : ∀ a, Law (Option (ι a))) (N : α → ℕ), PSample e pick ∧ PBound e N ∧
      ∀ a (φ : ι a → ℝ), ∑ i, φ i = N a * (pick a).ex fun o => o.elim 0 φ := by
  obtain ⟨o, ho, names⟩ := h.exists_numbering (k := fun a => Nat.clog 2 (Nat.card (ι a))) (by ptime)
    fun _ => Nat.le_pow_clog one_lt_two _
  refine ⟨fun a => law (o a), fun a => 2 ^ Nat.clog 2 (Nat.card (ι a)), by ptime, by ptime, fun a φ => ?_⟩
  rw [ex_law, ← (names a).sum_elim φ, sum_eq_card_mul_ex_unif]
  simp

/-! ## Rules for indistinguishability -/

namespace Attackers.Indist

variable {X Y : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Coded (Y n)] {μ ν π μ' ν' : ∀ n, Law (X n)}

theorem congr (h : 𝒜.Indist μ ν) (left : ∀ n, μ' n = μ n) (right : ∀ n, ν' n = ν n) : 𝒜.Indist μ' ν' :=
  (funext left : μ' = μ) ▸ (funext right : ν' = ν) ▸ h

theorem symm (h : 𝒜.Indist μ ν) : 𝒜.Indist ν μ :=
  fun e he D hD => (h e he D hD).trans_abs_le fun _ => (abs_sub_comm _ _).le

theorem trans (h : 𝒜.Indist μ ν) (h' : 𝒜.Indist ν π) : 𝒜.Indist μ π :=
  fun e he D hD => ((h e he D hD).add (h' e he D hD)).congr fun _ => sub_add_sub_cancel _ _ _

theorem bind (h : 𝒜.Indist μ ν) {f : ∀ n, X n → Law (Y n)} (hf : PPT f) :
    𝒜.Indist (fun n => (μ n).bind (f n)) fun n => (ν n).bind (f n) := fun e he D hD => by
  have hn := he.parameter
  exact h e he (fun n x => (f n x).bind (D n)) (by ptime [hf.call])

theorem map (h : 𝒜.Indist μ ν) {f : ∀ n, X n → Y n} (hf : Efficient f) :
    𝒜.Indist (fun n => (μ n).map (f n)) fun n => (ν n).map (f n) :=
  h.bind (f := fun n x => .pure (f n x)) (by efficient [hf.call])

/-- The gaps of polynomially many tests, all run by one machine, have a negligible sum. -/
theorem sum (h : 𝒜.Indist μ ν) (he : 𝒜.Knows e) {ι : ℕ → Type} [∀ n, Coded (ι n)] [∀ n, Fintype (ι n)] (hι : Listed e ι)
    (D : ∀ n, ι n → X n → Law F2) (hD : PSample (ext (ext e X) fun p => ι p.1) fun p => D p.1.1 p.2 p.1.2) :
    Negligible fun n => ∑ i, gap (D n i) (μ n) (ν n) := by
  obtain ⟨pick, N, hpick, hN, eq⟩ := exists_picker hι
  have test : PSample (ext e X) fun p => (pick p.1).bind fun o => (Law.pi fun i => D p.1 i p.2).map fun b => o.elim 0 b := by
    ptime
  refine ((h e he (fun n x => (pick n).bind fun o => (Law.pi fun i => D n i x).map fun b => o.elim 0 b)
    test).poly_mul (he.polyBounded hN)).congr fun n => ?_
  rw [eq, gap_bind]
  congr 2
  funext o
  cases o with
  | none => simp [gap]
  | some i => simp only [gap, Option.elim_some, Law.pr_map, Law.pr_pi_apply (fun i => D n i _) i (· = 1)]

/-- **The hybrid argument.** One algorithm turns a sample of `μ` into hybrid `i`, and a sample of `ν` into hybrid `i + 1`. -/
theorem hybrid (h : 𝒜.Indist μ ν) (H : ∀ n, ℕ → Law (Y n)) {t : ℕ → ℕ} (ht : PTime enc t)
    (embed : ∀ n, Fin (t n) → X n → Law (Y n)) (fast : PPT fun n => Function.uncurry (embed n))
    (left : ∀ n (i : Fin (t n)), H n i = (μ n).bind (embed n i))
    (right : ∀ n (i : Fin (t n)), H n (i + 1) = (ν n).bind (embed n i)) :
    𝒜.Indist (fun n => H n 0) fun n => H n (t n) := fun e he D hD => by
  have hn := he.parameter
  have ht := he.ptime ht
  refine (h.sum he (ι := fun n => Fin (t n)) (by ptime) (fun n i x => (embed n i x).bind (D n))
    (by ptime [fast.call₂])).congr fun n => Eq.symm ?_
  refine ((Finset.sum_range_sub' (fun i => (H n i).ex fun y => (D n y).pr (· = 1)) (t n)).symm.trans
    (Finset.sum_range _)).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [left, right]
  rfl

end Attackers.Indist

end ApproximateObfuscation
