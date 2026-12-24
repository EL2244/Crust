import Shared.Complexity.Classes.Randomized
import Shared.Complexity.Computability.Minsky
import Shared.Complexity.Machines.Universal
import Shared.Sanity.AttackerCircuits

/-!
# Machines as algorithms and attackers

This file tests `Efficient`, `Samplable`, `PPT`, `UniformlyIndistinguishable` and `UniformlyOneWay` in
`Cryptography.Definitions.Algorithms`. Time is measured against the whole input, there is no advice, sampling is exact,
and `Samplable` gives the class BPP. An attacker has to write an element of its output type, so the lengths in a
statement have to be computable in polynomial time.
-/

noncomputable section
namespace Cryptography.Sanity.AttackerMachines
open Complexity Shared Filter AttackerLevels AttackerCircuits

variable {α : Type} [Coded α] {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]

/-! ## Efficient algorithms -/

/-- The XOR of two strings is efficient. -/
theorem efficient_add : Efficient fun n (p : Str n × Str n) => p.1 + p.2 := by efficient

/-- There is no advice: a bit that depends on `n` alone has circuits without gates, and need not be efficient. -/
theorem exists_not_efficient : ∃ f : ℕ → Unit → Bool, (∀ n, HasCirc (f n) 0) ∧ ¬Efficient f := by
  classical
  obtain ⟨A, -, no, -⟩ := exists_undecidable_enumerable
  refine ⟨fun n _ => decide (n ∈ A), fun n => (IsProj.const _).hasCirc, fun h => no ?_⟩
  obtain ⟨M, c, hM⟩ := (h.call (x := fun _ => ()) PTime.self (.const ())).polyTime
  exact ⟨M, _, by convert hM⟩

/-- Machines have no advice: some length between `n` and `n + 1` cannot be computed from `n` in polynomial time. -/
theorem exists_length_not_efficient : ∃ a : ℕ → ℕ, (∀ n, n ≤ a n ∧ a n ≤ n + 1) ∧ ¬Efficient fun n (_ : Str 0) => a n := by
  classical
  by_contra! all
  have : Countable TuringMachine := Function.Surjective.countable (f := TuringMachine.ofString)
    fun M => let ⟨_, h⟩ := M.exists_description; ⟨_, h []⟩
  choose M _ computes using fun s : Set ℕ => all (fun n => n + if n ∈ s then 1 else 0) fun n => by split_ifs <;> omega
  have : Countable (Set ℕ) := Function.Injective.countable (f := M) fun s t same => Set.ext fun n => by
    have := encode_injective ((computes s ⟨n, 0⟩).unique (same ▸ computes t ⟨n, 0⟩))
    by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp_all
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

/-- Writing the output takes time: a string of `2 ^ n` zeros cannot be written from `n` in polynomial time. -/
theorem not_efficient_long_output : ¬Efficient fun n (_ : Unit) => (0 : Str (2 ^ n)) := fun h =>
  superpolynomial_two_pow.not_polyBounded (polyBounded_of_pbound (h.length (x := fun _ => ()) (.const ())).pbound)

/-- Time is measured against the length of the input, which may be exponential in `n`. -/
theorem efficient_long_input : Efficient fun n (x : Str (2 ^ n)) => ∑ i, x i := by
  have all : Efficient fun n (x : Str n) => ∑ i, x i := by efficient
  exact efficient_iff.2 (all.call (.of_listed_fin PTime.var.listed) .var)

/-- An input string of `a n` bits tells `a n`, whatever the function `a` is. -/
theorem efficient_length (a : ℕ → ℕ) : Efficient fun n (_ : Str (a n)) => a n :=
  efficient_iff.2 (.of_listed_fin PTime.var.listed)

/-- On a finite domain every function is efficient. -/
theorem efficient_of_finite {β γ : Type} [Coded β] [Coded γ] [Finite β] (f : β → γ) : Efficient fun _ : α => f :=
  efficient_iff.2 (.of_finite f)

/-! ## Sampling -/

/-- Uniform strings are samplable. -/
theorem samplable_unif : Samplable fun n => unif (Str n) := by efficient

/-- Sampling is exact, so every probability of a samplable law is dyadic. -/
theorem dyadic_of_samplable {μ : ∀ a, Law (Y a)} (h : Samplable μ) (a : α) (E : Y a → Prop) :
    ∃ m r : ℕ, (μ a).pr E = m / 2 ^ r :=
  let ⟨coins, g, _, _, eq⟩ := h
  let ⟨m, hm⟩ := dyadic_of_coins (g a) E
  ⟨m, coins a, eq a ▸ hm⟩

/-- A uniform residue modulo 3 is not samplable. -/
theorem not_samplable_unif_three : ¬Samplable fun _ : ℕ => unif (ZMod 3) := fun h => by
  obtain ⟨m, k, e⟩ := dyadic_of_samplable h 0 (· = 0)
  rw [pr_unif_eq, ZMod.card, div_eq_div_iff (by positivity) (by positivity), one_mul] at e
  have dvd : 3 ∣ 2 ^ k := ⟨m, by rw [mul_comm]; exact_mod_cast e⟩
  exact absurd (Nat.prime_three.dvd_of_dvd_pow dvd) (by norm_num)

/-- More generally, a uniform law is samplable only on a type whose size is a power of two. A uniform residue modulo an odd
prime, or a uniform permutation of three or more points, cannot be drawn exactly. -/
theorem card_eq_two_pow_of_samplable_unif [∀ a, Fintype (Y a)] [∀ a, Nonempty (Y a)] (h : Samplable fun a => unif (Y a))
    (a : α) : ∃ k, Fintype.card (Y a) = 2 ^ k := by
  obtain ⟨m, r, eq⟩ := dyadic_of_samplable h a (· = Classical.arbitrary _)
  rw [pr_unif_eq, div_eq_div_iff (by positivity) (by positivity), one_mul] at eq
  have eq : 2 ^ r = m * Fintype.card (Y a) := by exact_mod_cast eq
  exact ((Nat.dvd_prime_pow Nat.prime_two).1 (eq ▸ Dvd.intro_left m rfl)).imp fun _ h => h.2

/-- For decision problems, sampling a bit in polynomial time gives the class BPP. -/
theorem inBPP_iff_samplable {A : PromiseProblem α} :
    A.InBPP ↔ ∃ D : α → Law Bool, Samplable D ∧
      (∀ a ∈ A.yes, 2 / 3 ≤ (D a).pr (· = true)) ∧ ∀ a ∈ A.no, (D a).pr (· = true) ≤ 1 / 3 := by
  classical
  have left : ∀ c : F2, (if decide (c = 1) then 1 else 0 : F2) = c := by decide
  have right : ∀ b : Bool, decide ((if b then 1 else 0 : F2) = 1) = b := by decide
  let r (m : ℕ) : Str m ≃ (Fin m → Bool) := ⟨fun x i => decide (x i = 1), fun z i => if z i then 1 else 0,
    fun x => funext fun i => left (x i), fun z => funext fun i => right (z i)⟩
  have coins (m : ℕ) (F : List Bool → Prop) :
      coinProb m F = (unif (Str m)).pr fun x => F (List.ofFn fun i => decide (x i = 1)) := by
    rw [coinProb_eq_pr, ← pr_unif_equiv (r m)]
    rfl
  constructor
  · rintro ⟨V, c, hV, yes, no⟩
    have input : PTime (ext enc fun a : α => Str (poly c (codeLength a))) fun p =>
        (p.1, List.ofFn fun i => decide (p.2 i = 1)) := by ptime
    refine ⟨fun a => law fun x : Str (poly c (codeLength a)) => decide ((a, List.ofFn fun i => decide (x i = 1)) ∈ V),
      ⟨fun a => poly c (codeLength a), fun a x => decide ((a, List.ofFn fun i => decide (x i = 1)) ∈ V), by efficient,
        efficient_iff.2 (hV.pdec.pull _ input), fun _ => rfl⟩, fun a ha => ?_, fun a ha => ?_⟩
    · simpa [coins] using yes a ha
    · simpa [coins] using no a ha
  · rintro ⟨D, ⟨m, g, hm, hg, eq⟩, yes, no⟩
    have hm := hm.ptime
    obtain ⟨c, hc⟩ := hm.pbound.le_poly_size
    have count := hm.pull (e' := (enc : α × List Bool → Tree)) Prod.fst PTree.self.fst
    have accept (a : α) : (coinProb (poly c (codeLength a)) fun l => g a (fun i => if l.getD i false then 1 else 0) = true) =
        (D a).pr (· = true) := by
      rw [eq, pr_law, ← pr_unif_equiv (r (m a)).symm]
      exact coinProb_select Fin.val Fin.val_injective (fun i : Fin (m a) => i.2.trans_le (hc a))
        fun z => g a (fun i => if z i then 1 else 0) = true
    refine ⟨{p | g p.1 (fun i => if p.2.getD i false then 1 else 0) = true}, c, PDec.polyDecidable ?_,
      fun a ha => (yes a ha).trans (accept a).ge, fun a ha => (accept a).le.trans (no a ha)⟩
    exact PDec.eq (hg.call PTree.self.fst (by ptime)) (.const true)

/-- A sample has polynomial length. -/
theorem short_of_samplable {μ : ∀ a, Law (Y a)} (h : Samplable μ) :
    ∃ c, ∀ a, ∀ y ∈ (μ a).support, codeLength y ≤ (codeLength a + 1) ^ c := by
  obtain ⟨r, g, hr, hg, eq⟩ := samplable_iff.1 h
  obtain ⟨b, ⟨c, hc⟩, le⟩ := PBound.exists_forall_le hg.size (by ptime)
  refine ⟨c, fun a y hy => ?_⟩
  obtain ⟨ρ, rfl⟩ := mem_support_law.1 ((congrArg Law.support (eq a)).le hy)
  simpa only [codeLength_eq] using (le ⟨a, ρ⟩).trans (hc a)

/-- Since machines write numbers in unary, a uniform element of `Fin (2 ^ n)` is not samplable. -/
theorem not_samplable_unary : ¬Samplable fun n => unif (Fin (2 ^ n)) := fun h => by
  obtain ⟨c, hc⟩ := short_of_samplable h
  refine superpolynomial_two_pow.not_polyBounded
    (((((PolyBounded.const 2).mul .id).succ.succ.pow c).add (.const 1)).mono fun n => ?_)
  have := hc n ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) one_pos⟩ (mem_support_unif _)
  rw [(binary_for_circuits_unary_for_machines n).2, codeLength_eq, size_enc_nat] at this
  simp only [Nat.succ_eq_add_one] at this ⊢
  omega

/-- An algorithm whose output is determined is probabilistic polynomial time exactly if it is efficient. -/
theorem ppt_pure_iff {f : ∀ a, X a → Y a} : (PPT fun a x => .pure (f a x)) ↔ Efficient f := by
  refine ⟨fun h => ?_, fun h => ppt_iff.2 (.pure (efficient_iff.1 h))⟩
  obtain ⟨y, hy, mem⟩ := (ppt_iff.1 h).exists_ptime
  have : y = fun p : Σ a, X a => f p.1 p.2 := funext fun p => by simpa using mem p
  exact efficient_iff.2 (this ▸ hy)

/-! ## Attackers without advice -/

private theorem not_negligible_one : ¬Negligible fun _ => 1 := fun h =>
  not_negligible_neg_one (h.of_le (.of_forall fun _ => by simp))

/-- Ensembles at negligible statistical distance are indistinguishable to machines. -/
theorem uniformlyIndistinguishable_of_statDist {X : ℕ → Type} [∀ n, Coded (X n)] {μ ν : ∀ n, Law (X n)}
    (h : Negligible fun n => statDist (μ n) (ν n)) : UniformlyIndistinguishable μ ν := fun D _ =>
  h.of_le (.of_forall fun n => (abs_abs _).trans_le ((close_statDist _ _).bind_left (D n) _))

/-- A string of zeros does not look uniform, already by its first bit. -/
theorem not_uniformlyIndistinguishable_zeros :
    ¬UniformlyIndistinguishable (fun n => Law.pure (0 : Str (n + 1))) fun n => unif (Str (n + 1)) := fun h => by
  have fast : Efficient fun n (x : Str (n + 1)) => x 0 := by efficient
  obtain ⟨n, le, large⟩ := (((h _ (ppt_pure_iff.2 fast)).abs_le_inv_pow 1).and (eventually_gt_atTop 2)).exists
  have large : (2 : ℝ) < n := by exact_mod_cast large
  have half : ((unif (Str (n + 1))).bind fun x => Law.pure (x 0)).pr (· = 1) = 1 / 2 :=
    (pr_eq_of_unif (law_apply (K := fun _ : Fin (n + 1) => F2) 0) 1).trans (by simp)
  rw [advantage, half, Law.pure_bind, Law.pr_eq_zero_iff.2 (by simp), abs_abs, zero_sub, abs_neg, abs_of_pos one_half_pos,
    pow_one] at le
  exact absurd le (not_le.2 (one_div_lt_one_div_of_lt two_pos large))

/-- A machine tells strings of even parity from strings of odd parity, also at the length `2 ^ n + 1`. Circuits of polynomial
size do not (`indistinguishable_long_shares`), so the two notions are comparable only at polynomial length. -/
theorem not_uniformlyIndistinguishable_shares :
    ¬UniformlyIndistinguishable (fun n => shares (2 ^ n) 0) fun n => shares (2 ^ n) 1 := fun h => by
  have all : Efficient fun n (x : Str n) => ∑ i, x i := by efficient
  have test : Efficient fun n (x : Str (2 ^ n + 1)) => ∑ i, x i :=
    efficient_iff.2 (all.call (.of_listed_fin PTime.var.listed) .var)
  refine not_negligible_one ((negligible_congr (.of_forall fun n => ?_)).1 (h _ (ppt_pure_iff.2 test)))
  change |((shares _ 0).pr fun y => ∑ i, y i = 1) - (shares _ 1).pr fun y => ∑ i, y i = 1| = 1
  rw [Law.pr_eq_zero_iff.2 fun y hy => by simp [sum_of_mem_shares hy], Law.pr_eq_one_iff.2 fun y hy => sum_of_mem_shares hy]
  simp

/-- A function that an efficient algorithm inverts is not one-way. -/
theorem not_uniformlyOneWay_of_inverts {a b : ℕ → ℕ} {f : ∀ n, Str (a n) → Str (b n)} {g : ∀ n, Str (b n) → Str (a n)}
    (hg : Efficient g) (inverts : ∀ n x, f n (g n (f n x)) = f n x) : ¬UniformlyOneWay f := fun h =>
  not_negligible_one (by simpa [Law.pr_pure, inverts] using h _ (ppt_pure_iff.2 hg))

/-- The identity and a constant function on `n` bits are not one-way. -/
theorem not_uniformlyOneWay_id_const :
    ¬UniformlyOneWay (a := fun n => n) (fun _ x => x) ∧ ¬UniformlyOneWay (a := fun n => n) fun _ _ => (0 : Str 0) :=
  ⟨not_uniformlyOneWay_of_inverts (g := fun _ y => y) (by efficient) fun _ _ => rfl,
    not_uniformlyOneWay_of_inverts (g := fun _ _ => 0) (by efficient) fun _ _ => rfl⟩

/-- An inverter has to write a string of the length `a n`. If that length cannot be computed from `n` and the image in
polynomial time, then there is no inverter, and every function meets `UniformlyOneWay`. -/
theorem uniformlyOneWay_of_not_efficient_length {a b : ℕ → ℕ} (h : ¬Efficient fun n (_ : Str (b n)) => a n)
    (f : ∀ n, Str (a n) → Str (b n)) : UniformlyOneWay f := fun _ hA =>
  absurd (efficient_iff.2 (ppt_iff.1 hA).length) h

/-- If the length of the input cannot be computed in polynomial time and that of the output can, then no inverter can write
a preimage, and `UniformlyOneWay` asks for nothing. -/
theorem uniformlyOneWay_of_not_polyTime {a b : ℕ → ℕ} (ha : ¬PolyTime a) (hb : PolyTime b) (f : ∀ n, Str (a n) → Str (b n)) :
    UniformlyOneWay f := fun A hA => by
  have hb := hb.ptime
  exact (ha (hA.call (x := fun _ => 0) PTime.self (by ptime)).length.polyTime).elim

/-- A constant function on `2 ^ n` bits is efficient and meets `UniformlyOneWay`. -/
theorem uniformlyOneWay_long_const :
    Efficient (fun n (_ : Str (2 ^ n)) => (0 : Str 0)) ∧ UniformlyOneWay fun n (_ : Str (2 ^ n)) => (0 : Str 0) :=
  ⟨by efficient, uniformlyOneWay_of_not_polyTime
    (fun h => superpolynomial_two_pow.not_polyBounded (polyBounded_of_pbound h.ptime.pbound)) (by efficient) _⟩

/-- A polynomial bound on the length is not enough: for some length between `n` and `n + 1`, a constant function is
efficient and meets `UniformlyOneWay`. -/
theorem exists_short_uniformlyOneWay_const : ∃ a : ℕ → ℕ, (∀ n, n ≤ a n ∧ a n ≤ n + 1) ∧
    Efficient (fun n (_ : Str (a n)) => (0 : Str 0)) ∧ UniformlyOneWay (a := a) fun _ _ => (0 : Str 0) :=
  let ⟨a, short, hard⟩ := exists_length_not_efficient
  ⟨a, short, efficient_iff.2 (.const _), uniformlyOneWay_of_not_efficient_length hard _⟩

end Cryptography.Sanity.AttackerMachines
