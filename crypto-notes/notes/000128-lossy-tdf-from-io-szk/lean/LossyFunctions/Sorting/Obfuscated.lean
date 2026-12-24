import LossyFunctions.Cycle.Compile
import LossyFunctions.Search.Planting
import LossyFunctions.Setting.Classical
import Shared.Cryptography.OneWay.Generator

/-!
# Theorem 7.4, for obfuscated programs

The statement in ordinary terms: a regular circuit, repeated in many rows and put between the two permutations, passes
for the key that loses as many bits.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime Circuits Search

/-- The program of Construction 6.6: the table `g` between the input permutation and the output permutation. -/
def scrambled (P : PermutableFamily) {n N : ℕ} (g : Str n → Str N) (k : ℕ) (K : Str k × Str k) (x : Str n) : Str N :=
  (P.perm k N K.2).symm (g (P.perm k n K.1 x))

/-- An observer that is blind to swaps and names cannot tell `f̂` from the truncation that loses as many bits. -/
theorem Blind.near_hat [Regime] [Attackers] [HasGenerator] {u ℓ n : Scale} {j : Index → ℕ}
    {F : ∀ i, (Str (n i) → Str (2 * n i - 1)) → ℝ} (hF : Blind n F) (uℓ : u ≪ ℓ) {f : ∀ i, Str (n i - ℓ i) → Str (n i)}
    (hf : Small n f) (shape : ∀* i, ℓ i + 3 ≤ n i ∧ j i ≤ n i - ℓ i ∧ Regular (2 ^ j i) (f i)) :
    (fun i => F i (hat (n i) (ℓ i) _ (f i))) ~[u] fun i => F i (truncation (n i - j i)) := by
  have le : ℓ ≤ n := shape.mono fun _ h => by omega
  obtain ⟨e, he, inj⟩ := Short.exists_string (s := n) (N := fun i => 2 * n i - 1)
    (X := fun i => Option (Str (ℓ i) × Bool × Str (n i))) (by small) (by small)
  replace inj : ∀* i, Injective (e i) := shape.mono fun i h => inj i (by simp; omega)
  have rows := hF.recode (d := fun i => cut (ℓ i) (n i - ℓ i)) (by small) he
    (shape.mono fun i h => cut_bijective (by omega)) inj
  have rename {g : ∀ i, Str (n i - ℓ i) → Str (n i)} (hg : Small n g) :=
    hF.names (fun i => hat (n i) (ℓ i) _ (g i)) (fun i x => e i (inEveryRow (g i) (cut (ℓ i) (n i - ℓ i) x)))
      (by small) (by small) (by
        filter_upwards [shape, inj] with i h inj x x'
        simp [hat_eq_iff (show ℓ i + n i ≤ 2 * n i - 1 by omega), inj.eq_iff, inEveryRow])
  have short : Small n fun i => (truncation (n i - ℓ i - j i) : Str (n i - ℓ i) → Str (n i)) := by small
  refine ((rename hf).mono (uℓ.le.trans le)).trans ((rows.near_of_regular uℓ le (by simp) hf short
    (shape.mono fun _ h => h.2.2) (shape.mono fun i h => ?_)).trans (((rename short).mono (uℓ.le.trans le)).symm.trans
      (.of_eventuallyEq (shape.mono fun i h => ?_))))
  · simpa only [Nat.sub_sub_self h.2.1] using
      regular_truncation (v := n i - ℓ i) (m := n i) (c := n i - ℓ i - j i) (by omega) (by omega)
  · rw [hat_truncation (by omega) (by omega), show ℓ i + (n i - ℓ i - j i) = n i - j i by omega]

/-- **Theorem 7.4.** Let the rows be named by `ℓ n ≥ n ^ Ω(1)` bits. At all large enough sizes, and uniformly in the
`2 ^ j`-to-one function `f` with at most `n ^ a` gates, the obfuscation of `f̂` between the two permutations is
indistinguishable from a key that keeps `n - j` bits. -/
theorem regular_passes_for_key {O : PerfectObfuscator} {P : PermutableFamily}
    (oneWay : OneWayFunctionExists Subexponentially) (hO : O.Secure) (hP : P.Secure) (a : ℕ) :
    ∀ᶠ d in atTop, ∀ S : Sizes, S.Exceed d → ∀ ℓ, IsRoot ℓ → Polynomially fun n T ε =>
      ∀ (j : ℕ) (f : Str (n - ℓ n) → Str n), ℓ n + 3 ≤ n → j ≤ n - ℓ n → Regular (2 ^ j) f → HasCirc f (n ^ a) →
        O.Confuses (S.size n) (scrambled P (hat n (ℓ n) (2 * n) f) (S.k n)) (keeping P (fun _ => n - j) n (S.k n)) T ε := by
  refine polynomially_of_settings (fun ℓ n k size T ε => ∀ (j : ℕ) (f : Str (n - ℓ) → Str n), ℓ + 3 ≤ n → j ≤ n - ℓ →
      Regular (2 ^ j) f → HasCirc f (n ^ a) →
        O.Confuses size (scrambled P (hat n ℓ (2 * n) f) k) (keeping P (fun _ => n - j) n k) T ε)
    (fun _ _ _ _ _ _ _ _ h hS hε j f room le regular circuit C C' e e' =>
      (h j f room le regular circuit C C' e e').mono hS hε) fun u ℓ n k size setting => ?_
  have := hasGenerator oneWay.generatorExists
  refine (uniformly (X := fun i => ℕ × (Str (n i - ℓ i) → Str (n i)))
    (P := fun i p => (ℓ i + 3 ≤ n i ∧ p.1 ≤ n i - ℓ i ∧ Regular (2 ^ p.1) p.2) ∧ HasCirc p.2 (n i ^ a))
    (Q := fun i p => O.Confuses (size i) (scrambled P (hat (n i) (ℓ i) (2 * n i) p.2) (k i))
      (keeping P (fun _ => n i - p.1) (n i) (k i)) (T i) (1 / T i)) fun p hp => ?_).mono
    fun i h j f room le regular circuit => h (j, f) ⟨⟨room, le, regular⟩, circuit⟩
  refine confuses (obfuscator_hides hO) setting.fits _ _ fun F hF => ?_
  have hides : P.Hides := permutations_hide hP
  have hπ := hides.isPermutable (m := fun i => n i) setting.nk (by small)
  have hσ := hides.isPermutable (m := fun i => 2 * n i) setting.nk (by small)
  have blind := blind_scrambled (m := fun i => 2 * n i - 1) hπ hσ setting.nk.le (by small)
    (n.two_le.mono fun i h => by omega) hF
  have hf : Small n fun i => (p i).2 := ⟨by small, by small, _, (Poly.scale le_rfl).pow a, hp.mono fun _ h => h.2⟩
  refine (blind.near_hat setting.ur hf (hp.mono fun _ h => h.1)).alike.of_le_mul (.const 1) ?_
  filter_upwards [hp] with i hp
  have pad {c : ℕ} (h : c ≤ 2 * n i - 1) (y : Str c) : fit (2 * n i) (fit (2 * n i - 1) y) = fit (2 * n i) y :=
    fit_fit (.inl h) y
  simp only [permuteInputs, permuteOutputs, truncation, hat, pad (show ℓ i + n i ≤ 2 * n i - 1 by omega),
    pad (show n i - (p i).1 ≤ 2 * n i - 1 by omega), ex_unif_pair, Nat.cast_one, one_mul]
  exact le_rfl

/-- The programs in that theorem have circuits of the padded size. -/
theorem scrambled_fits (P : PermutableFamily) (a : ℕ) : ∀ᶠ d in atTop, ∀ S : Sizes, S.Exceed d → ∀ ℓ, IsRoot ℓ →
    ∀ᶠ n in atTop, ∀ f : Str (n - ℓ n) → Str n, HasCirc f (n ^ a) → ∀ K, ∃ C : Gates (Fin (S.size n)) (Fin (S.size n)) (S.size n),
      C.run = widen (S.size n) (scrambled P (hat n (ℓ n) (2 * n) f) (S.k n) K) := by
  refine (polynomially_of_settings (fun ℓ n k size _ _ => ∀ f : Str (n - ℓ) → Str n, HasCirc f (n ^ a) → ∀ K,
      ∃ C : Gates (Fin size) (Fin size) size, C.run = widen size (scrambled P (hat n ℓ (2 * n) f) k K))
    (fun _ _ _ _ _ _ _ _ h _ _ => h) fun u ℓ n k size setting => ?_).mono fun d h S exceeds ℓ root => h S exceeds ℓ root 0
  refine uniformly (X := fun i => Str (n i - ℓ i) → Str (n i)) fun f hf => ?_
  have nk := setting.nk.le
  have ℓk := setting.rn.trans nk
  have hf : Small k f := ⟨by small, by small, _, (Poly.scale nk).pow a, hf⟩
  have π : Small₂ k fun i K x => P.perm (k i) (n i) K x :=
    Small.of_efficient P.perm_efficient (by ptime) (by ptime) (fun i => (k i, n i)) (by small)
  have σ : Small₂ k fun i K x => (P.perm (k i) (2 * n i) K).symm x :=
    Small.of_efficient P.inverse_efficient (by ptime) (by ptime) (fun i => (k i, 2 * n i)) (by small)
  have table : Small k fun i => hat (n i) (ℓ i) (2 * n i) (f i) := by small
  obtain ⟨p, hp, circuit⟩ := (show Small₂ k fun i => scrambled P (hat (n i) (ℓ i) (2 * n i) (f i)) (k i) by
    unfold scrambled; small).circuit
  filter_upwards [circuit, hp.le setting.fits] with i circuit le K
  obtain ⟨C, run⟩ := hasCirc_iff_gates.1 ((hasCirc_widen (circuit.mono le)).comp_proj
    (f := fun x : Str (size i) => (K, x)) (.prodMk (.const K) .id))
  refine ⟨C.rename Sigma.fst fun j => ⟨j, ()⟩, funext fun x => ?_⟩
  rw [Gates.run_rename]
  exact funext fun j => congrFun (run x) ⟨j, ()⟩

end LossyFunctions
