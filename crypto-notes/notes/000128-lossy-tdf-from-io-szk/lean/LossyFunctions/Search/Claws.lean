import LossyFunctions.Search.UniformOutputs

/-!
# Claws

Line (c) of Theorem 11.1, which concerns the candidate of Huang, Shmueli, Vaikuntanathan and Zhandry. The table has two
halves, and one of the two given circuits is planted in each. Both are one-to-one, so every collision is a claw.
-/

noncomputable section
namespace LossyFunctions.Search
open Complexity Cryptography Filter Function Regime

section
variable {n ℓ v m : ℕ}

/-- A permutation, extended with bits that it copies. -/
theorem injective_splice {f : Str m → Str m} (hf : Injective f) (le : m ≤ v) :
    Injective fun w : Str v => splice m (fit v (f (fit m w))) w := fun _ _ e =>
  let ⟨front, rest⟩ := (splice_eq_iff le).1 e
  funext fun j => (lt_or_ge j.val m).elim (fit_eq_iff.1 (hf front) j) (rest j)

/-- Two functions, each repeated in all the rows of its own half. -/
def inHalves (n ℓ : ℕ) (f : Bool → Str v → Str v) (x : Bool × Str n) : Str n :=
  if x.1 = true then hat n ℓ n (f true) x.2 else hat n ℓ n (f false) x.2

/-- Two positions in different halves, with that in the first half first. -/
def inOrder (x : (Bool × Str n) × Bool × Str n) : Str n × Str n :=
  if x.1.1 = true then (x.2.2, x.1.2) else (x.1.2, x.2.2)

theorem Collides.claw {f : Bool → Str v → Str v} {x : (Bool × Str n) × Bool × Str n} (h : Collides (inHalves n ℓ f) x)
    (rows : n = ℓ + v) (inj : ∀ b, Injective (f b)) :
    f false (cut ℓ v (inOrder x).1).2 = f true (cut ℓ v (inOrder x).2).2 := by
  replace inj (b) := hat_injective (inj b) rows rows.ge
  refine ((hat_eq_iff rows.ge).1 ?_).2
  obtain ⟨⟨_ | _, x⟩, _ | _, x'⟩ := x
  exacts [absurd (congrArg _ (inj false h.2)) h.1, h.2, h.2.symm, absurd (congrArg _ (inj true h.2)) h.1]

end

variable [Regime] [Attackers] {u ℓ n k : Scale} {P : PermutableFamily}

/-- The program is the table that forgets the half, behind a permutation of each half. -/
theorem Finder.exists_halves {A : ∀ i, (Str (n i + 1) → Str (n i)) → Law (Str (n i + 1) × Str (n i + 1))}
    (hA : Finder k A) (nk : n ≪ k) (hP : P.Hides) :
    ∃ B : ∀ i, (Bool × Str (n i) → Str (n i)) → Law ((Bool × Str (n i)) × Bool × Str (n i)),
      Finder n B ∧ BlindToSwapsInHalves n (fun i => success (B i)) ∧
        ∀ i, success (B i) Prod.snd = (unif _).ex fun K => success (A i) (pairOfPermutations P (n i) (k i) K) := by
  have hπ := hP.isPermutable (m := fun i => n i) nk (by small)
  let place (i) (K : Str (k i) × Str (k i)) (x : Str (n i + 1)) : Bool × Str (n i) :=
    (decide (x 0 ≠ 0), P.perm (k i) (n i) (if decide (x 0 ≠ 0) = true then K.2 else K.1) (Fin.tail x))
  have inj (i K) : Injective (place i K) := fun x x' e => by
    have first : x 0 = x' 0 :=
      (by decide : ∀ a b : F2, decide (a ≠ 0) = decide (b ≠ 0) → a = b) _ _ (congrArg Prod.fst e)
    have rest : Fin.tail x = Fin.tail x' := by simpa [place, first] using e
    rw [← Fin.cons_self_tail x, first, rest, Fin.cons_self_tail]
  have mean (i) := success_disguise (A i) (inj i) (e := fun _ y => y) fun _ => injective_id
  have swaps := hπ.blindToSwapsInHalves nk.le
    (F := fun i g => success (A i) fun x => g (decide (x 0 ≠ 0), Fin.tail x)) fun g _ => hA.observer _ (by small)
  refine ⟨_, (hA.disguise place (fun i _ (y : Str (n i)) => y) (by dsimp only [place]; small [hπ.forward])
    (by small)).mono nk.le, fun g hg half a b => (swaps g hg half a b).congr (mean · _) (mean · _), fun i => ?_⟩
  refine (mean i _).trans (Law.ex_congr _ fun K => congrArg _ (funext fun x => ?_))
  by_cases h : x 0 = 0 <;> simp [place, pairOfPermutations, h]

variable [HasGenerator]

/-- Two planted permutations pass for the identity, one half after the other. -/
theorem near_of_injective {v : Index → ℕ} {F : ∀ i, (Bool × Str (n i) → Str (n i)) → ℝ} (hF : Observer n F)
    (swaps : BlindToSwapsInHalves n F) (uℓ : u ≪ ℓ) (ℓn : ℓ ≪ n) (f : ∀ i, Bool → Str (v i) → Str (v i))
    (hf : ∀ b, Small n fun i => f i b) (inj : ∀* i, n i = ℓ i + v i ∧ ∀ b, Injective (f i b)) :
    (fun i => F i (inHalves (n i) (ℓ i) (f i))) ~[u] fun i => F i Prod.snd := by
  have step (b : Bool) (other : ∀ i, Str (n i) → Str (n i)) (hother : Small n other) :
      (fun i => F i fun x => if x.1 = b then hat (n i) (ℓ i) (n i) (f i b) x.2 else other i x.2) ~[u]
        fun i => F i fun x => if x.1 = b then x.2 else other i x.2 := by
    refine (near_of_same_law (fun g _ => hF _ (by small)) (swaps.half b hother) uℓ ℓn (by small) _
      (fun i => truncation (v i)) (hf b) (by small [hf b]) (inj.mono fun i h => ⟨h.1, ?_⟩)).trans
        (.of_eventuallyEq (inj.mono fun i h => ?_))
    · exact (law_bijective (Finite.injective_iff_bijective.1 (h.2 b))).trans
        (law_of_regular (regular_truncation le_rfl le_rfl) (by simp)).symm
    · rw [hat_truncation h.1 le_rfl, ← h.1]
      simp only [truncation, fit_self]
  refine (step true (fun i => hat (n i) (ℓ i) (n i) (f i false)) (by small [hf false])).trans
    ((step false (fun _ x => x) (by small)).congr ?_ ?_)
  all_goals exact fun i => congrArg _ (funext fun ⟨b, _⟩ => by cases b <;> rfl)

/-- **Line (c).** If claws of two permutations are hard to find in the worst case, then so are those of two
pseudorandom ones. -/
theorem pairOfPermutations_vanishes (un : u ≪ n) (nk : n ≪ k) (hP : P.Hides)
    (hard : NoAttackerSolves u fun s (f : TwoCircuits) y => (∀ b, Bijective (f.run b)) → IsClaw s f y)
    {A : ∀ i, (Str (n i + 1) → Str (n i)) → Law (Str (n i + 1) × Str (n i + 1))} (hA : Finder k A) :
    Vanishes fun i => (unif _).ex fun K => success (A i) (pairOfPermutations P (n i) (k i) K) := by
  obtain ⟨B, hB, swaps, real⟩ := hA.exists_halves nk hP
  obtain ⟨ℓ, uℓ, ℓn⟩ := un.exists_between
  obtain ⟨v, hv, rows⟩ : ∃ v, Poly n v ∧ ∀* i, n i = ℓ i + v i ∧ u i ≤ v i :=
    ⟨fun i => n i - ℓ i, by small,
      (Poly.le (f := fun i => ℓ i + u i) (by small) ℓn).mono fun _ _ => by dsimp only; omega⟩
  choose inputs U hinputs hU spec using exists_evaluator_of_two un.le v hv
  obtain ⟨extended, hextended, extended_eq⟩ : ∃ extended : ∀ i, Str (u i) → Bool → Str (v i) → Str (v i),
      (∀ b, Small₂ n fun i a => extended i a b) ∧ ∀ i (f : TwoCircuits), codeLength f ≤ u i →
        ∀ b, extended i (input (u i) f) b = fun w => splice f.1 (fit (v i) (f.run b (fit f.1 w))) w :=
    ⟨fun i a b w => splice (inputs b i a) (U b i a w) w, fun b => by small [hinputs b, hU b],
      fun i f short b => by simp only [spec b i f short]⟩
  obtain ⟨f, hf, fails⟩ := hB.exists_failure hard checkable_isClaw (fun i p => inHalves (n i) (ℓ i) (extended i p.1))
    (fun i x => answer (ℓ i) (v i) (u i) (inOrder x)) (by small [hextended false, hextended true]) (by small)
  let planted (i) := extended i (input (u i) (f i))
  have fits : ∀* i, (f i).1 ≤ u i := hf.mono fun i h => by have := add_le_codeLength (f i); omega
  have inj : ∀* i, n i = ℓ i + v i ∧ ∀ b, Injective (planted i b) := by
    filter_upwards [hf, rows, fits] with i hf rows fits
    simp only [planted, extended_eq i _ hf.2]
    exact ⟨rows.1, fun b => injective_splice (hf.1 b).1 (fits.trans rows.2)⟩
  -- Every collision of the planted table solves the instance.
  have rare : Vanishes fun i => success (B i) (inHalves (n i) (ℓ i) (planted i)) := by
    refine (fails fun _ => 0).mono ?_
    filter_upwards [hf, rows, fits, inj] with i hf rows fits inj x collides
    have claw := collides.claw inj.1 inj.2
    simp only [planted, extended_eq i _ hf.2, splice_eq_iff (fits.trans rows.2)] at claw
    simpa only [IsClaw, answer, fit_fit (.inr fits)] using claw.1
  -- And that table passes for the real one.
  have passes := near_of_injective hB.observer swaps uℓ ℓn planted
    (fun b => by dsimp only [planted]; small [hextended b]) inj
  exact (rare.of_near passes).congr (.of_forall real)

end LossyFunctions.Search
