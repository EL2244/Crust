import NoAdvice.Method.FairBits
import NoAdvice.Method.XorLemma
import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps

/-! # Standard LPN: from algorithms to findable advice

Suppose that a finder sometimes outputs a test that tells LPN samples from uniform. Other tests that it outputs may err
in the opposite direction, so running a random one achieves nothing. The adversary selects a good one on samples that it
draws itself, and only then looks at its challenge. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Unif
open NoisyParity (nz)

/-- No attack with `T u` coins accepts a sample of `X u` more often than one of `Y u`, by more than 1/(T u). -/
def FoolsAttacks {Ω Ω' β : ℕ → Type} [∀ u, Finite (Ω u)] [∀ u, Nonempty (Ω u)] [∀ u, Finite (Ω' u)]
    [∀ u, Nonempty (Ω' u)] [∀ u, Coded (β u)] (X : ∀ u, Ω u → β u) (Y : ∀ u, Ω' u → β u) (T : ℕ → ℕ) : Prop :=
  ∀ A : Attack β, ∀ᶠ u in Filter.atTop, ((unif _).pr fun ω : _ × _ => A.run (u, T u) (ω.1, X u ω.2) = [true]) -
    ((unif _).pr fun ω : _ × _ => A.run (u, T u) (ω.1, Y u ω.2) = [true]) ≤ 1 / T u

/-- Two samplable ensembles that no algorithm tells apart are secure against findable advice. -/
theorem secure_of_algorithms {Ω Ω' β : ℕ → Type} [∀ u, Coded (Ω u)] [∀ u, Finite (Ω u)] [∀ u, Nonempty (Ω u)]
    [∀ u, Coded (Ω' u)] [∀ u, Finite (Ω' u)] [∀ u, Nonempty (Ω' u)] [∀ u, Coded (β u)] (X : ∀ u, Ω u → β u)
    (Y : ∀ u, Ω' u → β u) {T : ℕ → ℕ} (hT : Regime T) (hΩ : Coins runCode fun p => Ω p.1)
    (hΩ' : Coins runCode fun p => Ω' p.1) (hX : PTime (ext runCode fun p => Ω p.1) fun q => X q.1.1 q.2)
    (hY : PTime (ext runCode fun p => Ω' p.1) fun q => Y q.1.1 q.2)
    (hard : HardAgainst (FoolsAttacks X Y) T) {α : Type} [HasInput α] {e : α → Unif.Tree}
    {u : α → ℕ} (hu : PBound e u) (budget : WithinBudget T u) :
    Secure e (fun a => law (X (u a))) fun a => law (Y (u a)) := by
  classical
  let gain (D : Test) (u : ℕ) (s : Unif.Tree) : ℝ :=
    ((unif _).pr fun ω => D.run (s, enc (X u ω))) - (unif _).pr fun ω => D.run (s, enc (Y u ω))
  suffices low : ∀ D, Negligible (ext e fun _ => Unif.Tree) fun p => gain D (u p.1) p.2 - 0 from fun D => by
    let D' : Test := ⟨fun p => !D.run p, PTime.app (fun _ => not) _ (.const not) D.time⟩
    refine (Filter.Eventually.and (low D) (low D')).mono fun ⟨⟨a, s⟩, k⟩ ⟨h, h'⟩ => ?_
    have flip : gain D' (u a) s = -gain D (u a) s := by
      simp only [gain, D', (by decide : ∀ b : Bool, (!b) = true ↔ ¬b = true), Law.pr_not]
      ring
    change k * (|gain D (u a) s| - 0) ≤ 1
    rcases abs_choice (gain D (u a) s) with eq | eq <;> rw [eq]
    exacts [h, flip ▸ h']
  refine fun D => Classical.byContradiction fun high => ?_
  obtain ⟨Ξ, _, _, _, draw, k, hΞ, time, hk, often⟩ := exists_sampler_of_not_negligible (gain D) (fun _ => 0) hT
    (u := fun p : Σ _ : α, Unif.Tree => u p.1) (fun p => budget p.1) (hu.pull _ ptree_ext) PTime.var high
  -- A practice problem is a sample from a side that a coin chooses.
  let win (p) (ξ : Ξ p) (ω : F2 × Ω p.1 × Ω' p.1) : Prop :=
    D.guess (draw p ξ) (if ω.1 = 1 then X p.1 ω.2.1 else Y p.1 ω.2.2) = ω.1
  have score (p ξ) : (unif _).pr (win p ξ) = 1 / 2 + 1 / 2 * gain D p.1 (draw p ξ) := by
    rw [pr_unif_prod, ex_unif_F2]
    simp only [win, Test.guess, ite_true, zero_ne_one, ite_false,
      (by decide : ∀ b : Bool, (if b then (1 : F2) else 0) = 1 ↔ b = true),
      (by decide : ∀ b : Bool, (if b then (1 : F2) else 0) = 0 ↔ ¬b = true), Law.pr_not, gain]
    rw [pr_unif_fst fun ω => D.run (draw p ξ, enc (X p.1 ω)), pr_unif_snd fun ω => D.run (draw p ξ, enc (Y p.1 ω))]
    ring
  have hJ := (PTime.const 32).mulNat hk
  obtain ⟨C, _, _, _, pick, hC, hpick, rare⟩ :=
    exists_selection (e := runCode) win hΞ (by ptime) (by simp only [win]; ptime) ((PTime.const 4).mulNat hk) hJ
  obtain ⟨c, coins, hcoins, fair⟩ := hC.exists_from_word hJ
  obtain ⟨T', fools, u₁, enough⟩ := hard c
  have root : PTree runCode fun p => runCode (p.1, Nat.nthRoot c p.2) :=
    ptime_runLength.pair (ptime_runBudget.nthRoot c)
  obtain ⟨s, hs, es⟩ : ∃ s : ∀ p : ℕ × ℕ, V p.2 → Unif.Tree, PTime (ext runCode fun p => V p.2) (fun q => s q.1 q.2) ∧
      ∀ p y, draw _ (pick _ (coins p y)) = s p y := ⟨fun p y => draw _ (pick _ (coins p y)),
        PTime.substAlong (f := draw) time (fun q : Σ p : ℕ × ℕ, V p.2 => (q.1.1, Nat.nthRoot c q.1.2))
        (root.pull _ ptree_ext) (hpick.substAlong _ (root.pull _ ptree_ext) hcoins), fun _ _ => rfl⟩
  have arguments : PTime (ext runCode fun p => V p.2 × β p.1) fun q => (s q.1 q.2.1, q.2.2) := by ptime
  obtain ⟨u₂, fails⟩ := Filter.eventually_atTop.1 (fools ⟨fun p x => [D.run (s p x.1, enc x.2)],
    .cons (D.time.call (x := fun q : Σ p : ℕ × ℕ, V p.2 × β p.1 => (s q.1 q.2.1, enc q.2.2)) arguments) .nil⟩)
  obtain ⟨v, large, good⟩ := often (u₁ + u₂ + 1)
  obtain ⟨within, few, close⟩ := fair (enough v (by omega)) (by omega)
  replace good := good _ within
  replace fails := fails v (by omega)
  replace close := close (fun t => (unif _).pr (win _ (pick _ t))) fun _ => ⟨Law.pr_nonneg .., Law.pr_le_one ..⟩
  replace rare := rare (v, Nat.nthRoot c (T' v))
  simp only [List.singleton_inj] at fails
  rw [pr_unif_prod, pr_unif_prod, ← Law.ex_sub] at fails
  replace close := close.trans_eq (congrArg (unif (V (T' v))).ex
    (funext fun y => (score _ _).trans (congrArg (fun s => 1 / 2 + 1 / 2 * gain D v s) (es (v, T' v) y))))
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul] at close
  generalize k (v, Nat.nthRoot c (T' v)) = n at good few close rare
  have pos : 0 < n := Nat.pos_of_ne_zero fun zero => by norm_num [zero] at good
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (32 * n : ℕ) := ⟨_, rfl⟩
  have εpos : 0 < ε := by rw [hε]; positivity
  have parts : (1 / n : ℝ) = 32 * ε ∧ (1 / (4 * n : ℕ) : ℝ) = 8 * ε := by
    have : (n : ℝ) ≠ 0 := by positivity
    rw [hε]
    push_cast
    constructor <;> field_simp <;> norm_num
  have below {x : ℝ} (h : (32 * n : ℕ) ≤ x) : 1 / x ≤ ε := hε ▸ one_div_le_one_div_of_le (by positivity) h
  have small : 32 * ε ≤ 1 := parts.1 ▸ div_le_one_of_le₀ (Nat.one_le_cast.2 pos) (Nat.cast_nonneg _)
  have trained := le_trans (rare (1 / 2 + 8 * ε) (good.trans (mul_le_mul (Nat.cast_le.2 (by omega))
    (Law.pr_mono _ fun ξ h => by rw [score]; linarith [parts.1, parts.2]) (Law.pr_nonneg ..) (Nat.cast_nonneg _))))
    (below (by exact_mod_cast Nat.lt_two_pow_self.le))
  have mean := (unif (C (v, Nat.nthRoot c (T' v)))).const_le_ex (c := 1 / 2 + 8 * ε)
    (φ := fun t => (unif _).pr (win _ (pick _ t)) + if (unif _).pr (win _ (pick _ t)) < 1 / 2 + 8 * ε then 1 else 0)
    fun t => by split_ifs <;> linarith [Law.pr_nonneg (unif _) (win _ (pick _ t))]
  rw [Law.ex_add, ← Law.pr_eq] at mean
  have combine {x y z w : ℝ} (_ : 1 / 2 + 8 * ε ≤ x + y) (_ : y ≤ ε) (_ : x - z ≤ 1 / 2 + 1 / 2 * w) (_ : z ≤ ε)
    (_ : w ≤ ε) : False := by linarith
  exact combine mean trained close (below (by linarith)) (fails.trans (below (Nat.cast_le.2 few)))

/-- LPN samples, with the equations indexed by I, the unknowns by K, and noise that is a function ν of a coin. -/
def lpn {I K N : Type} [Fintype K] (ν : N → F2) (ω : (I → K → F2) × (K → F2) × (I → N)) : (I → K → F2) × (I → F2) :=
  (ω.1, fun i => ∑ j, ω.1 i j * ω.2.1 j + ν (ω.2.2 i))

/-- The noise rate `a u / b u` is at most 2^-u, and is written in unary in time polynomial in 2^u. -/
structure LowNoise (a b : ℕ → ℕ) : Prop where
  numerator : PTime (fun u => enc (2 ^ u)) a
  denominator : PTime (fun u => enc (2 ^ u)) b
  pos : ∀ u, 0 < b u
  low : ∀ u, a u * 2 ^ u ≤ b u

/-- The assumption in working form: the noise comes from a die with `b u` sides. -/
def LpnHard (q C : ℕ) (a b : ℕ → ℕ) (T : ℕ → ℕ) : Prop := ∀ _ : ∀ u, NeZero (b u),
  FoolsAttacks (fun u => lpn (I := Fin (((2 ^ u) ^ q) ^ C)) (K := Fin ((2 ^ u) ^ q))
    fun die : Fin (b u) => if die.1 < a u then 1 else 0) (fun _ y => y) T

variable {a b T : ℕ → ℕ} {q C : ℕ} {α : Type} {e : α → Unif.Tree} {u : α → ℕ}

theorem LowNoise.ptime (h : LowNoise a b) (hu : PTime e fun x => 2 ^ u x) :
    PTime e (fun x => a (u x)) ∧ PTime e fun x => b (u x) := ⟨h.numerator.pull u hu, h.denominator.pull u hu⟩

/-- If no algorithm is a good test for LPN, then no algorithm finds one (Lemmas 9.5 and 9.6). -/
theorem LpnHard.secure [∀ u, NeZero (b u)] [HasInput α] (low : LowNoise a b) (hT : Regime T)
    (hard : HardAgainst (LpnHard q C a b) T) (hu : PBound e u) (budget : WithinBudget T u) :
    LooksUniform e fun x => lpn (I := Fin (((2 ^ u x) ^ q) ^ C)) (K := Fin ((2 ^ u x) ^ q))
      fun die : Fin (b (u x)) => if die.1 < a (u x) then 1 else 0 := by
  obtain ⟨ha, hb⟩ := low.ptime ptime_runLength
  have hn := ptime_runLength.powConst q
  have hm := hn.powConst C
  exact secure_of_algorithms (fun u => lpn (I := Fin (((2 ^ u) ^ q) ^ C)) (K := Fin ((2 ^ u) ^ q))
    fun die : Fin (b u) => if die.1 < a u then 1 else 0) (fun _ y => y) hT (by ptime) (by ptime)
    (by unfold lpn; ptime) .var (fun c => let ⟨T', h, le⟩ := hard c; ⟨T', h ‹_›, le⟩) hu budget

end NoAdvice
