import OneWayHelp.Generator.Learning
import Shared.Cryptography.OneWay.Staircase

/-!
# From a distinguisher to a test for one column

Two hybrid arguments lead from the long output of the generator to a single column. The first finds a step of the
iteration whose output is told from random. The second finds a column of the staircase whose hash is told from random,
given only what comes before each of its bits. By the leftover hash lemma, the resulting test notices when many bits of
the column are replaced by fresh ones.
-/

noncomputable section
namespace OneWayHelp.Generator
open Complexity Cryptography Hill Finset Function

variable {Ω : Type} [Finite Ω] [Nonempty Ω]

/-- How much more often the test `E`, with coins in `Ω`, accepts an output of `g` than one whose second part is replaced
by a uniform value. -/
def gap {S Y Z : Type} [Finite S] [Nonempty S] [Finite Z] [Nonempty Z] (E : Ω → Y × Z → Bool) (g : S → Y × Z) : ℝ :=
  (unif Ω).ex fun ω => (unif S).ex fun s => (unif Z).ex fun u => ((E ω (g s)).toInt : ℝ) - (E ω ((g s).1, u)).toInt

/-! ## The iteration -/

section Iteration
variable {P K : Type} {N : ℕ}

/-- The output bit of step `j`, when a generator that gains one bit is iterated on its state. -/
def output (G : K → K × F2) (j : ℕ) (k : K) : F2 := (G ((fun k => (G k).1)^[j] k)).2

/-- The test for step `i` puts uniform bits before its input, and goes on iterating after it. -/
def stepTest (G : P → K → K × F2) (D : Str N → Bool) (i : ℕ) (u : Str N) (q : P × K × F2) : Bool :=
  D fun j => if j.val < i then u j else if j.val = i then q.2.2 else output (G q.1) (j.val - (i + 1)) q.2.1

theorem sum_gap_stepTest [Finite P] [Nonempty P] [Finite K] [Nonempty K] (G : P → K → K × F2) (D : Str N → Bool) :
    ∑ i : Fin N, gap (stepTest G D i) (fun s : P × K => (s.1, G s.1 s.2)) =
      ((unif (P × K)).pr fun s => (D fun j => output (G s.1) j s.2) = true) - (unif (Str N)).pr (D · = true) := by
  let H (i : ℕ) : ℝ := (unif (Str N)).ex fun u => (unif (P × K)).ex fun s =>
    (D fun j => if j.val < i then u j else output (G s.1) (j.val - i) s.2).toInt
  have step (i : Fin N) : gap (stepTest G D i) (fun s : P × K => (s.1, G s.1 s.2)) = -(H (i + 1) - H i) := by
    simp only [gap, Law.ex_sub, Law.ex_const, neg_sub]
    refine congrArg₂ _ ?_ (Eq.trans ?_ (ex_unif_update i _).symm)
    · refine Law.ex_congr _ fun u => Law.ex_congr _ fun s =>
        congrArg (fun x => ((D x).toInt : ℝ)) (funext fun j => ?_)
      split_ifs with before here
      · rfl
      · rw [here, Nat.sub_self]; rfl
      · rw [show j.val - i = j.val - (i + 1) + 1 by omega]; rfl
    · refine Law.ex_congr _ fun u => Eq.trans ?_ (Law.ex_comm ..)
      simp only [ex_unif_pair, Law.ex_const]
      refine Law.ex_congr _ fun p => Law.ex_congr _ fun k => Law.ex_congr _ fun b =>
        congrArg (fun x => ((D x).toInt : ℝ)) (funext fun j => ?_)
      simp only [update_apply]
      split_ifs <;> first | rfl | omega
  rw [sum_congr rfl fun i _ => step i, sum_neg_distrib, sum_fin_sub H, neg_sub, ← ex_toInt, ← ex_toInt]
  simp only [H, Nat.not_lt_zero, ite_false, Nat.sub_zero, Fin.is_lt, ite_true, Law.ex_const]

end Iteration

/-! ## Hashing a column -/

section Hashing
variable {I W V : Type} [Fintype I] {ℓ t : ℕ}

/-- The hashing matrix, the side information of a column, and the hash of its bits. -/
def digest (H : Fin ℓ → I → F2) (q : I → V × F2) : ((Fin ℓ → I → F2) × (I → V)) × Str ℓ :=
  ((H, fun p => (q p).1), fun a => H a ⬝ᵥ fun p => (q p).2)

/-- A test for the hash of a column is a test for the column. -/
def hashedColumn (view : I → W → V × F2) (E : Ω → ((Fin ℓ → I → F2) × (I → V)) × Str ℓ → Bool) (rank : I ≃ Fin t)
    (k : ℕ) : Column I W V (Ω × (Fin ℓ → I → F2)) t :=
  ⟨view, fun ω q => E ω.1 (digest ω.2 q), rank, ℓ + 2 * k⟩

theorem ex_unzip {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] (φ : (I → A × B) → ℝ) :
    (unif (I → A × B)).ex φ = (unif (I → A)).ex fun a => (unif (I → B)).ex fun b => φ fun p => (a p, b p) :=
  (ex_unif_equiv (Equiv.arrowProdEquivProdArrow I (fun _ => A) fun _ => B).symm φ).symm.trans (ex_unif_pair _)

/-- With `ℓ + 2 k` fresh bits, the hash of the simulated column is nearly uniform, so the test keeps its advantage. -/
theorem hashedColumn_notices [Finite W] [Nonempty W] (view : I → W → V × F2)
    (E : Ω → ((Fin ℓ → I → F2) × (I → V)) × Str ℓ → Bool) (rank : I ≃ Fin t) (k M : ℕ) [NeZero M] (z : I → V → ℤ) :
    gap E (fun s : (Fin ℓ → I → F2) × (I → W) => digest s.1 fun p => view p (s.2 p)) - 1 / 2 ^ k -
      (hashedColumn view E rank k).scarcity M z ≤ (hashedColumn view E rank k).advantage M z := by
  classical
  let C := hashedColumn view E rank k
  have extracted (ω : Ω) (s : I → W × Fin M) :
      ((unif (Fin ℓ → I → F2)).ex fun H => (unif (I → F2)).ex fun u =>
        (E ω (digest H fun p => C.fake M z p (s p, u p))).toInt) ≤
      ((unif (Fin ℓ → I → F2)).ex fun H => (unif (Str ℓ)).ex fun v =>
        (E ω ((H, fun p => (view p (s p).1).1), v)).toInt) + (1 / 2 ^ k + if C.Scarce M z s then 1 else 0) := by
    simp only [ex_toInt]
    split_ifs with few
    · exact (Law.ex_le_const _ fun _ => Law.pr_le_one ..).trans (le_add_of_nonneg_of_le
        (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..) (le_add_of_nonneg_left (by positivity)))
    · rw [add_zero]
      exact (close_hash_subcube (ℓ := ℓ) (k := k) (fun p => (z p (view p (s p).1).1).natAbs ≤ (s p).2.val)
        (fun p => guess (z p (view p (s p).1).1)) (not_lt.1 few)).pr_le
          fun q => E ω ((q.1, fun p => (view p (s p).1).1), q.2) = true
  have scarce : C.scarcity M z = (unif (I → W × Fin M)).ex fun s => if C.Scarce M z s then 1 else 0 := by
    rw [Column.scarcity, Law.pr_eq, ex_unzip]
    exact Law.ex_congr _ fun s => Law.ex_const _ (if C.Scarce M z s then (1 : ℝ) else 0)
  rw [sub_sub, sub_le_iff_le_add, ← Law.ex_const (unif Ω) (1 / 2 ^ k + _), Column.advantage, ex_unif_pair, ← Law.ex_add]
  refine Law.ex_mono _ fun ω => ?_
  have fake := (unif (I → W × Fin M)).ex_mono (extracted ω)
  rw [Law.ex_add, Law.ex_add, Law.ex_const, ← scarce, Law.ex_comm, Law.ex_comm (unif (I → W × Fin M))] at fake
  simp only [ex_unzip, Law.ex_const] at fake
  simp only [← ex_toInt, ex_unif_pair, ex_unzip, Law.ex_sub, Law.ex_const]
  have arithmetic {a b c d : ℝ} (h : c ≤ b + d) : a - b ≤ a - c + d := by linarith
  exact arithmetic fake

end Hashing

/-! ## The staircase -/

section Staircase
variable {Z X : Type} {L C r ℓ : ℕ} (g : Z × X → Str L)

/-- A place of a column holds one bit of a copy. Its side information is the public part and the earlier bits. -/
def columnView (p : Fin L × Fin r) (w : Z × X) : (Z × Str L) × F2 := ((w.1, entriesBefore p.1 (g w)), g w p.1)

/-- What is known of each copy, given the side information `K` of the column `c` and the copies that miss it. -/
def knownCopies (c : Fin C) (rest : Fin (C + L) × Fin r → Z × X) (K : Fin L × Fin r → Z × Str L) :
    Fin (C + L) × Fin r → Z × Str L :=
  extend (copyAt c) K fun b => ((rest b).1, g (rest b))

/-- The test for the column `c` computes the earlier hashes from what is known, and makes up the later ones. -/
def columnTest {Ω : Type} (E : Ω → (Hash L r ℓ × (Fin (C + L) × Fin r → Z)) × (Fin C → Str ℓ) → Bool) (c : Fin C)
    (ω : Ω × (Fin C → Str ℓ) × (Fin (C + L) × Fin r → Z × X))
    (q : (Hash L r ℓ × (Fin L × Fin r → Z × Str L)) × Str ℓ) : Bool :=
  E ω.1 ((q.1.1, fun b => (knownCopies g c ω.2.2 q.1.2 b).1), fun c' =>
    if c'.val < c then fun a => q.1.1 a ⬝ᵥ fun p => (knownCopies g c ω.2.2 q.1.2 (copyAt c' p)).2 p.1
    else update ω.2.1 c q.2 c')

theorem columnTest_eq {Ω : Type} (E : Ω → (Hash L r ℓ × (Fin (C + L) × Fin r → Z)) × (Fin C → Str ℓ) → Bool) (c : Fin C)
    (ω : Ω) (u : Fin C → Str ℓ) (rest : Fin (C + L) × Fin r → Z × X) (H : Hash L r ℓ) (w : Fin L × Fin r → Z × X)
    (v : Str ℓ) :
    columnTest g E c (ω, u, rest) ((H, fun p => (columnView g p (w p)).1), v) =
      E ω ((staircase g C r ℓ (H, extend (copyAt c) w rest)).1, fun c' =>
        if c'.val < c then (staircase g C r ℓ (H, extend (copyAt c) w rest)).2 c' else update u c v c') := by
  have known (b : Fin (C + L) × Fin r) :
      (knownCopies g c rest (fun p => (columnView g p (w p)).1) b).1 = (extend (copyAt c) w rest b).1 ∧
      ∀ i : Fin L, b.1.val + i < c + L →
        (knownCopies g c rest (fun p => (columnView g p (w p)).1) b).2 i = g (extend (copyAt c) w rest b) i := by
    by_cases h : ∃ p, copyAt c p = b
    · obtain ⟨p, rfl⟩ := h
      simp only [knownCopies, columnView, (copyAt_injective c).extend_apply, true_and]
      exact fun i hi => ite_eq_left (by simp only [copyAt] at hi; omega)
    · simp [knownCopies, extend_apply' _ _ _ h]
  refine congrArg (E ω) (Prod.ext (Prod.ext rfl (funext fun b => (known b).1))
    (funext fun c' => ite_congr rfl (fun lt => ?_) fun _ => rfl))
  exact funext fun a => congrArg (H a ⬝ᵥ ·) (funext fun p => (known _).2 p.1 (by simp only [copyAt]; omega))

theorem sum_gap_columnTest [Finite Z] [Nonempty Z] [Finite X] [Nonempty X]
    (E : Ω → (Hash L r ℓ × (Fin (C + L) × Fin r → Z)) × (Fin C → Str ℓ) → Bool) :
    ∑ c, gap (columnTest g E c)
      (fun s : Hash L r ℓ × (Fin L × Fin r → Z × X) => digest s.1 fun p => columnView g p (s.2 p)) =
      gap E (staircase g C r ℓ) := by
  let F (k : ℕ) (ω : Ω) (u : Fin C → Str ℓ) (s : Hash L r ℓ × (Fin (C + L) × Fin r → Z × X)) : ℝ :=
    (E ω ((staircase g C r ℓ s).1, fun c => if c.val < k then (staircase g C r ℓ s).2 c else u c)).toInt
  let H (k : ℕ) : ℝ := (unif Ω).ex fun ω => (unif _).ex fun u => (unif _).ex (F k ω u)
  have whole : gap E (staircase g C r ℓ) = H C - H 0 := by
    simp only [gap, H, F, Law.ex_sub, Law.ex_const, Fin.is_lt, ite_true, Nat.not_lt_zero, ite_false]
    exact congrArg _ (Law.ex_congr _ fun ω => Law.ex_comm ..)
  rw [whole, ← sum_fin_sub H]
  refine sum_congr rfl fun c _ => ?_
  have redraw (φ : Hash L r ℓ × (Fin (C + L) × Fin r → Z × X) → ℝ) : (unif _).ex φ =
      (unif _).ex fun rest => (unif (Hash L r ℓ × (Fin L × Fin r → Z × X))).ex fun s =>
        φ (s.1, extend (copyAt c) s.2 rest) := by
    simp only [ex_unif_pair]
    refine Eq.trans (Law.ex_congr _ fun H => ?_) (Law.ex_comm (unif (Hash L r ℓ)) _ _)
    exact congrArg (·.ex fun w => φ (H, w)) (unif_bind_extend (W := Z × X) (copyAt_injective c)).symm
  rw [gap, ex_unif_pair, ← Law.ex_sub]
  refine Law.ex_congr _ fun ω => ?_
  rw [ex_unif_pair, ex_unif_update c fun u => (unif _).ex (F c ω u), ← Law.ex_sub]
  refine Law.ex_congr _ fun u => ?_
  rw [Law.ex_comm (unif (Str ℓ)), ← Law.ex_sub, redraw]
  refine Law.ex_congr _ fun rest => Law.ex_congr _ fun s => ?_
  rw [Law.ex_sub, Law.ex_const]
  simp only [digest, columnTest_eq, F]
  refine congrArg (fun x => ((E ω (_, x)).toInt : ℝ) - _) (funext fun c' => ?_)
  obtain rfl | ne := eq_or_ne c' c
  · simp [staircase, columnView, (copyAt_injective c').extend_apply]
  · rw [update_of_ne ne]
    exact if_congr (by omega) rfl rfl

end Staircase
end OneWayHelp.Generator
