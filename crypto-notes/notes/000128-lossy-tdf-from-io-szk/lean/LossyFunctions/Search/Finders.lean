import LossyFunctions.Hybrids.Hardness

/-!
# Attackers who look for collisions

An attacker on an obfuscated program answers with a pair of inputs. As far as anyone can tell, the distribution of this
pair depends only on the program's truth table. A *finder* is such a map from tables to distributions. All three
reductions of Theorem 11.1 plant an instance in a table, show the table to the finder between permutations of their
own, and carry the answer back.
-/

noncomputable section
namespace LossyFunctions.Search
open Complexity Cryptography Filter Function Regime

section
variable {R X X' Y Y' : Type} [Finite R] [Nonempty R]

/-- The pair `x` is a collision of `g`. -/
def Collides (g : X → Y) (x : X × X) : Prop := x.1 ≠ x.2 ∧ g x.1 = g x.2

/-- The probability that `A` finds a collision of `g`. -/
def success (A : (X → Y) → Law (X × X)) (g : X → Y) : ℝ := (A g).pr (Collides g)

/-- Show `A` the table `g` between the random maps `d` and `e`, and carry its answer back through `d`. -/
def disguise (A : (X → Y) → Law (X × X)) (d : R → X → X') (e : R → Y' → Y) (g : X' → Y') : Law (X' × X') :=
  (unif R).bind fun ρ => (A fun x => e ρ (g (d ρ x))).map fun x => (d ρ x.1, d ρ x.2)

theorem pr_disguise (A : (X → Y) → Law (X × X)) (d : R → X → X') (e : R → Y' → Y) (g : X' → Y') (E : X' × X' → Prop) :
    (disguise A d e g).pr E = (unif R).ex fun ρ => (A fun x => e ρ (g (d ρ x))).pr fun x => E (d ρ x.1, d ρ x.2) := by
  simp only [disguise, Law.pr_bind, Law.pr_map]

theorem success_disguise (A : (X → Y) → Law (X × X)) {d : R → X → X'} {e : R → Y' → Y} (hd : ∀ ρ, Injective (d ρ))
    (he : ∀ ρ, Injective (e ρ)) (g : X' → Y') :
    success (disguise A d e) g = (unif R).ex fun ρ => success A fun x => e ρ (g (d ρ x)) :=
  (pr_disguise ..).trans (Law.ex_congr _ fun ρ => Law.pr_congr _ fun _ => and_congr (hd ρ).ne_iff (he ρ).eq_iff.symm)

end

variable [Regime] {u s t : Scale}

/-! ## Negligible probabilities -/

/-- `p` is below every inverse polynomial in the attacker's size. -/
def Vanishes (p : Index → ℝ) : Prop := Alike p fun _ => 0

namespace Vanishes
variable {X J : Index → Type} {μ : ∀ i, Law (X i)} {E E' : ∀ i, X i → Prop} {p q : Index → ℝ} {m : Index → ℕ}

theorem of_near (h : Vanishes p) (near : p ~[s] q) : Vanishes q := near.alike.symm.trans h

theorem congr (h : Vanishes p) (e : ∀* i, p i = q i) : Vanishes q := h.of_near (s := ⊤) (.of_eventuallyEq e)

theorem of_pr_le (h : Vanishes p) (hm : Poly ⊤ m) (le : ∀* i, (μ i).pr (E i) ≤ m i * p i) :
    Vanishes fun i => (μ i).pr (E i) :=
  Alike.of_le_mul h hm (le.mono fun i le => by
    rw [sub_zero, sub_zero, abs_of_nonneg (Law.pr_nonneg _ _)]
    exact le.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)))

theorem mono (h : Vanishes fun i => (μ i).pr (E i)) (imp : ∀* i, ∀ x, E' i x → E i x) :
    Vanishes fun i => (μ i).pr (E' i) :=
  h.of_pr_le (.const 1) (imp.mono fun i imp => by simpa using (μ i).pr_mono imp)

/-- The union bound, for polynomially many events. -/
theorem union [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] (E : ∀ i, J i → X i → Prop)
    (few : Poly ⊤ fun i => Fintype.card (J i)) (h : ∀ j : ∀ i, J i, Vanishes fun i => (μ i).pr (E i (j i))) :
    Vanishes fun i => (μ i).pr fun x => ∃ j, E i j x := by
  choose j _ likeliest using fun i => Finset.univ.exists_max_image (fun j => (μ i).pr (E i j)) Finset.univ_nonempty
  exact (h j).of_pr_le few
    (.of_forall fun i => (μ i).pr_exists_le_card_mul_const fun j => likeliest i j (Finset.mem_univ j))

end Vanishes

/-! ## Finders -/

/-- A small circuit checks a proposed solution, given the instance. -/
def Checkable {α : Type} [Coded α] (u : Scale) (solves : ∀ s, α → Str s × Str s → Prop) : Prop :=
  ∃ check : ∀ i, Str (u i) → Str (u i) × Str (u i) → Prop, Small₂ ⊤ check ∧
    ∀ i a y, codeLength a ≤ u i → (check i (input (u i) a) y ↔ solves (u i) a y)

variable [Attackers] {K R X X' Y Y' : Index → Type} [∀ i, Bits (K i)] [∀ i, Bits (R i)] [∀ i, Bits (X i)]
  [∀ i, Bits (X' i)] [∀ i, Bits (Y i)] [∀ i, Bits (Y' i)]

/-- On any table that a small circuit computes from a key, a reduction that holds the key can draw the answer of `A`. -/
structure Finder (s : Scale) (A : ∀ i, (X i → Y i) → Law (X i × X i)) : Prop where
  simulate {K : Index → Type} [∀ i, Bits (K i)] [∀ i, Data (K i)] (g : ∀ i, K i → X i → Y i) (hg : Small₂ s g) :
    ∃ B : ∀ i, K i → Law (X i × X i), Feasible B ∧ ∀ (k : ∀ i, K i) (E : ∀ i, X i × X i → Prop), Small ⊤ E →
      (fun i => (A i (g i (k i))).pr (E i)) ~[s] fun i => (B i (k i)).pr (E i)

namespace Finder
variable {A : ∀ i, (X i → Y i) → Law (X i × X i)}

theorem mono (hA : Finder t A) (le : s ≤ t) : Finder s A :=
  ⟨fun g hg => (hA.simulate g (Small.mono hg le)).imp fun _ h => ⟨h.1, fun k E hE => (h.2 k E hE).mono le⟩⟩

variable [∀ i, Data (K i)] [∀ i, Coins (R i)] [∀ i, Data (X i)] [∀ i, Data (X' i)]

theorem estimable (hA : Finder s A) (g : ∀ i, K i → X i → Y i) (E : ∀ i, K i → X i × X i → Prop) (hg : Small₂ s g)
    (hE : Small₂ ⊤ E) : Estimable s fun i k => (A i (g i k)).pr (E i k) :=
  let ⟨_, hB, same⟩ := hA.simulate g hg
  (Estimable.pr hB hE).of_near fun k => same k (fun i x => E i (k i) x) (by small)

theorem observer [∀ i, Data (Y i)] (hA : Finder s A) : Observer s fun i => success (A i) :=
  fun g hg => hA.estimable g (fun i k => Collides (g i k)) hg (by small)

theorem disguise (hA : Finder s A) (d : ∀ i, R i → X i → X' i) (e : ∀ i, R i → Y' i → Y i) (hd : Small₂ s d)
    (he : Small₂ s e) : Finder s fun i => disguise (A i) (d i) (e i) := by
  refine ⟨fun {K} _ _ g hg => ?_⟩
  obtain ⟨B, hB, same⟩ := hA.simulate (fun i (p : K i × R i) x => e i p.2 (g i p.1 (d i p.2 x))) (by small)
  refine ⟨_, (Small.feasible_law (f := fun i (_ : K i) (ρ : R i) => ρ) (by small)).bind
    (B := fun i k ρ => (B i (k, ρ)).map fun x => (d i ρ x.1, d i ρ x.2))
    (hB.map (f := fun i p x => (d i p.2 x.1, d i p.2 x.2)) (by small)), fun k E hE => ?_⟩
  simp only [pr_disguise, Law.pr_bind, Law.pr_map, ex_law]
  exact .ex _ fun ρ => same (fun i => (k i, ρ i)) (fun i x => E i (d i (ρ i) x.1, d i (ρ i) x.2)) (by small)

/-- **Using worst-case hardness.** However instances of a hard search problem are planted in a table, there is one
instance that the finder almost never solves. The reduction may try all values of a number `j ≤ u`. -/
theorem exists_failure {α : Type} [Coded α] [Nonempty α] {promise : α → Prop} {solves : ∀ s, α → Str s × Str s → Prop}
    (hA : Finder s A) (hard : NoAttackerSolves u fun s a y => promise a → solves s a y) (checkable : Checkable u solves)
    (plant : ∀ i, Str (u i) × Fin (u i + 1) → X i → Y i) (answer : ∀ i, X i × X i → Str (u i) × Str (u i))
    (hplant : Small₂ s plant) (hanswer : Small ⊤ answer) :
    ∃ a : Index → α, (∀* i, promise (a i) ∧ codeLength (a i) ≤ u i) ∧ ∀ j : ∀ i, Fin (u i + 1),
      Vanishes fun i => (A i (plant i (input (u i) (a i), j i))).pr fun x => solves (u i) (a i) (answer i x) := by
  obtain ⟨check, hcheck, checks⟩ := checkable
  obtain ⟨B, hB, same⟩ := hA.simulate plant hplant
  -- The reduction guesses `j` with `b` coins.
  obtain ⟨b, few, enough, -⟩ := Poly.exists_digits (s := ⊤) (f := fun i => u i + 1) (by small)
  have coins : Short ⊤ fun i => Str (b i) := .tuple (few.of_le (.of_forall fun _ => Nat.lt_two_pow_self.le)) .const
  obtain ⟨guess, hguess, onto⟩ : ∃ guess : ∀ i, Str (b i) → Fin (u i + 1), Small ⊤ guess ∧ ∀ i, Surjective (guess i) :=
    ⟨_, (Small.id coins).table (fun i ρ => Fin.ofNat (u i + 1) (num ρ)) (by simpa using few) (by small), fun i j =>
      ⟨bin (b i) j, Fin.ext (by simp only [num_bin (j.2.trans (enough i))]; exact Nat.mod_eq_of_lt j.2)⟩⟩
  have reduction := (Small.feasible_law (f := fun i (_ : Str (u i)) => guess i) (by small)).bind
    (B := fun i a j => (B i (a, j)).map (answer i)) (hB.map (f := fun i _ => answer i) (by small))
  by_contra always
  suffices Vanishes fun _ => 1 from (Alike.bound this _ (.const 2)).exists.elim fun _ h => by norm_num at h
  refine hard.alike promise reduction hcheck (.of_forall fun i a y short h ha => (checks i a y short).1 (h ha))
    fun a ha (rare : Vanishes _) => absurd ⟨a, ha, fun j => ?_⟩ always
  refine ((rare.of_pr_le few (.of_forall fun i => ?_)).of_near (same (fun i => (input (u i) (a i), j i))
    (fun i x => check i (input (u i) (a i)) (answer i x)) (by small)).symm).mono
      (ha.mono fun i ha x => (checks i _ _ ha.2).2)
  obtain ⟨ρ, right⟩ := onto i (j i)
  have := (unif (Str (b i))).mass_mul_le_ex (fun ρ => (B i (input (u i) (a i), guess i ρ)).pr_nonneg fun x =>
    check i (input (u i) (a i)) (answer i x)) ρ
  rw [right, mass_unif, one_div, inv_mul_le_iff₀ (by simp)] at this
  simpa [Law.pr_bind] using this

end Finder

end LossyFunctions.Search
