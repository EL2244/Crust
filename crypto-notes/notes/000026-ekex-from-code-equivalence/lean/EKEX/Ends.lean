import EKEX.Ends.Deafness

/-! # The two ends of a run

The first message and the samples rest on one fact: the syndrome of a short vector looks uniform. This too follows from code
equivalence, in three steps.

1. An observer who tells the two apart can tell whether a random vector is orthogonal to the short one (`Reflections`). One Fourier
   transform turns her into a listener, who outputs the short vector (`Listener`).
2. A random code has about fifty pairs of parity checks that are short except at twenty coordinates (`Families`). By guessing
   these coordinates, a solver can pose each check to the listener as the opening of a commitment (`Attempt`). The listener is good
   only on average, but a few random steps make one code as good as the average (`Augmenting`, `Audible`).
3. So the solver can list nearly all of these checks for a code and for its shuffled copy (`Listing`). Some twenty that are on both
   lists tell most coordinates apart (`Separation`), and linear algebra does the rest (`Matching`).

The third step is simpler than in the paper, which lists every check, matches them by their entries, and needs them to tell all
coordinates apart. That takes a Poisson limit theorem, where we need only a mean and a variance. -/

noncomputable section
namespace EKEX.Ends
open Geometry Finset Complexity
open Observers (hints)
variable {p : ℕ} [Modulus p] {G : GateSet} {K n k ℓ₁ ℓ₂ : ℕ} {T T₁ : ℝ} {A : Plan} {rest : List Plan}

/-- A mask as an isometry. -/
def masking (K : ℕ) (g : Mask n) : Isom p (Fin K ⊕ Fin n) := .ofSigns (Sum.elim (fun _ => false) g.2) * .ofPerm (.sumCongr (.refl _) g.1)

theorem masking_smul (g : Mask n) (z : Fin K ⊕ Fin n → ZMod p) : (masking K g : Isom p _) • z = g.apply z := by
  ext (i | i); exacts [one_mul _, rfl]

/-- Both ends at once: an opening whose entries are fixed up to a mask, beside any hint that can be guessed. -/
theorem Apply.indist {Hint : Type} [Bits Hint] {C : Case p} {a : ℚ} {hint : (Fin C.K ⊕ Fin C.n → ZMod p) → Law Hint} {guess : Law Hint}
    (all : Apply G C a T₁ (A :: rest)) (narrow : ∀ x y, 0 < C.ℓ (C.kind x) → C.kind x = C.kind y → y = x ∨ y = -x) (a0 : 0 < a)
    (passes : ∀ e (f : Hint → ℝ), (∀ h, 0 ≤ f h) → a * (hint e).ex f ≤ guess.ex f)
    (guessing : C.n ≤ 2 ^ 14 → Samples (fun _ : Unit => guess) (2 ^ 80) ∧ len Hint ≤ 2 ^ 40) (large : 2 ^ 135 ≤ T) (le : T + overhead ≤ T₁) :
    (observers G).Indist T (2.06 * (A.root : ℝ) ^ 2) (1.03 * p * (priceOf (A :: rest) * T₁ + 1 / 2 ^ 120))
      ((randomCode p _ C.k).bind fun X => C.openings.bind fun e => (hint e).map fun h => (commit X e, h))
      ((randomCode p (Fin C.K ⊕ Fin C.n) C.k).bind fun X => C.openings.bind fun e => (law (commit X)).prod (hint e)) := by
  obtain ⟨sizes, ⟨⟨pointed, -⟩, -⟩, -, ⟨-, ⟨share0, -⟩, -⟩, -⟩ := (all A List.mem_cons_self).1
  obtain ⟨short, long⟩ : C.K + C.n ≤ 2 ^ 14 ∧ 2 * C.k + 132 ≤ C.K + C.n := by unfold Plan.Sizes Plan.N Plan.h at sizes; omega
  refine Hinted.indist (mask := law (masking C.K)) ⟨fun m => ?_, fun _ m => ?_, by positivity, passes, ?_, (guessing (by omega)).1,
    (guessing (by omega)).2⟩ large (by simpa using short) (by simpa using long) (all.layers a0 large le).2
  · simpa using (sizes.fits share0 pointed).rigid 0 m 0 (by rwa [smul_zero])
  · obtain ⟨e, shaped, rfl⟩ := Law.mem_support_map.1 m
    rw [Case.openings, ← ((mem_support_uniformOn (sizes.exists_opening share0)).1 shaped).law_mask pointed.1 narrow, law_map, law_map]
    exact law_congr fun g => masking_smul g _
  · have rows : HasCirc (fun x : Unit × Mask C.n => (masking C.K x.2 : Isom p _).rows) (2 ^ 70) := by circuit [Isom.rows, masking_smul]
    exact (Samples.map (K := fun _ => unif (Mask C.n)) (s := 2 ^ 70) (f := fun _ => masking C.K) (by circuit) rows).mono (by norm_num)

/-! ## The first message -/

def blank (p : ℕ) [Modulus p] (K n k : ℕ) : Case p := ⟨K, n, k, fun x => if x = 1 ∨ x = -1 then 1 else 3, fun a => if a = 1 then n else 0⟩

theorem uniformOn_blank : uniformOn (Shaped (I := Fin n) (blank p K n k).kind (blank p K n k).ℓ) = law fun (w : Fin n → Bool) i => sign (w i) := by
  have ones : Shaped (I := Fin n) (blank p K n k).kind (blank p K n k).ℓ 1 := fun a => by
    by_cases e : a = 1 <;> simp [blank, e, eq_comm]
  rw [← ones.law_mask (fun x => by simp [blank, neg_eq_iff_eq_neg, or_comm]) (by simp only [blank]; grind), ← law_snd (Ξ := Equiv.Perm (Fin n))
    fun (w : Fin n → Bool) i => (sign (w i) : ZMod p)]
  simp

/-- **A blank commitment passes for a real one.** -/
theorem hidesBlank (all : Apply G (blank p K n k) 1 T₁ (A :: rest)) (large : 2 ^ 135 ≤ T) (le : T + overhead + overhead ≤ T₁) :
    (observers G).HidesBlank p T (2.06 * (A.root : ℝ) ^ 2) (1.03 * p * (priceOf (A :: rest) * T₁ + 1 / 2 ^ 120)) K n k := by
  intro φ ρ bias range
  have short : K + n ≤ 2 ^ 14 := le_trans (Nat.le_add_left ..) (all A List.mem_cons_self).1.1.1.2.2.1
  have bias := Masks.bias_after (K := fun x : Commitment p (Fin K ⊕ Fin n) × Unit => .pure x.1) bias (by cheap)
  have := all.indist (hint := fun _ => .pure ()) (guess := .pure ()) (by simp only [blank]; grind) one_pos (by simp)
    (fun _ => ⟨by circuit, by circuit⟩) (le_add_of_le_of_nonneg large Masks.overhead_nonneg) le _ ρ bias fun _ _ => range _ _
  have openings : (blank p K n k).openings = (law fun (w : Fin n → Bool) i => sign (w i)).map (Sum.elim (0 : Fin K → ZMod p)) :=
    congrArg (Law.map · _) uniformOn_blank
  rw [openings] at this
  refine le_of_eq_of_le (congrArg abs (congrArg₂ (· - ·) rfl ?_)) this
  exact Law.ex_congr (randomCode p (Fin K ⊕ Fin n) k) fun X => ((unif (Fin n → Bool)).ex_const ((law (commit X)).ex φ)).symm

/-! ## A sample -/

def noisy (p : ℕ) [Modulus p] (K n k ℓ₁ ℓ₂ : ℕ) : Case p := ⟨K, n, k, fun x => ⟨min (lee x) 3, by omega⟩, ![n - ℓ₁ - ℓ₂, ℓ₁, ℓ₂, 0]⟩

theorem uniformOn_noisy : uniformOn (Shaped (I := Fin n) (noisy p K n k ℓ₁ ℓ₂).kind (noisy p K n k ℓ₁ ℓ₂).ℓ) = noise p n ℓ₁ ℓ₂ :=
  uniformOn_congr fun e => by
    have total : #{i | lee (e i) = 0} + #{i | lee (e i) = 1} + #{i | lee (e i) = 2} + #{i | 3 ≤ lee (e i)} = n := by
      simp only [card_filter, ← sum_add_distrib]
      exact (sum_congr rfl (g := fun _ => 1) fun i _ => by split_ifs <;> omega).trans (by simp)
    have none : (∀ i, lee (e i) ≤ 2) ↔ #{i | 3 ≤ lee (e i)} = 0 := by simp [Nat.lt_succ_iff]
    have kinds (m : ℕ) : (min m 3 = 0 ↔ m = 0) ∧ (min m 3 = 1 ↔ m = 1) ∧ (min m 3 = 2 ↔ m = 2) ∧ (min m 3 = 3 ↔ 3 ≤ m) := by omega
    have counts : Shaped (noisy p K n k ℓ₁ ℓ₂).kind (noisy p K n k ℓ₁ ℓ₂).ℓ e ↔ #{i | min (lee (e i)) 3 = 0} = n - ℓ₁ - ℓ₂ ∧
        #{i | min (lee (e i)) 3 = 1} = ℓ₁ ∧ #{i | min (lee (e i)) 3 = 2} = ℓ₂ ∧ #{i | min (lee (e i)) 3 = 3} = 0 := by
      simp only [Shaped, noisy, Fin.ext_iff]
      exact ⟨fun s => ⟨s 0, s 1, s 2, s 3⟩, fun s a => by fin_cases a; exacts [s.1, s.2.1, s.2.2.1, s.2.2.2]⟩
    simp only [counts, none, kinds]; omega

/-- **The syndrome of a noise vector looks uniform,** even beside its dot products with two sign vectors. The listener guesses these. -/
theorem hidesNoise (all : Apply G (noisy p K n k ℓ₁ ℓ₂) (1 / p ^ 2) T₁ (A :: rest)) (large : 2 ^ 135 ≤ T) (le : T + overhead ≤ T₁) :
    (observers G).HidesNoise p T (2.06 * (A.root : ℝ) ^ 2) (1.03 * p * (priceOf (A :: rest) * T₁ + 1 / 2 ^ 120)) K n k ℓ₁ ℓ₂ := by
  have := all.indist (hint := fun e : Fin K ⊕ Fin n → ZMod p => hints (e ∘ Sum.inr))
    (guess := (unif (Bool → Fin n → Bool)).bind fun w => law fun (r : Bool → ZMod p) j => (w j, r j))
    (fun x y occurs same => by
      have small : min (lee x) 3 ≠ 3 := fun e => by rw [show (noisy p K n k ℓ₁ ℓ₂).kind x = 3 from Fin.ext e] at occurs; exact occurs.ne rfl
      have same : min (lee x) 3 = min (lee y) 3 := congrArg Fin.val same
      obtain ⟨_ | _, e⟩ := Samples.lee_eq_iff.1 (by omega : lee x = lee y) <;> simp [e, sign])
    (by have := Modulus.large (p := p); positivity)
    (fun e f f0 => by
      rw [hints, ex_law, Law.ex_bind, ← Law.ex_const_mul]
      refine Law.ex_mono _ fun w => le_of_eq_of_le ?_ ((unif (Bool → ZMod p)).mass_mul_le_ex (φ := fun r => f fun j => (w j, r j))
        (fun _ => f0 _) fun j => (e ∘ Sum.inr) ⬝ᵥ fun i => sign (w j i))
      refine congrArg₂ (· * ·) ?_ rfl
      simp [mass_unif])
    (fun short : n ≤ 2 ^ 14 => ⟨by circuit, by circuit⟩) large le
  have openings : (noisy p K n k ℓ₁ ℓ₂).openings = (noise p n ℓ₁ ℓ₂).map (Sum.elim (0 : Fin K → ZMod p)) := congrArg (Law.map · _) uniformOn_noisy
  rw [openings] at this
  exact this

end EKEX.Ends
