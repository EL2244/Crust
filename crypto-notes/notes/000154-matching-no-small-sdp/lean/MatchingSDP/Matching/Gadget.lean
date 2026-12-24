import MatchingSDP.Decoys
import MatchingSDP.Lifting.Averages
import MatchingSDP.Matching.Patterns

/-!
# What a gadget hides (Lemma 5.8)

The key `φ` gives each vertex of a gadget a role. A few vertices are *named*: they are the ends of variable edges and of
the parity edge. All the others are paired into *decoy* edges. A pattern `y` says which named vertices are in the odd
set, and each decoy has both ends in it or neither, at random. To someone who sees the set and not the key, adding two
named vertices looks just like switching on a decoy. -/

noncomputable section

namespace MatchingSDP

open Finset Equiv

/-- A vertex has a name in `N`, or it is one of the two ends of a decoy in `D`. -/
abbrev Role (N D : Type) := N ⊕ D × Bool

variable {N D C : Type} [DecidableEq N] [DecidableEq D] {τ : ZMod 2} {y y' : Finset N}

/-- The roles that are in the odd set, given the pattern `y` and the bits `b` of the decoys. -/
def fill (y : Finset N) (b : D → Bool) : Role N D → Bool := Sum.elim (· ∈ y) fun end_ => b end_.1

/-- The same, when the named vertices `i` and `j` are regarded as one more decoy, with the index `none`. -/
def fillWith (y : Finset N) (i j : N) (b : Option D → Bool) : Role N D → Bool :=
  fill (if b none then insert i (insert j y) else y) (b ∘ some)

/-- The pair `i, j` can trade roles with any decoy. -/
theorem exists_trade {i j : N} (ne : i ≠ j) (hi : i ∉ y) (hj : j ∉ y) (e : Option D) :
    ∃ π : Perm (Role N D), ∀ b, fillWith y i j b ∘ π = fillWith y i j (b ∘ swap none e) := by
  obtain _ | e := e
  · exact ⟨1, fun b => by rw [swap_self]; rfl⟩
  refine ⟨(swap (.inl i) (.inr (e, false))).trans (swap (.inl j) (.inr (e, true))), fun b => funext ?_⟩
  rintro (l | ⟨e', c⟩)
  · by_cases li : l = i <;> by_cases lj : l = j <;> simp_all [fillWith, fill, swap_apply_def] <;> split_ifs <;> simp_all
  · by_cases h : e' = e <;> cases c <;> simp_all [fillWith, fill, swap_apply_def] <;> split_ifs <;> simp_all

variable [Fintype D]

/-- The paper's `Q_φ(y)`: a random subset of the gadget that has the pattern `y` and is constant on each decoy. -/
def hide (φ : C ≃ Role N D) (y : Finset N) : Law (C → Bool) := law fun b => fill y b ∘ φ

/-- With the extra decoy the gadget is a table of bits, in which the real bit says whether `i` and `j` are added. -/
theorem ex_hide_eq_planted (φ : C ≃ Role N D) (i j : N) (s : Bool) (F : (C → Bool) → ℝ) :
    (hide φ (if s then insert i (insert j y) else y)).ex F = (planted none s).ex fun b => F (fillWith y i j b ∘ φ) := by
  rw [hide, ex_law, ← ex_unif_comp (law_restrict (Option.some_injective D))]
  simp [planted, ex_law, fillWith, Function.comp_def]

variable [Fintype N] [Finite C] [Nonempty (C ≃ Role N D)]

variable (D C) in
/-- The paper's `ν^y`: the subset for the pattern `y` and a random key. -/
def hideAnywhere (y : Finset N) : Law (C → Bool) := (unif (C ≃ Role N D)).bind (hide · y)

/-- **Step 1.** Adding two points to the pattern changes the average of any function by little, since the real bit lies
at a random one of the `|D| + 1` positions. -/
theorem AddsPair.ex_sub_sq_le (h : AddsPair y y') (F : (C → Bool) → ℝ) :
    (Fintype.card D + 1) * ((unif (C ≃ Role N D)).ex fun φ => ((hide φ y').ex F - (hide φ y).ex F) ^ 2) ≤
      2 * ((hideAnywhere D C y).ex (F · ^ 2) + (hideAnywhere D C y').ex (F · ^ 2)) := by
  obtain ⟨i, j, ne, hi, hj, rfl⟩ := h
  have off (φ : C ≃ Role N D) (F) := ex_hide_eq_planted (y := y) φ i j false F
  have on (φ : C ≃ Role N D) (F) := ex_hide_eq_planted (y := y) φ i j true F
  simp only [Bool.false_eq_true, ite_false, ite_true] at off on
  let g (φ : C ≃ Role N D) (b : Option D → Bool) := F (fillWith y i j b ∘ φ)
  let gap (e : Option D) (φ : C ≃ Role N D) := ((planted e true).ex (g φ) - (planted e false).ex (g φ)) ^ 2
  have anywhere (e) : (unif _).ex (gap e) = (unif _).ex (gap none) := by
    obtain ⟨π, trade⟩ := exists_trade ne hi hj e
    have moved (φ s) : (planted e s).ex (g (φ.trans π)) = (planted none s).ex (g φ) := by
      rw [← ex_planted_perm (swap none e) none, swap_apply_left]
      simp only [g, ← trade]
      rfl
    rw [← ex_unif_equiv (equivCongr (.refl C) π)]
    exact Law.ex_congr _ fun φ => by simp only [gap, ← moved]; rfl
  calc _ = (unif _).ex fun φ => ∑ e, gap e φ := by simp only [Law.ex_sum, anywhere]; simp [off, on, gap, g]
    _ ≤ (unif _).ex fun φ => 4 * (unif _).ex (g φ · ^ 2) := Law.ex_mono _ fun φ => sum_planted_sub_sq_le (g φ)
    _ = _ := by
      simp only [ex_unif_eq_planted (none : Option D), hideAnywhere, Law.ex_bind, off, on, Law.ex_const_mul,
        Law.ex_div_const, Law.ex_add, g]
      ring

variable [Nonempty N]

variable (N D C) in
/-- The paper's `ν_u`: the subset for a random pattern of parity `τ` and a random key. -/
def hideAnything (τ : ZMod 2) : Law (C → Bool) := (unifOn (patterns N τ) (patterns_nonempty τ)).bind (hideAnywhere D C)

/-- The `ν^y` add up to `2^(|N|-1) ν_u`. -/
theorem sum_hideAnywhere_le {Y : Finset (Finset N)} (hY : Y ⊆ patterns N τ) (F : (C → Bool) → ℝ) :
    ∑ y ∈ Y, (hideAnywhere D C y).ex (F · ^ 2) ≤ 2 ^ (Fintype.card N - 1) * (hideAnything N D C τ).ex (F · ^ 2) := by
  have nonneg (μ : Law (C → Bool)) : 0 ≤ μ.ex (F · ^ 2) := μ.ex_nonneg _ fun _ => sq_nonneg _
  calc _ ≤ ∑ y ∈ patterns N τ, (hideAnywhere D C y).ex (F · ^ 2) :=
      sum_le_sum_of_subset_of_nonneg hY fun _ _ _ => nonneg _
    _ = #(patterns N τ) * (hideAnything N D C τ).ex (F · ^ 2) := by
      rw [hideAnything, Law.ex_bind, ex_unifOn, mul_div_cancel₀ _ (mod_cast (patterns_nonempty τ).card_pos.ne')]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mod_cast card_patterns_le) (nonneg _)

/-- **Lemma 5.8, first bound**, by Jensen's inequality. -/
theorem ex_hide_sq_le (hy : y ∈ patterns N τ) (F : (C → Bool) → ℝ) :
    ((unif (C ≃ Role N D)).ex fun φ => (hide φ y).ex F ^ 2) ≤
      2 ^ (Fintype.card N - 1) * (hideAnything N D C τ).ex (F · ^ 2) :=
  (Law.ex_mono _ fun _ => Law.ex_sq_le ..).trans <|
    (sum_singleton ..).ge.trans (sum_hideAnywhere_le (singleton_subset_iff.2 hy) F)

/-- **Lemma 5.8, second bound.** With many decoys, the average of any function hardly depends on the pattern. -/
theorem ex_hide_sub_sq_le (three : 3 ≤ Fintype.card N) (hy : y ∈ patterns N τ) (hy' : y' ∈ patterns N τ)
    (F : (C → Bool) → ℝ) :
    ((unif (C ≃ Role N D)).ex fun φ => ((hide φ y).ex F - (hide φ y').ex F) ^ 2) ≤
      2 * 2 ^ (Fintype.card N - 1) * (Fintype.card N + 2) ^ 2 / (Fintype.card D + 1) *
        (hideAnything N D C τ).ex (F · ^ 2) := by
  have := (hideAnything N D C τ).ex_nonneg _ fun x => sq_nonneg (F x)
  let dist (y y' : Finset N) := rms (unif (C ≃ Role N D)) fun φ => (hide φ y).ex F - (hide φ y').ex F
  have step (y) (hy : y ∈ patterns N τ) (y') (h : AddsPair y y') :
      dist y' y ≤ √(2 * (2 ^ (Fintype.card N - 1) * (hideAnything N D C τ).ex (F · ^ 2)) / (Fintype.card D + 1)) := by
    refine Real.sqrt_le_sqrt ((le_div_iff₀' (by positivity)).2 ((h.ex_sub_sq_le F).trans ?_))
    have both := sum_hideAnywhere_le (D := D) (insert_subset hy (singleton_subset_iff.2 (h.mem_patterns_iff.2 hy))) F
    rw [sum_pair fun same => by simpa [same] using h.card] at both
    linarith
  have path := dist_patterns_le three (dist := dist) (Real.sqrt_nonneg _) (fun _ => by simp [dist, rms])
    (fun _ _ => congrArg Real.sqrt (Law.ex_congr _ fun _ => by ring))
    (fun _ _ _ => le_trans (by simp [dist]) (rms_add_le ..)) step hy hy'
  refine (rms_sq _).ge.trans ((pow_le_pow_left₀ (rms_nonneg _) path 2).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

end MatchingSDP
