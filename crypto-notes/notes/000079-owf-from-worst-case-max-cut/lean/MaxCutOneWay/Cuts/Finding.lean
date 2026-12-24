import MaxCutOneWay.Cuts.ToCliques

/-!
# Finding a best cut

The introduction asks for a cut of the largest weight, and Definition 7.1 only for that weight. The usual trick connects
the two. Move the weights up by `N` binary places, and add the cut itself as a number of `N` bits. This breaks all ties,
and the lowest `N` bits of the maximum then spell out a best cut.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles MerklePuzzles.Cuts Finset Exponential

variable {c N h K : ℕ}

/-! ## Breaking ties -/

/-- The weight of the cut `x`, followed by the bits of `x`. -/
def score (w : Fin N → Fin N → Long c N) (x : Fin N → Fin 2) : ℤ :=
  2 ^ N * cutWeight c N w x + (finFunctionFinEquiv x).val

theorem cutWeight_le_of_score_le {w : Fin N → Fin N → Long c N} {x y : Fin N → Fin 2} (le : score w x ≤ score w y) :
    cutWeight c N w x ≤ cutWeight c N w y := by
  have short : ((finFunctionFinEquiv y).val : ℤ) < 2 ^ N := by exact_mod_cast Fin.is_lt _
  unfold score at le
  exact Int.le_of_lt_add_one (lt_of_mul_lt_mul_left (a := 2 ^ N) (by rw [mul_add_one]; omega) (by positivity))

/-- Among the best cuts, find the one that is largest as a number. -/
def lastMaxCut (c N : ℕ) : Problem where
  Input := Fin N → Fin N → Long c N
  Output := BitString N
  correct w side := ∀ x, score w x ≤ score w fun u => if side u then 1 else 0

theorem unambiguous_lastMaxCut : Unambiguous (lastMaxCut c N) := by
  intro (w : Fin N → Fin N → Long c N)
  refine ⟨trivial, fun (side side' : BitString N) best best' => funext fun u => ?_⟩
  have scores := le_antisymm (best' _) (best _)
  rw [score, score, le_antisymm (cutWeight_le_of_score_le (best' _)) (cutWeight_le_of_score_le (best _)),
    add_right_inj, Nat.cast_inj, Fin.val_inj, Equiv.apply_eq_iff_eq] at scores
  have := congrFun scores u
  grind

/-- Whoever finds that cut has found a best cut. -/
theorem solvedBy_findMaxCut {A : (Fin N → Fin N → Long c N) → Law (BitString N)}
    (solves : (lastMaxCut c N).SolvedBy A) : (findMaxCut c N).SolvedBy A :=
  fun w valid => (solves w valid).trans ((A w).pr_mono fun _ best x => cutWeight_le_of_score_le (best x))

theorem solvedWithoutCoins_findMaxCut {S : ℝ} :
    (lastMaxCut c N).SolvedWithoutCoins S → (findMaxCut c N).SolvedWithoutCoins S
  | ⟨circuit, small, solves⟩ => ⟨circuit, small, fun w valid =>
    (solves w valid).imp fun _ ⟨written, best⟩ => ⟨written, fun x => cutWeight_le_of_score_le (best x)⟩⟩

/-!
## The score is the weight in an instance of Max-Weight 2-CSP

As in the companion paper (note 000076), such an instance has a term for each two variables and their values, and a `Numeral h 1` is a
number of `h` bits.
-/

theorem value_append (d : Numeral N K) (d' : Numeral h K) : value (Fin.append d d') = 2 ^ N * value d' + value d := by
  simp [value, Fin.sum_univ_add, mul_sum, pow_add, mul_left_comm, add_comm]

/-- Move every term up by `N` places, and let the term of the pair `(u, u)` put the side of `u` in the place `u`. -/
def tagged (f : Terms N (Numeral h 1)) : Terms N (Numeral (N + h) 1) := fun u v a b =>
  Fin.append (fun l => if v = u ∧ l = u then a else 0) (f u v a b)

theorem total_tagged (f : Terms N (Numeral h 1)) (x : Fin N → Fin 2) :
    total (values (tagged f)) x = 2 ^ N * total (values f) x + finFunctionFinEquiv x := by
  simp only [total, values, tagged, value_append, sum_add_distrib, ← mul_sum]
  simp [value, apply_ite Fin.val, ite_and, finFunctionFinEquiv_apply]

/-- The cut can be read off its score. -/
theorem testBit_total_tagged (f : Terms N (Numeral h 1)) (x : Fin N → Fin 2) :
    (fun u : Fin N => if (total (values (tagged f)) x).testBit u then 1 else 0) = x := by
  funext u
  have bit := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv x) u
  rw [total_tagged, Nat.testBit_two_pow_mul_add _ (Fin.is_lt _), ite_eq_left u.2, Nat.testBit_eq_decide_div_mod_eq, ← bit,
    Equiv.symm_apply_apply]
  generalize x u = side
  decide +revert

/-- **Finding a best cut costs no more than Max-Weight 2-CSP,** with weights that are `N` bits longer. -/
theorem reduces_lastMaxCut (c : ℕ) : ReducesToExactWeight (lastMaxCut c) where
  unique _ := unambiguous_lastMaxCut
  short :=
    have := cutProblems_short (P := maxCut c) (.inr ⟨c, rfl⟩)
    .of_le (fun N => Written.length (maxCut c N).Input + Written.length (maxCut c N).Output + N * 1)
      fun _ => Nat.add_le_add_right (Nat.le_add_right ..) _
  solvable short large := by
    obtain ⟨brief, -, terms, reading, shifted⟩ := isCSP_cutWeight c
    have bits : Readable BitString 0 := .infer
    refine .of_reduction (short.maximum (h := fun N => N + (N ^ c + 2)) (K := fun _ => 1) large grows_two_pow.poly)
      (fun N w => tagged (terms N ⟨w⟩)) (fun N maximum (u : Fin N) => (value maximum).testBit u)
      (brief.mono short.nonneg) (bits.known.mono short.nonneg) ?reading (bits.write.comp (.table local_testBit))
      (.of_forall fun N w _ x => ?correct)
    case reading =>
      refine Local.comp (g := fun _ => tagged) ?_ reading
      unfold tagged
      locality
    case correct =>
      obtain ⟨⟨best, attained⟩, le⟩ := isMaximum_search (tagged (terms N ⟨w⟩))
      have le := (le ⟨x, rfl⟩).trans attained.ge
      simp only [← attained, testBit_total_tagged, score]
      rw [total_tagged, total_tagged] at le
      zify at le
      rw [shifted, shifted] at le
      linarith

/-- So in a hypothesis of hardness, the search for a cut is as good as any of the four problems. -/
theorem exists_as_hard {P : ℕ → Problem} (problem : P ∈ cutProblems ∪ Set.range findMaxCut) (n : ℕ → ℕ) (T : ℕ → ℝ) :
    ∃ P', ReducesToExactWeight P' ∧
      (HardForCircuits P T → HardForCircuits P' T) ∧ (HardForPrograms n P T → HardForPrograms n P' T) := by
  obtain problem | ⟨c, rfl⟩ := problem
  · exact ⟨P, .of_mem problem, id, id⟩
  · exact ⟨lastMaxCut c, reduces_lastMaxCut c,
      fun hard => Filter.Eventually.mono hard fun _ => mt solvedWithoutCoins_findMaxCut,
      fun hard A fast => (hard A fast).mono fun _ => mt solvedBy_findMaxCut⟩

end MaxCutOneWay
