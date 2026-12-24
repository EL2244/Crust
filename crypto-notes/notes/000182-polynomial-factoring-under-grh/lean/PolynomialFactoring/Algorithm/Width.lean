import PolynomialFactoring.Statements
import PolynomialFactoring.Background.LogLog

/-!
# One width for all smaller degrees

The recursion uses the same width at every level. A closed configuration stays closed when its longest tuples are
forgotten, so extra width does no harm.
-/

noncomputable section

namespace PolynomialFactoring

variable {η η' : ℝ} {w w' n : ℕ}

/-- The configuration without its tuples of length more than `w`. -/
def Configuration.truncate {Ω : Type} [Fintype Ω] (X : Configuration Ω w') (le : w ≤ w') : Configuration Ω w where
  color := X.color
  equalities hs := X.equalities (hs.trans le)
  parts hs ht := X.parts (hs.trans le) (ht.trans le)
  counts hs := X.counts (hs.trans_le le)

/-- More width does no harm. -/
theorem WidthSuffices.mono (h : WidthSuffices η w n) (le : w ≤ w') : WidthSuffices η w' n :=
  fun Ω _ X card closed => h Ω (X.truncate le) card
    ⟨fun W a a' hs => closed.noMatchings W a a' (hs.trans le),
      fun u v₁ v₂ hs => closed.largeIndex u v₁ v₂ (hs.trans le)⟩

/-- Neither does a smaller `η`, which makes being closed a stronger condition. -/
theorem WidthSuffices.anti (h : WidthSuffices η w n) (le : η' ≤ η) : WidthSuffices η' w n := by
  intro Ω _ X card closed a
  have one : (1 : ℝ) ≤ Fintype.card Ω := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  exact h Ω X card ⟨closed.noMatchings, fun u v₁ v₂ hs h₁ h₂ => (closed.largeIndex u v₁ v₂ hs h₁ h₂).imp_right
    (Real.rpow_le_rpow_of_exponent_le one (by linarith)).trans_lt⟩ a

/-- Of two points, each singles out the other. -/
theorem widthSuffices_of_le_two (hn : n ≤ 2) (hw : 2 ≤ w) : WidthSuffices η w n := by
  classical
  intro Ω _ X card closed a b same
  by_contra ne
  have single (x : Ω) : (Fin.snoc (![] : Fin 0 → Ω) x : Fin 1 → Ω) = ![x] := funext fun i => by fin_cases i; rfl
  refine closed.noMatchings ![] a b hw (by simp only [Configuration.classOver, single]; exact same.symm) (Ne.symm ne)
    (Set.eq_singleton_iff_unique_mem.2 ⟨rfl, fun x hx => ?_⟩)
  have other : a = x ↔ a = b := X.equalities hw hx 0 1
  have all : ({a, b} : Finset Ω) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_pair ne, Finset.card_univ]; omega)
  have : x ∈ ({a, b} : Finset Ω) := all ▸ Finset.mem_univ x
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  grind

/-- The width that the combinatorial theorem gives for `n` points serves for fewer points too. -/
theorem NeverStuck.uniform (h : NeverStuck) :
    ∃ η > 0, ∃ C : ℝ, ∀ n w : ℕ, 3 ≤ n → C * loglog n ≤ w → ∀ m ≤ n, WidthSuffices η w m := by
  obtain ⟨η, hη, C, h⟩ := h
  have pos := loglog_pos le_rfl
  refine ⟨η, hη, max C (2 / loglog 3), fun n w hn hw m le => ?_⟩
  have below {m : ℕ} {c : ℝ} (hm : 3 ≤ m) (le : m ≤ n) (hc : c ≤ max C (2 / loglog 3)) : c * loglog m ≤ w :=
    (mul_le_mul hc (loglog_le_loglog (by omega) le) (loglog_pos hm).le (le_max_of_le_right (by positivity))).trans hw
  by_cases hm : 3 ≤ m
  · exact h m w hm (below hm le (le_max_left ..))
  · have := below le_rfl hn (le_max_right ..)
    rw [div_mul_cancel₀ _ pos.ne'] at this
    exact widthSuffices_of_le_two (by omega) (by exact_mod_cast this)

end PolynomialFactoring
