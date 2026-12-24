import BraidConjugacy.Loops.Disjoint

/-!
# When a part of a simple loop is simple

Cut a stretch out of a simple loop, and join its two ends straight to the base point. If both ends lie nearer to the
base point than the threads in between, then the new connections cross nothing.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

variable {A B C D a b c d k m : F}

/-- `P A a b B` says that the chord `a b` is a stretch of the chord `A B`, in a translation-invariant family. The long
chords do not cross, and an end of a stretch lies outside any stretch that passes through its vertex. -/
structure OuterStretches (P : F → F → F → F → Prop) : Prop where
  symm {A a b B : F} : P A a b B → P B b a A
  translate {A a b B : F} (g : F) : P A a b B → P (g * A) (g * a) (g * b) (g * B)
  between {A a b B : F} : P A a b B → Between A a b
  not_cross {A a b B C c d D : F} : P A a b B → P C c d D → ¬Cross A B C D
  outer {A b B C c d D : F} : P A 1 b B → P C c d D → Between c 1 d → c ≠ 1 → d ≠ 1 → (A < C ∨ B < C) ∧ A ≠ C

variable {P : F → F → F → F → Prop}

/-- Seen from a common vertex, the ends of two stretches are in the same order as the ends of the long chords. -/
theorem OuterStretches.cyc (hP : OuterStretches P) (p : P A a b B) (q : P C c d D) (hp : Between a m b)
    (hq : Between c m d) (h : Cyc m a c) : Cyc m A C := by
  obtain ⟨k, ma, mc, ac⟩ := exists_median m a c
  wlog hk : k = 1 generalizing A B C D a b c d m k
  · simpa using cyc_mul_left k (this (hP.translate k⁻¹ p) (hP.translate k⁻¹ q) ((between_mul_left _).2 hp)
      ((between_mul_left _).2 hq) (cyc_mul_left _ h) _ ((between_mul_left _).2 ma) ((between_mul_left _).2 mc)
      ((between_mul_left _).2 ac) (inv_mul_cancel k))
  subst hk
  -- The median is now the vertex `1`. Seen from there, prolonging a stretch changes no direction, unless it ends there.
  have forward {A a b B : F} (p : P A a b B) (h : Between a 1 b) (ne : a ≠ 1) : dir A = dir a := by
    simpa using (hP.between p).dir_beyond h ne.symm
  have backward {A a b B : F} (p : P A a b B) (h : Between a m b) (ma : Between m 1 a) (ne : m ≠ 1) :
      dir B = dir m ∧ b ≠ 1 ∧ (a = 1 → dir A ≠ dir m) := by
    have same : dir b = dir m := by simpa using h.symm.dir_beyond ma ne.symm
    have hb : b ≠ 1 := by rwa [Ne, ← dir_eq_zero, same, dir_eq_zero]
    refine ⟨(forward (hP.symm p) (h.symm.trans_right ma) hb).trans same, hb, ?_⟩
    rintro rfl e
    exact hb (hP.between p (by simpa [same] using e))
  have on_p := (hp.symm.trans_right ma).symm
  have on_q := (hq.symm.trans_right mc).symm
  have dirs : Cyc (dir m) (dir a) (dir c) := by simpa only [inv_one, one_mul] using cyc_dir_of_median ma mc ac h
  -- A stretch that does end at the median lies outside the other one.
  by_cases ha : a = 1
  · subst ha
    obtain ⟨hc, lt⟩ : dir c ≠ 0 ∧ dir c < dir m := by simp only [cyc_def, dir_one] at dirs; omega
    have hm : m ≠ 1 := dir_eq_zero.not.1 (by omega)
    rw [Ne, dir_eq_zero] at hc
    rw [← forward q on_q hc] at lt
    exact .inr (.inl ⟨(hP.outer p q on_q hc (backward q hq mc hm).2.1).1.resolve_right
      (lt_of_dir_lt ((backward p hp ma hm).1 ▸ lt)).not_gt, lt_of_dir_lt lt⟩)
  rw [← forward p on_p ha] at dirs
  by_cases hc : c = 1
  · subst hc
    obtain ⟨hm, lt⟩ : dir m ≠ 0 ∧ dir m < dir A := by simp only [cyc_def, dir_one] at dirs; omega
    rw [Ne, dir_eq_zero] at hm
    obtain ⟨dirB, hb, -⟩ := backward p hp ma hm
    rcases lt_or_gt_of_ne ((backward q hq mc hm).2.2 rfl) with low | high
    · exact .inr (.inr ⟨lt_of_dir_lt low, lt_of_dir_lt lt⟩)
    have BC : B < C := lt_of_dir_lt (dirB ▸ high)
    have DB := (hP.outer q (hP.symm p) on_p.symm hb ha).1.resolve_left BC.not_gt
    refine .inl ⟨lt_of_dir_lt lt, (lt_or_gt_of_ne (hP.outer q p on_p ha hb).2).resolve_left fun CA => ?_⟩
    exact hP.not_cross (hP.symm q) (hP.symm p) (.inl ⟨.inl ⟨DB, BC⟩, .inl ⟨DB.trans BC, CA⟩⟩)
  rw [← forward q on_q hc] at dirs
  exact cyc_of_cyc_dir dirs

/-- **The stretches do not cross.** -/
theorem OuterStretches.not_cross_stretch (hP : OuterStretches P) (p : P A a b B) (q : P C c d D) : ¬Cross a b c d := by
  have lt {A a b B C c d D : F} (p : P A a b B) (q : P C c d D) (hp : Between a 1 b) (hq : Between c 1 d) (pos : 1 < a)
      (h : a < c) : A < C := by
    have := hP.cyc p q hp hq (.inl ⟨pos, h⟩)
    simp only [cyc_def, (one_le_loop C).not_gt, and_false, false_and, or_false] at this
    exact this.2
  have sorted {A a b B C c d D : F} (p : P A a b B) (q : P C c d D) (hp : Between a 1 b) (hq : Between c 1 d) :
      ¬(a < c ∧ c < b ∧ b < d) := fun ⟨ac, cb, bd⟩ => by
    have pos := (one_le_loop a).trans_lt ac
    have CB := lt q (hP.symm p) hq hp.symm pos cb
    have BD := lt (hP.symm p) (hP.symm q) hp.symm hq.symm (pos.trans cb) bd
    have AC : A < C := by
      rcases (one_le_loop a).eq_or_lt with rfl | ha
      · exact (hP.outer p q hq pos.ne' ((pos.trans cb).trans bd).ne').1.resolve_right CB.not_gt
      · exact lt p q hp hq ha ac
    exact hP.not_cross p q (.inl ⟨.inl ⟨AC, CB⟩, .inl ⟨AC.trans CB, BD⟩⟩)
  -- Crossing stretches have a common vertex, and from there we would see the long chords cross.
  intro cross
  obtain ⟨m, hp, hq⟩ := cross.exists_between
  rw [← between_mul_left m⁻¹, inv_mul_cancel] at hp hq
  have p := hP.translate m⁻¹ p
  have q := hP.translate m⁻¹ q
  have oriented {A a b B C c d D : F} (p : P A a b B) (q : P C c d D) (hp : Between a 1 b) (hq : Between c 1 d)
      (h : Cyc a c b ∧ Cyc a b d) : False := by
    have h₁ := sorted p q hp hq
    have h₂ := sorted q (hP.symm p) hq hp.symm
    have h₃ := sorted (hP.symm p) (hP.symm q) hp.symm hq.symm
    have h₄ := sorted (hP.symm q) p hq.symm hp
    clear * - h h₁ h₂ h₃ h₄
    simp only [cyc_def] at h
    grind
  exact Or.elim (cross.mul m⁻¹) (oriented p q hp hq) (oriented p (hP.symm q) hp hq.symm)

end BraidConjugacy
