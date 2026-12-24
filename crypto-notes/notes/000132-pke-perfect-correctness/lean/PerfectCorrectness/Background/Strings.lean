import Shared.Cryptography.Basic

/-! # Cutting strings, counting them, and wiring them into circuits -/

namespace PerfectCorrectness
open Complexity Cryptography Finset

/-- The first two parts of a uniform string are uniform and independent. -/
theorem law_two_parts (m m' r : ℕ) :
    (law fun x : Str (m + m' + r) => (left (left x), right (left x))) = unif (Str m × Str m') :=
  law_of_surjective ⟨⟨fun x : Str (m + m' + r) => (left (left x), right (left x)), rfl⟩, fun _ _ => rfl⟩
    fun y => ⟨Fin.append (Fin.append y.1 y.2) 0, show (left (left _), right (left _)) = y by simp⟩

/-- Three eighths of all strings are fewer than half of them. -/
theorem minority_of_pr_le {d : ℕ} {Bad : Str d → Prop} [DecidablePred Bad] (few : (unif (Str d)).pr Bad ≤ 3 / 8) :
    2 * #{i : Fin (2 ^ d) | Bad (bin d i)} < 2 ^ d := by
  have uniform : (law fun i : Fin (2 ^ d) => bin d i) = unif (Str d) := law_bijective (binEquiv d).bijective
  have pos : (0 : ℝ) < (2 ^ d : ℕ) := Nat.cast_pos.2 (Nat.two_pow_pos d)
  rw [← pr_unif_comp uniform, pr_unif, Fintype.card_fin, div_le_iff₀ pos] at few
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem ptime_resize ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃m n : α → ℕ⦄ ⦃x : ∀ a, Str (m a)⦄ (hm : PTime e m) (hn : PTime e n)
    (hx : PTime e x) : PTime e fun a => resize (m a) (n a) (x a) :=
  PTime.congr (f := fun a (i : Fin (n a)) => if h : i.1 < m a then x a ⟨i, h⟩ else 0) (by ptime) fun _ => rfl

/-- An algorithm with short advice has small circuits, and one bound on their size serves for all advice. -/
theorem hasCirc_of_advice {α : Type} {e : α → Tree} {A X Y : α → Type} [∀ a, Coded (A a)] [∀ a, Bits (X a)]
    [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))]
    (f : ∀ a, A a → X a → Y a) (hf : PTime (ext (ext e A) fun p => X p.1) fun q => f q.1.1 q.1.2 q.2)
    (hA : Bounded e A := by ptime) (hX : PSpace (ext e A) fun p => X p.1 := by ptime)
    (hY : PSpace (ext e A) fun p => Y p.1 := by ptime) : ∃ s, PBound e s ∧ ∀ a advice, HasCirc (f a advice) (s a) := by
  obtain ⟨s, hs, circuit⟩ := PTime.hasCirc (f := fun p : Σ a, A a => f p.1 p.2) hf hX hY
  obtain ⟨b, hb, le⟩ := hs.exists_forall_le hA
  exact ⟨b, hb, fun a x => (circuit ⟨a, x⟩).mono (le _)⟩

/-- The same for an efficient family of functions, with a bound that can be computed. -/
theorem exists_size_hardwired {A X Y : ℕ → Type} [∀ l, Coded (A l)] [∀ l, Bits (X l)]
    [∀ l, Coded (X l)] [∀ l, Coded (Idx (X l))] [∀ l, Bits (Y l)] [∀ l, Coded (Y l)] [∀ l, Coded (Idx (Y l))]
    (f : ∀ l, A l → X l → Y l) (hf : Efficient fun l => Function.uncurry (f l)) (hA : Bounded enc A := by ptime)
    (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime) :
    ∃ t : ℕ → ℕ, PTime enc t ∧ ∀ l a, HasCirc (f l a) (t l) := by
  obtain ⟨s, hs, circuit⟩ := hasCirc_of_advice f (by ptime [hf.call₂]) hA (hX.pull _ ptree_ext) (hY.pull _ ptree_ext)
  obtain ⟨t, ht, le⟩ := hs.exists_ptime
  exact ⟨t, ht, fun l a => (circuit l a).mono (le l)⟩

end PerfectCorrectness
