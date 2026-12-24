import BraidConjugacy.Counting.Positions
import BraidConjugacy.Counting.Subloop
import BraidConjugacy.Algorithms.Relax

/-!
# A small loop has no long spirals

A periodic subword of a simple loop spirals around a simple closed curve. That curve encloses a peg, so every turn of
the spiral changes the winding number, and the size of the loop bounds the number of turns. To see that a period has
non-zero winding number we cut the spiral at its two outermost positions, which leaves a simple loop.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

variable {x : F} {H n s t τ : ℕ}

/-- The lower end of the thread at the position `t`. The lower it is, the nearer the thread passes to the base point. -/
def lowEnd (x : F) (t : ℕ) : F := min (behind x t) (ahead x t)

/-- The part of a simple loop between two positions is simple, if they lie outside all the positions in between. -/
theorem isLoop_between_outermost (hx : IsLoop n x) (lt : s < t) (le : t ≤ x.norm)
    (outer : ∀ e, e = s ∨ e = t → ∀ j, s < j → j < t →
      lowEnd x e ≤ lowEnd x j ∧ behind x e ≠ ahead x j ∧ ahead x e ≠ behind x j) :
    IsLoop n (behind x s * upTo x t) := by
  have mem := upTo_mem_Fr hx.mem
  have ne := upTo_ne lt le
  have first := between_upTo x lt.le
  have whole := upTo_between x t
  have last : Between (upTo x s) (upTo x t) x := by rwa [Between, ← first.symm.dir_eq ne.symm]
  -- The stretches are the parts from `s` to `t` of the lifts of `x`.
  let Q (A a b B : F) : Prop := a = A * upTo x s ∧ b = A * upTo x t ∧ B = A * x
  have ends {A b B : F} (h : Q A 1 b B ∨ Q B b 1 A) :
      ∃ e, (e = s ∨ e = t) ∧ (A = behind x e ∧ B = ahead x e ∨ B = behind x e ∧ A = ahead x e) := by
    rcases h with ⟨h, -, rfl⟩ | ⟨-, h, rfl⟩ <;> obtain rfl := eq_inv_of_mul_eq_one_left h.symm
    exacts [⟨s, .inl rfl, .inl ⟨rfl, rfl⟩⟩, ⟨t, .inr rfl, .inr ⟨rfl, rfl⟩⟩]
  have inside {C c d D : F} (h : Q C c d D) (mid : Between c 1 d) (hc : c ≠ 1) (hd : d ≠ 1) :
      ∃ j, s < j ∧ j < t ∧ C = behind x j ∧ D = ahead x j := by
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [← mul_inv_cancel C, between_mul_left] at mid
    obtain ⟨j, sj, jt, e⟩ := mid.exists_position lt le (fun e => hc (by rw [e, mul_inv_cancel]))
      fun e => hd (by rw [← e, mul_inv_cancel])
    obtain rfl : C = behind x j := by rw [behind, ← e, inv_inv]
    exact ⟨j, sj, jt, rfl, rfl⟩
  have stretches : OuterStretches fun A a b B => Q A a b B ∨ Q B b a A := by
    have lift {A a b B : F} (h : Q A a b B ∨ Q B b a A) : IsLift x A B := h.imp (·.2.2.symm) (·.2.2.symm)
    refine ⟨Or.symm, fun g h => by simpa only [Q, mul_assoc, mul_right_inj] using h, ?_,
      fun p q => Apart.not_cross_lifts hx.simple (lift p) (lift q), fun {A b B C c d D} p q mid hc hd => ?_⟩
    · rintro A a b B (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      exacts [by simpa using (between_mul_left A).2 first, (between_mul_left B).2 last.symm]
    obtain ⟨e, he, hAB⟩ := ends p
    obtain ⟨j, sj, jt, hC⟩ : ∃ j, s < j ∧ j < t ∧ (C = behind x j ∨ C = ahead x j) :=
      q.elim (fun q => (inside q mid hc hd).imp fun _ h => ⟨h.1, h.2.1, .inl h.2.2.1⟩)
        fun q => (inside q mid.symm hd hc).imp fun _ h => ⟨h.1, h.2.1, .inr h.2.2.2⟩
    obtain ⟨low, ne₁, ne₂⟩ := outer e he j sj jt
    have ne₃ : behind x e ≠ behind x j := by
      rcases he with rfl | rfl
      exacts [behind_ne sj (by omega), (behind_ne jt le).symm]
    have ne₄ : ahead x e ≠ ahead x j := fun h => by have := norm_ahead x e; rw [h, norm_ahead] at this; omega
    have below := min_le_iff.1 (low.trans (show lowEnd x j ≤ C from hC.elim (· ▸ min_le_left ..) (· ▸ min_le_right ..)))
    clear * - below ne₁ ne₂ ne₃ ne₄ hAB hC
    grind
  have piece (u : F) : Q (u * behind x s) u (u * (behind x s * upTo x t)) (u * behind x s * x) :=
    ⟨(inv_mul_cancel_right ..).symm, (mul_assoc ..).symm, rfl⟩
  exact ⟨mul_mem (inv_mem (mem s)) (mem t), fun e => ne (inv_mul_eq_one.1 e), fun u h =>
    stretches.not_cross_stretch (.inl (piece 1)) (.inl (piece u)) (by rwa [one_mul])⟩

/-- The winding number of the first `k` letters of an infinite word. -/
def windingUpTo (p : ℤ → Letter) (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, winding [p i]

theorem windingUpTo_add_period {p : ℤ → Letter} (h : p.Periodic τ) (k : ℕ) :
    windingUpTo p (k + τ) = windingUpTo p k + windingUpTo p τ := by
  rw [add_comm k, windingUpTo, Finset.sum_range_add, add_comm]
  simp only [Nat.cast_add, add_comm (τ : ℤ), h _, windingUpTo]

theorem windingUpTo_mul_period {p : ℤ → Letter} (h : p.Periodic τ) (k : ℕ) :
    windingUpTo p (k * τ) = k * windingUpTo p τ := by
  induction k with
  | zero => simp [windingUpTo]
  | succ k ih => rw [Nat.succ_mul, windingUpTo_add_period h, ih]; push_cast; ring

/-- From the position `o` on, the loop spells the first `k` letters of the word `p`, which has period `τ`. -/
structure Spiral (x : F) (o k τ : ℕ) (p : ℤ → Letter) : Prop where
  pos : 0 < τ
  periodic : p.Periodic τ
  spells : ∀ i < k, x.toWord[o + i]? = some (p i)

namespace Spiral

variable {o k i j : ℕ} {p : ℤ → Letter}

theorem lt_norm (h : Spiral x o k τ p) (hi : i < k) : o + i < x.norm := (List.getElem?_eq_some_iff.1 (h.spells i hi)).1

theorem wind_upTo (h : Spiral x o k τ p) (hi : i ≤ k) : wind (upTo x (o + i)) = wind (upTo x o) + windingUpTo p i := by
  induction i with
  | zero => simp [windingUpTo]
  | succ i ih =>
    obtain ⟨l, hl, -, next, -⟩ := exists_letter (h.lt_norm hi)
    obtain rfl := Option.some.inj ((h.spells i hi).symm.trans hl)
    rw [← add_assoc, next, wind_mul, ih (by omega), wind_mk, add_assoc, windingUpTo, windingUpTo, Finset.sum_range_succ]

theorem subword_eq (h : Spiral x o k τ p) (hi : i + τ ≤ k) :
    subword x (o + i) τ = (List.range τ).map fun d : ℕ => p (i + d) := by
  refine List.ext_getElem? fun d => ?_
  by_cases hd : d < τ
  · rw [subword, List.getElem?_take_of_lt hd, List.getElem?_drop, add_assoc, h.spells _ (by omega)]
    simp [hd]
  · simp [subword, hd]

theorem take_ahead (h : Spiral x o k τ p) (hi : i + τ ≤ k) :
    (ahead x (o + i)).toWord.take τ = (List.range τ).map fun d : ℕ => p (i + d) := by
  rw [toWord_ahead, ← h.subword_eq hi, subword]

theorem take_behind (h : Spiral x o k τ p) (hi : τ ≤ i) (le : i ≤ k) :
    (behind x (o + i)).toWord.take τ = (List.range τ).map fun d : ℕ => opposite (p (i - 1 - d)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [← add_assoc, toWord_behind_add, h.subword_eq le, List.take_left' (by simp [invRev])]
  refine List.ext_getElem (by simp [invRev]) fun d _ hd => ?_
  simp only [List.length_map, List.length_range] at hd
  simp only [invRev, List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  exact congrArg (fun z => opposite (p z)) (by omega)

/-- What holds for one period holds everywhere. -/
theorem everywhere (h : Spiral x o k τ p) {f g : ℤ → Letter} (hf : f.Periodic τ) (hg : g.Periodic τ)
    (e : (List.range τ).map (fun d : ℕ => f d) = (List.range τ).map fun d : ℕ => g d) (z : ℤ) : f z = g z := by
  obtain ⟨d, ⟨pos, lt⟩, same⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun z => f z = g z)
    (fun z => by simp only [hf z, hg z]) (Int.natCast_pos.2 h.pos) z
  lift d to ℕ using pos
  exact same.mpr (List.map_inj_left.1 e d (List.mem_range.2 (by omega)))

theorem backward (h : Spiral x o k τ p) (i : ℤ) : Function.Periodic (fun z => opposite (p (i - 1 - z))) τ :=
  (h.periodic.const_sub _).comp opposite

/-- A spiral is nowhere antiparallel to itself, since it would turn back at the midpoint. -/
theorem take_behind_ne (h : Spiral x o k τ p) (ne : x ≠ 1) (hi : τ ≤ i) (le : i < k) (hj : j + τ ≤ k) :
    (behind x (o + i)).toWord.take τ ≠ (ahead x (o + j)).toWord.take τ := fun e => by
  rw [h.take_behind hi le.le, h.take_ahead hj] at e
  have mirror := h.everywhere (h.backward i) (h.periodic.const_add j) e ((i - j) / 2)
  by_cases parity : ((i : ℤ) - j) % 2 = 1
  · rw [show (i : ℤ) - 1 - (i - j) / 2 = j + (i - j) / 2 by omega] at mirror
    exact side_opposite_ne _ (congrArg side mirror)
  rw [show (j : ℤ) + (i - j) / 2 = i - 1 - (i - j) / 2 + 1 by omega] at mirror
  generalize (i : ℤ) - 1 - (i - j) / 2 = z at mirror
  obtain ⟨d, ⟨pos, lt⟩, same⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun z => opposite (p z) = p (z + 1))
    (fun z => by simp only [add_right_comm z τ 1, h.periodic _]) (Int.natCast_pos.2 h.pos) z
  lift d to ℕ using pos
  replace mirror : opposite (p d) = p (d + 1 : ℕ) := same.mp mirror
  replace lt : d + 1 < k := by omega
  obtain ⟨l, hl, -, -, -, back⟩ := exists_letter (h.lt_norm (Nat.lt_of_succ_lt lt))
  obtain ⟨l', hl', -, -, forth, -⟩ := exists_letter (h.lt_norm lt)
  rw [h.spells _ (by omega), Option.some.injEq] at hl hl'
  exact dir_behind_ne ne (o + d + 1) (by rw [back, add_assoc, forth, ← hl, ← hl', mirror])

/-- **The period of a spiral with four turns has non-zero winding number.** -/
theorem windingUpTo_ne_zero (h : Spiral x o k τ p) (hx : IsLoop n x) (long : 4 * τ ≤ k) : windingUpTo p τ ≠ 0 := by
  have pos := h.pos
  -- In the two middle turns, `s` is the outermost position, `t` is the next, and `s'` is one period away from `s`.
  obtain ⟨s, hs, first⟩ := (Finset.Ico τ (3 * τ)).exists_min_image (fun j => lowEnd x (o + j))
    ⟨τ, Finset.mem_Ico.2 (by omega)⟩
  obtain ⟨s', hs', shift⟩ : ∃ s' ∈ (Finset.Ico τ (3 * τ)).erase s, ∀ z, p (s' + z) = p (s + z) := by
    simp only [Finset.mem_erase, Finset.mem_Ico] at hs ⊢
    by_cases s < 2 * τ
    · exact ⟨s + τ, by omega, fun z => (congrArg p (by omega)).trans (h.periodic _)⟩
    · exact ⟨s - τ, by omega, fun z => (congrArg p (by omega)).trans (h.periodic.sub_eq _)⟩
  obtain ⟨t, ht, second⟩ := Finset.exists_min_image _ (fun j => lowEnd x (o + j)) ⟨s', hs'⟩
  simp only [Finset.mem_erase, Finset.mem_Ico] at hs hs' ht first second
  -- The thread at `t` runs between those at `s` and `s'`, which are parallel for a whole period.
  let cut (y : F) : F := FreeGroup.mk (y.toWord.take τ)
  have mono : Monotone cut := monotone_take τ
  have cut_inj {y z : F} (e : cut y = cut z) : y.toWord.take τ = z.toWord.take τ := by
    simpa only [cut, toWord_mk_take] using congrArg toWord e
  have same : cut (lowEnd x (o + s')) = cut (lowEnd x (o + s)) := by
    rw [lowEnd, lowEnd, mono.map_min, mono.map_min]
    simp only [cut]
    rw [h.take_behind hs.1 (by omega), h.take_behind hs'.2.1 (by omega), h.take_ahead (by omega),
      h.take_ahead (by omega)]
    simp only [sub_eq_add_neg, add_assoc, shift]
  have squeezed := (mono (first t ht.2)).antisymm ((mono (second s' hs')).trans same.le)
  have parallel (z : ℤ) : p (s + z) = p (t + z) := by
    unfold lowEnd at squeezed
    rcases min_choice (behind x (o + s)) (ahead x (o + s)) with e | e <;>
      rcases min_choice (behind x (o + t)) (ahead x (o + t)) with e' | e' <;> rw [e, e'] at squeezed <;>
      have words := cut_inj squeezed
    · rw [h.take_behind hs.1 (by omega), h.take_behind ht.2.1 (by omega)] at words
      have back (i : ℤ) : i - 1 - (-1 - z) = i + z := by omega
      simpa only [back, opposite_opposite] using
        congrArg opposite (h.everywhere (h.backward s) (h.backward t) words (-1 - z))
    · exact (h.take_behind_ne hx.ne_one hs.1 (by omega) (by omega) words).elim
    · exact (h.take_behind_ne hx.ne_one ht.2.1 (by omega) (by omega) words.symm).elim
    · rw [h.take_ahead (by omega), h.take_ahead (by omega)] at words
      exact h.everywhere (h.periodic.const_add s) (h.periodic.const_add t) words z
  -- So their distance `d` is a period too, and the loop between them is simple.
  obtain ⟨a, d, ends⟩ : ∃ a d, s = a ∧ t = a + d ∨ t = a ∧ s = a + d := ⟨min s t, max s t - min s t, by omega⟩
  have period (z : ℤ) : p (z + d) = p z := by
    have := parallel (z - a)
    rcases ends with ⟨e, e'⟩ | ⟨e, e'⟩
    · rwa [show (s : ℤ) + (z - a) = z by omega, show (t : ℤ) + (z - a) = z + d by omega, eq_comm] at this
    · rwa [show (t : ℤ) + (z - a) = z by omega, show (s : ℤ) + (z - a) = z + d by omega] at this
  have simple := isLoop_between_outermost (s := o + a) (t := o + (a + d)) hx (by omega) (h.lt_norm (by omega)).le
    fun e he j aj jb => by
      obtain ⟨e, rfl⟩ : ∃ e', e = o + e' := ⟨e - o, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j', j = o + j' := ⟨j - o, by omega⟩
      refine ⟨?_, fun eq => h.take_behind_ne (i := e) (j := j) hx.ne_one (by omega) (by omega) (by omega) (by rw [eq]),
        fun eq => h.take_behind_ne (i := j) (j := e) hx.ne_one (by omega) (by omega) (by omega) (by rw [eq])⟩
      obtain rfl | rfl : e = s ∨ e = t := by omega
      exacts [first j (by omega), second j (by omega)]
  -- A simple loop has non-zero winding number, and all periods wind at the same rate.
  have encloses := simple.wind_ne_zero
  rw [behind, wind_mul, wind_inv, h.wind_upTo (by omega), h.wind_upTo (by omega),
    windingUpTo_add_period period] at encloses
  intro zero
  have := windingUpTo_mul_period h.periodic d
  rw [mul_comm, windingUpTo_mul_period period, zero, mul_zero, mul_eq_zero] at this
  omega

end Spiral

/-- **A subword of a small simple loop that agrees with its shift by `τ` is short compared with `τ`.** -/
theorem lt_of_subword_eq_shift {o k : ℕ} (hx : IsLoop n x) (small : Small H x) (pos : 0 < τ) (le : o + τ + k ≤ x.norm)
    (same : subword x o k = subword x (o + τ) k) : k + τ < (2 * H + 4) * τ := by
  by_contra! long
  have spiral : Spiral x o (k + τ) τ fun z => x.toWord[o + (z % τ).toNat]?.getD (0, true) := by
    refine ⟨pos, fun z => by simp, fun i hi => ?_⟩
    rw [← Int.natCast_mod, Int.toNat_natCast]
    induction i using Nat.strong_induction_on with | _ i ih => ?_
    rcases lt_or_ge i τ with lt | ge
    · rw [Nat.mod_eq_of_lt lt, List.getElem?_eq_getElem (show o + i < x.norm by omega), Option.getD_some]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ge
      rw [Nat.add_mod_left, ← ih i (by omega) (by omega), subword_eq_iff.1 same i (by omega), add_assoc]
  have nonzero := spiral.windingUpTo_ne_zero hx (by nlinarith)
  have far := spiral.wind_upTo long
  rw [windingUpTo_mul_period spiral.periodic] at far
  have bounded (t : ℕ) : |wind (upTo x t)| ≤ H := small.abs_wind_le (upTo_between x t)
  have h₁ := abs_le.1 (bounded o)
  have h₂ := abs_le.1 (far ▸ bounded _)
  push_cast at h₂
  rcases lt_or_gt_of_ne nonzero with h | h <;> nlinarith

end BraidConjugacy
