import Shared.Complexity.WordRAM.Fast.Tactic

/-! # Loops, and filling an array -/

noncomputable section

namespace Complexity.WordRAM

open Finset

variable {α : Type} [Stored α] {β γ : α → Type} [∀ a, Stored (β a)] [∀ a, Stored (γ a)] {T m n : α → ℕ}

/-- **A while loop** with the invariant `I`. An iteration takes the time `C`, and the potential `Φ` falls by more than that. -/
theorem Fast.while {start : ∀ a, β a} (I live : ∀ a, β a → Prop) (step : ∀ a s, I a s → live a s → β a) (C Φ : ∀ a, β a → ℕ)
    (hstart : Fast T start) (small : Small T I)
    (hlive : FastDec (fun _ : {p : Σ a, β a // I p.1 p.2} => 0) fun p => live p.1.1 p.1.2)
    (hstep : Fast (fun p : {p : Σ a, β a // I p.1 p.2 ∧ live p.1 p.2} => C p.1.1 p.1.2) fun p => step p.1.1 p.1.2 p.2.1 p.2.2)
    (init : ∀ a, I a (start a)) (time : Within T fun a => Φ a (start a))
    (go : ∀ a s i l, I a (step a s i l) ∧ Φ a (step a s i l) + C a s < Φ a s) :
    ∃ f : ∀ a, β a, Fast T f ∧ ∀ a, I a (f a) ∧ ¬live a (f a) := by
  classical
  let next (a : α) (s : β a) := if h : I a s ∧ live a s then step a s h.1 h.2 else s
  have fixed {a s} (l : ¬live a s) : next a s = s := dite_eq_right (not_and_of_not_right _ l)
  have ends (a : α) (n : ℕ) : ∀ s, I a s → Φ a s < n → ∃ z, (I a z ∧ ¬live a z) ∧ ∀ k, n ≤ k → (next a)^[k] s = z := by
    induction n with
    | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro s i lt
      by_cases l : live a s
      · obtain ⟨z, final, eq⟩ := ih _ (go a s i l).1 (by have := (go a s i l).2; omega)
        refine ⟨z, final, fun k le => ?_⟩
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < k by omega)
        rw [Function.iterate_succ_apply, show next a s = step a s i l from dite_eq_left ⟨i, l⟩, eq k (by omega)]
      · exact ⟨s, ⟨i, l⟩, fun k _ => Function.iterate_fixed (fixed l) k⟩
  let final (a : α) (s : β a) := (next a)^[Φ a s + 1] s
  refine ⟨fun a => final a (start a), Samples.within (T' := fun a => T a + Φ a (start a)) ?_ (Within.self.add time), fun a => ?_⟩
  · refine Samples.loop I (fun a s => Decidable.decide (live a s)) (fun a s => .pure (next a s)) (fun a s => .pure (final a s)) C Φ
      (hstart.mono fun _ => Nat.le_add_right ..) (small.mono fun _ => Nat.le_add_right ..) (.decide hlive) ?_
      (fun a => ⟨init a, Nat.le_add_left ..⟩) (fun a s i l => ?_)
      fun a s _ l => congrArg _ (Function.iterate_fixed (fixed (of_decide_eq_false l)) _)
    · exact Fast.congr (hstep.comp (φ := fun p : {p : Σ a, β a // I p.1 p.2 ∧ Decidable.decide (live p.1 p.2) = true} =>
        ⟨p.1, p.2.1, of_decide_eq_true p.2.2⟩) Fast.self.same fun _ => le_rfl) fun p => dite_eq_left ⟨p.2.1, of_decide_eq_true p.2.2⟩
    · replace l := of_decide_eq_true l
      have eq : next a s = step a s i l := dite_eq_left ⟨i, l⟩
      obtain ⟨z, -, same⟩ := ends a _ _ (go a s i l).1 (Nat.lt_succ_self _)
      refine ⟨congrArg Law.pure (?_ : (next a)^[Φ a s] (next a s) = (next a)^[Φ a (next a s) + 1] (next a s)),
        by simpa [Law.support_pure, eq] using go a s i l⟩
      rw [eq, same _ le_rfl, same _ (by have := (go a s i l).2; omega)]
  · obtain ⟨z, h, same⟩ := ends a _ _ (init a) (Nat.lt_succ_self _)
    rwa [← same _ le_rfl] at h

/-- The law after the `m` random steps with the numbers `i, i + 1, …`. -/
def steps {β : Type} (step : ℕ → β → Law β) (i : ℕ) : ℕ → β → Law β
  | 0, s => .pure s
  | m + 1, s => (step i s).bind (steps step (i + 1) m)

/-- **A random for loop.** The state has the law `μ a i` after `i` steps, and the step `i` takes the time `C a i`. -/
theorem Samples.forRange {start : ∀ a, β a} (μ : ∀ a, ℕ → Law (β a)) (step : ∀ a, ℕ → β a → Law (β a)) (C : α → ℕ → ℕ)
    (hn : Fast T n) (hstart : Fast T start) (small : Small T fun a s => ∃ i ≤ n a, s ∈ (μ a i).support)
    (hstep : Samples (fun p : {p : Σ a, ℕ × β a // p.2.1 < n p.1 ∧ p.2.2 ∈ (μ p.1 p.2.1).support} => C p.1.1 p.1.2.1)
      fun p => step p.1.1 p.1.2.1 p.1.2.2)
    (zero : ∀ a, μ a 0 = .pure (start a)) (succ : ∀ a, ∀ i < n a, μ a (i + 1) = (μ a i).bind (step a i))
    (time : Within T fun a => ∑ i ∈ range (n a), (C a i + 1)) : Samples T fun a => μ a (n a) := by
  let I (a : α) (s : ℕ × ℕ × β a) := s.2.1 + s.1 = n a ∧ s.2.2 ∈ (μ a s.2.1).support
  let T' (a : α) := T a + ∑ i ∈ range (n a), (C a i + 1)
  have more (a) : T a ≤ T' a := Nat.le_add_right ..
  have count (a) : n a ≤ T' a := by simp [T', sum_add_distrib]; omega
  have one : Samples (fun p : {p : Σ a, ℕ × ℕ × β a // I p.1 p.2 ∧ decide (0 < p.2.1) = true} => C p.1.1 p.1.2.2.1)
      fun p => step p.1.1 p.1.2.2.1 p.1.2.2.2 :=
    hstep.comp (φ := fun p : {p : Σ a, ℕ × ℕ × β a // I p.1 p.2 ∧ decide (0 < p.2.1) = true} =>
      ⟨⟨p.1.1, p.1.2.2⟩, (Nat.lt_add_of_pos_right (of_decide_eq_true p.2.2)).trans_eq p.2.1.1, p.2.1.2⟩) (by fast) fun _ => le_rfl
  have run := Samples.loop (T := T') (start := fun a => (n a, 0, start a)) I (fun _ s => 0 < s.1)
    (fun a s => (step a s.2.1 s.2.2).map fun b => (s.1 - 1, s.2.1 + 1, b))
    (fun a s => (steps (step a) s.2.1 s.1 s.2.2).map fun b => (0, n a, b)) (fun a s => C a s.2.1)
    (fun a s => ∑ j ∈ range s.1, (C a (s.2.1 + j) + 1)) ((hn.pair ((Fast.const 0).pair hstart)).mono more)
    ((small.mono more).imp 1 fun a B _ time fits s inv => by
      have := count a
      have := inv.1
      rw [pow_one]
      exact ⟨show s.1 ≤ B by omega, show s.2.1 ≤ B by omega, fits _ ⟨_, by omega, inv.2⟩⟩)
    (by fast) (one.map (by fast)) (fun a => ⟨⟨Nat.zero_add _, by simp [zero, Law.support_pure]⟩, by simp [T']⟩) ?_ ?_
  · refine ((run.within (Within.self.add time)).map (φ := fun _ s => s.2.2) (by fast)).congr fun a => ?_
    have rest (k : ℕ) : ∀ i, i + k = n a → μ a (n a) = (μ a i).bind (steps (step a) i k) := by
      induction k with
      | zero => exact fun i h => congrArg (μ a) h.symm
      | succ k ih => intro i h; rw [ih (i + 1) (by omega), succ a i (by omega)]; rfl
    rw [rest (n a) 0 (Nat.zero_add _), zero]
    rfl
  · rintro a ⟨_ | k, i, s⟩ ⟨sum, mem⟩ live
    · simp at live
    refine ⟨rfl, fun s' possible => ?_⟩
    obtain ⟨b, mem', rfl⟩ := Law.mem_support_map.1 possible
    dsimp only [I] at sum mem mem' ⊢
    refine ⟨⟨by omega, by rw [succ a i (by omega)]; exact Law.mem_support_bind.2 ⟨s, mem, mem'⟩⟩, ?_⟩
    simp only [sum_range_succ', Nat.add_sub_cancel, Nat.add_right_comm i 1, ← Nat.add_assoc, Nat.add_zero]
    omega
  · rintro a ⟨_ | k, i, s⟩ ⟨sum, -⟩ live
    · exact congrArg (fun j => Law.pure (0, j, s)) sum.symm
    · simp at live

/-- **A for loop.** The state is `s a i` after `i` steps, and the step `i` takes the time `C a i`. -/
theorem Fast.forRange (s : ∀ a, ℕ → β a) (step : ∀ a, ℕ → β a → β a) (C : α → ℕ → ℕ) (hn : Fast T n)
    (hstart : Fast T fun a => s a 0) (small : Small T fun a b => ∃ i ≤ n a, b = s a i)
    (hstep : Fast (fun p : {p : Σ a, ℕ × β a // p.2.1 < n p.1 ∧ p.2.2 = s p.1 p.2.1} => C p.1.1 p.1.2.1)
      fun p => step p.1.1 p.1.2.1 p.1.2.2)
    (succ : ∀ a, ∀ i < n a, s a (i + 1) = step a i (s a i)) (time : Within T fun a => ∑ i ∈ range (n a), (C a i + 1)) :
    Fast T fun a => s a (n a) :=
  have one := hstep.comp (T' := fun p : {p : Σ a, ℕ × β a // p.2.1 < n p.1 ∧ p.2.2 ∈ (Law.pure (s p.1 p.2.1)).support} => C p.1.1 p.1.2.1)
    (Fast.subtypeMk (hp := fun p => by simpa only [Law.support_pure, mem_singleton] using p.2) Fast.self.subtypeVal) fun _ => le_rfl
  Samples.forRange (fun a i => .pure (s a i)) (fun a i b => .pure (step a i b)) C hn hstart
    (by simpa only [Law.support_pure, mem_singleton] using small) one
    (fun _ => rfl) (fun a i lt => congrArg Law.pure (succ a i lt)) time

theorem Small.family {I : ∀ p : Σ a, Fin (n a), β p.1 → Prop} (h : Small (fun p : Σ a, Fin (n a) => T p.1) I)
    (le : ∀ a, n a ≤ T a) : Small T fun a b => ∃ i, I ⟨a, i⟩ b := fun k =>
  (h k).imp fun _ h a B ad b ⟨i, hb⟩ => h ⟨a, i⟩ B ⟨ad.two, ⟨ad.fits, i.2.le.trans ((le a).trans ad.time)⟩, ad.time⟩ b hb

/-- An array of independent samples, each with its own time. -/
theorem Samples.pi_sum {μ : ∀ a, Fin (n a) → Law (β a)} (C : α → ℕ → ℕ) (hn : Fast T n)
    (h : Samples (fun p : Σ a, Fin (n a) => C p.1 p.2) fun p => μ p.1 p.2)
    (time : Within T fun a => ∑ i ∈ range (n a), (C a i + 1)) : Samples T fun a => Law.pi (μ a) := by
  let T' (a : α) := T a + ∑ i ∈ range (n a), (C a i + 1)
  have count (a) : n a ≤ T' a := by simp [T', sum_add_distrib]; omega
  have each (p : Σ a, Fin (n a)) : C p.1 p.2 ≤ T' p.1 := (Nat.le_succ _).trans <|
    (single_le_sum (f := fun i => C p.1 i + 1) (fun _ _ => Nat.zero_le _) (mem_range.2 p.2.2)).trans (Nat.le_add_left ..)
  let ν (a : α) (i : ℕ) : Law (Σ k, Fin k → β a) :=
    if h : i ≤ n a then (Law.pi fun j : Fin i => μ a (j.castLE h)).map (⟨i, ·⟩) else .pure ⟨0, Fin.elim0⟩
  have run : Samples T' fun a => ν a (n a) := by
    refine Samples.forRange (start := fun _ => ⟨0, Fin.elim0⟩) ν
      (fun a i s => if h : i < n a then (μ a ⟨i, h⟩).map fun b => ⟨s.1 + 1, Fin.snoc s.2 b⟩ else .pure s) C
      (hn.mono fun _ => Nat.le_add_right ..) ((Fast.const 0).sigmaMk (δ := fun a k => Fin k → β a) .emptyArray)
      (((h.mono each).small.family count).imp 1 ?_) ?_ (fun a => ?_) (fun a i lt => ?_) (.of_le fun a => by dsimp only [T']; omega)
    · rintro a B - time fits s ⟨i, le, mem⟩
      simp only [ν, dite_eq_left le, Law.mem_support_map, Law.mem_support_pi] at mem
      obtain ⟨x, mem, rfl⟩ := mem
      rw [pow_one]
      exact ⟨le.trans ((count a).trans time), fun j => fits _ ⟨_, mem j⟩⟩
    · refine Samples.congr (Samples.map ?_ ?_) fun p => dite_eq_left p.2.1
      · exact h.comp (φ := fun p : {p : Σ a, ℕ × Σ k, Fin k → β a // p.2.1 < n p.1 ∧ p.2.2 ∈ (ν p.1 p.2.1).support} =>
          ⟨p.1.1, p.1.2.1, p.2.1⟩) (by fast) fun _ => le_rfl
      · fast
    · simp only [ν, dite_eq_left (Nat.zero_le _)]
      rw [Law.pi_of_isEmpty _ Fin.elim0]
      rfl
    · simp only [ν, dite_eq_left lt, dite_eq_left lt.le, dite_eq_left (Nat.add_one_le_of_lt lt)]
      rw [Law.pi_finSnoc]
      rfl
  have last (a) : ν a (n a) = (Law.pi (μ a)).map (⟨n a, ·⟩) := dite_eq_left le_rfl
  let out (a : α) (s : Σ k, Fin k → β a) : Fin (n a) → β a :=
    if h : n a = s.1 then fun i => s.2 (i.cast h) else (Law.pi (μ a)).nonempty.some
  have array : Fast (fun p : {p : Σ a, Σ k, Fin k → β a // p.2 ∈ (ν p.1 (n p.1)).support} => T p.1.1) fun p => p.1.2.2 := by fast
  have out_mk (a) (x) : out a ⟨n a, x⟩ = x := dite_eq_left rfl
  refine ((run.within (Within.self.add time)).bind_support (ν := fun a s => .pure (out a s))
    (array.same ?_)).congr fun a => by simp only [last, Law.map_bind, out_mk]; rfl
  rintro ⟨⟨a, s⟩, mem⟩
  obtain ⟨x, -, rfl⟩ := Law.mem_support_map.1 (last a ▸ mem : s ∈ _)
  dsimp only
  rw [out_mk]
  exact ⟨rfl, rfl⟩

theorem within_shares (le : ∀ a, n a ≤ T a) : Within T fun a => ∑ _i ∈ range (n a), (T a / n a + 1) :=
  .of_le_mul 2 fun a => by
    have := le a
    have := Nat.mul_div_le (T a) (n a)
    rw [sum_const, card_range, smul_eq_mul, Nat.mul_add]
    omega

@[fast_rule] theorem Samples.pi {μ : ∀ a, Fin (n a) → Law (β a)} (hn : Fast T n)
    (h : Samples (fun p : Σ a, Fin (n a) => T p.1 / n p.1) fun p => μ p.1 p.2) (le : ∀ a, n a ≤ T a) :
    Samples T fun a => Law.pi (μ a) := .pi_sum (fun a _ => T a / n a) hn h (within_shares le)

/-- Filling an array, with a time for each entry. -/
theorem Fast.lam_sum {f : ∀ a, Fin (n a) → β a} (C : α → ℕ → ℕ) (hn : Fast T n)
    (h : Fast (fun p : Σ a, Fin (n a) => C p.1 p.2) fun p => f p.1 p.2)
    (time : Within T fun a => ∑ i ∈ range (n a), (C a i + 1)) : Fast T f :=
  (Samples.pi_sum (μ := fun a i => .pure (f a i)) C hn h time).congr fun _ => (Law.pi_pure _).symm

@[fast_rule] theorem Fast.lam {f : ∀ a, Fin (n a) → β a} (hn : Fast T n)
    (h : Fast (fun p : Σ a, Fin (n a) => T p.1 / n p.1) fun p => f p.1 p.2) (le : ∀ a, n a ≤ T a) : Fast T fun a i => f a i :=
  .lam_sum (fun a _ => T a / n a) hn h (within_shares le)

end Complexity.WordRAM
