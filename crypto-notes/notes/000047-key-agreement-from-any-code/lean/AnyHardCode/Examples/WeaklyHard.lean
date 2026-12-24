import AnyHardCode.Examples.HardCode
import AnyHardCode.LargeField.Shapes
import Shared.Cryptography.Spaces

/-! # Weak hardness is neither impossible nor automatic

A sampler can be weakly hard for the same dull reason: a small circuit cannot read all the rows of the code. -/

noncomputable section
namespace AnyHardCode.Examples
open Complexity Cryptography Finset
open Matrix (single swap swap_mul_self)

section
variable {F : Type} [Field F] {n : ℕ}

/-- An involution of a set preserves its uniform distribution. -/
theorem ex_cond_involution {Ω : Type} [Finite Ω] [Nonempty Ω] {E : Ω → Prop} {e : Ω → Ω} (inv : Function.Involutive e)
    (keeps : ∀ a, E a → E (e a)) (φ : Ω → ℝ) : (((unif Ω).cond E).ex fun a => φ (e a)) = ((unif Ω).cond E).ex φ := by
  have same : (fun a => E (e a)) = E := funext fun a => propext ⟨fun h => by simpa only [inv a] using keeps _ h, keeps a⟩
  have := Law.cond_map (unif Ω) e E
  rw [unif_map, law_bijective inv.bijective, same] at this
  exact congr(($this).ex φ).symm

/-- All the matrices with a single 1 have the same random copy. -/
theorem randomCopy_single [Fintype F] (o r j : Fin n) : randomCopy (single r j (1 : F)) = randomCopy (single o o 1) := by
  have eq : single r j 1 = swap F o r * (single o o (1 : F) * swap F o j) := by
    simp [swap, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  refine Law.ext' fun φ => ?_
  simp only [randomCopy, Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_pure]
  refine Eq.trans (Law.ex_congr _ fun b => ?_) (ex_cond_involution (e := (· * swap F o r))
    (fun b => by simp only [mul_assoc, swap_mul_self, mul_one])
    (fun b hb => hb.mul (Matrix.GeneralLinearGroup.swap F o r).isUnit) _)
  refine Eq.trans (Law.ex_congr _ fun h => ?_) (ex_cond_involution (e := (swap F o j * ·))
    (fun h => by simp only [← mul_assoc, swap_mul_self, one_mul])
    (fun h ⟨σ, mask⟩ => ⟨σ * .swap o j, fun i k => by rw [swap, PEquiv.toMatrix_toPEquiv_mul]; exact mask _ _⟩) _)
  simp only [eq, mul_assoc]

/-- One entry of the mask, chosen from the copy alone, shows the column of the code. -/
theorem exists_entry (o : Fin n) (x' : Mat F n) : ∃ k, ∀ r j h, Unmasks (single r j 1) x' h → (h o k ≠ 0 ↔ j = o) := by
  by_cases! copy : ∃ r j h, Unmasks (single r j 1) x' h
  · obtain ⟨_, j₀, h₀, ⟨σ₀, mask₀⟩, same₀⟩ := copy
    refine ⟨σ₀ j₀, fun r j h ⟨⟨σ, mask⟩, same⟩ => ?_⟩
    rw [← same₀, ofGenerator_single_mul, ofGenerator_single_mul] at same
    rw [mask, (mask j _).1 ((ne_zero_iff_of_span_eq same _).2 ((mask₀ j₀ _).2 rfl)), σ.injective.eq_iff]
  · exact ⟨o, by simp [copy]⟩

/-- A small circuit misses half of the rows. For each of these, it fails on one of the two codes with a 1 in that row. -/
theorem fails_often [Bits F] [Faithful F] [NeZero n] {T : ℕ} (long : 2 * (2 * T + len F) ≤ n) {o j : Fin n} (other : j ≠ o)
    {f : Mat F n × Mat F n → Law (Mat F n)} (small : HasRandomCirc f T) (x' : Mat F n) :
    1 / 2 ≤ (unif (Fin n)).ex fun r => ((f (single r o 1, x')).pr fun h => ¬Unmasks (single r o 1) x' h) +
      (f (single r j 1, x')).pr fun h => ¬Unmasks (single r j 1) x' h := by
  obtain ⟨coins, le, g, circuit, eq⟩ := small
  obtain ⟨k, shows⟩ := exists_entry o x'
  obtain ⟨rows, few, blind⟩ := reads_few_rows (f := fun x => f (x, x'))
    ⟨coins, le, fun p => g ((p.1, x'), p.2), circuit.comp_proj (by fun_prop), fun _ => eq _⟩ o k
  refine le_trans ?_ (Law.pr_le_ex _ (E := (· ∉ rows)) (fun _ => by positivity) fun r unread => ?_)
  · have : (2 * #rows : ℝ) ≤ n := mod_cast by omega
    have := NeZero.pos n
    rw [Law.pr_not, pr_unif_mem, Fintype.card_fin]
    field_simp
    linarith
  · exact (blind r unread o j).ge.trans (add_le_add (Law.pr_mono _ fun _ zero unmasks => (shows _ _ _ unmasks).2 rfl zero)
      (Law.pr_mono _ fun _ nonzero unmasks => other ((shows _ _ _ unmasks).1 nonzero)))

end

/-- A matrix with a single 1, in a random row and one of two columns, is weakly hard for circuits of size about n / 4. -/
theorem weaklyHard_single (s : Shape) {T : ℕ} (long : 2 * (2 * T + Nat.clog 2 s.p) ≤ s.n) {o j : Fin s.n} (other : j ≠ o) :
    WeaklyHard ((unif (Fin s.n)).bind fun r => (unif F2).map fun b => ⟨s, single r (if b = 0 then o else j) 1⟩) T (1 / 4) := by
  intro f small
  obtain ⟨μ, same⟩ : ∃ μ : Law s.Code, ∀ r j, randomCopy (single r j 1) = μ := ⟨_, randomCopy_single o⟩
  have := μ.const_le_ex (fails_often (by rwa [len_zmod]) other (small s))
  rw [Law.ex_comm] at this
  simp only [Law.ex_bind, Law.ex_map, ex_unif_F2, ite_true, one_ne_zero, ite_false, Law.ex_div_const, Law.ex_add, same] at this ⊢
  linarith

/-- A machine finds a prime between `n` and `2 n`. -/
theorem exists_shapes : ∃ s : ℕ → Shape, PTime enc s ∧ ∀ n ≥ 2, (s n).n = n ∧ (s n).p ≤ 2 * n := by
  obtain ⟨p, hp, spec⟩ := PDec.exists_ptime_nat (e := enc) (p := fun n p => max n 2 < p ∧ p.Prime) (b := fun n => 2 * max n 2)
    (by ptime) (by ptime) fun n => (Nat.exists_prime_lt_and_le_two_mul (max n 2) (by omega)).imp fun _ => by tauto
  have fast : PTime enc fun n => (max n 2, p n) := by ptime
  exact ⟨fun n => ⟨(max n 2, p n), le_max_right .., (spec n).2⟩, fast,
    fun n two => ⟨max_eq_left two, (spec n).1.trans (by omega)⟩⟩

/-- Some sampler meets the hypotheses of Corollary 6.2(b), against circuits of linear size. -/
theorem exists_weaklyHard : ∃ D : ℕ → Law (Σ s : Shape, s.Code), Samplable D ∧ (∀ n ≥ 2, ∀ x ∈ (D n).support, x.1.n = n) ∧
    ∀ n ≥ 2, ∀ T, 4 * T + 2 * Nat.clog 2 (2 * n) ≤ n → WeaklyHard (D n) T (1 / 8) := by
  obtain ⟨s, hs, spec⟩ := exists_shapes
  have field := Shape.pring hs
  have length := Shape.ptime_n hs
  obtain ⟨row, sample, close⟩ := (PApprox.unif (PUniform.of_listed (Listed.fin length))).exists_sample (PTime.const 3)
  let o (n) : Fin (s n).n := ⟨0, NeZero.pos _⟩
  let j (n) : Fin (s n).n := ⟨1, (s n).two_le_n⟩
  have ho : PTime enc o := (PTime.const 0 : PTime enc fun _ : ℕ => 0)
  have hj : PTime enc j := (PTime.const 1 : PTime enc fun _ : ℕ => 1)
  refine ⟨fun n => (row n).bind fun r => (unif F2).map fun b => ⟨s n, single r (if b = 0 then o n else j n) 1⟩,
    samplable_iff.2 (sample.bind (PSample.law (X := fun _ => F2) (.const F2) (by unfold single; ptime))),
    fun n two x mem => ?_, fun n two T long f small => ?_⟩
  · obtain ⟨r, -, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨b, -, rfl⟩ := Law.mem_support_map.1 mem
    exact (spec n two).1
  · have := Nat.clog_mono_right 2 (spec n two).2
    have ideal := weaklyHard_single (s n) (T := T) (by have := (spec n two).1; omega) (o := o n) (j := j n)
      (by simp [o, j]) f small
    rw [Law.ex_bind] at ideal ⊢
    refine le_trans ?_ (sub_le_comm.1 (abs_sub_le_iff.1 ((close n).abs_ex_sub_le
      (fun _ => Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..)
      fun _ => Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one ..)).2)
    exact le_trans (by norm_num) (sub_le_sub_right ideal _)

/-- Attackers exist, and can win: the zero code is not weakly hard. -/
theorem zero_not_weaklyHard (s : Shape) {δ : ℝ} (pos : 0 < δ) : ¬WeaklyHard (.pure ⟨s, 0⟩) 0 δ := fun hard => by
  have := hard (fun _ _ => .pure 1) fun s => ⟨0, le_rfl, _, (IsProj.const (1 : s.Code)).hasCirc, fun _ => (law_const _).symm⟩
  have wins : Unmasks (0 : s.Code) 0 1 := ⟨⟨1, by simp [Matrix.one_apply, eq_comm]⟩, by rw [zero_mul]⟩
  exact pos.not_ge (by simpa [randomCopy, Law.pr, wins] using this)

end AnyHardCode.Examples
