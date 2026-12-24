import PrivacyLifting.HoeffdingHaltedRuns
import PrivacyLifting.SpreadWordBound
/-! Small instances that meet the hypotheses, and mutants (statements with one term or hypothesis dropped or altered) proved false. -/
open Finset Classical
noncomputable section
namespace SearchSampler

/-- MeetingLemma with its two constants and its hypothesis on γ as parameters. -/
def MeetingDial (c1 c2 : ℝ) (Hγ : ℝ → Prop) : Prop :=
  ∀ (V Ω : Type) [Fintype V] [Fintype Ω] (π : V → ℝ) (μ : Ω → ℝ) (k l : ℕ) (a : Ω → Fin k → V)
  (τ lam γ : ℝ), IsLaw π → IsLaw μ → 0 < τ * k → τ * k ≤ 2 * Fintype.card V → Hγ γ →
  (∀ i, pr μ (fun ω => π (a ω i) < τ / Fintype.card V) ≤ lam) → (∀ i j, i ≠ j → pr μ (fun ω => a ω i = a ω j) ≤ γ) →
  pr (both μ (iid π l)) (fun z => Miss (a z.1) z.2) ≤ c1 * lam + c2 * k * γ + (1 - τ * k / (2 * Fintype.card V)) ^ l
theorem dial_meeting : MeetingDial 4 2 (0 ≤ ·) ↔ MeetingLemma := Iff.rfl

theorem unit_law : IsLaw (fun _ : Unit => (1 : ℝ)) := ⟨fun _ => zero_le_one, by simp⟩
theorem miss_fixed {V : Type} [Fintype V] (π : V → ℝ) {k : ℕ} (a : Fin k → V) (l : ℕ) :
    pr (both (fun _ : Unit => (1 : ℝ)) (iid π l)) (fun z => Miss a z.2) = (pr π (fun v => ∀ i, a i ≠ v)) ^ l := by
  rw [pr_both, ← pr_iid_all]
  simp only [univ_unique, sum_singleton, one_mul]
  congr 1; funext b
  exact propext ⟨fun h j i => h i j, fun h i j => h j i⟩

/-- Toy: |V| = 4, uniform, k = 2 distinct values, l = 3: premises hold, miss = 1/8, bound 27/64. -/
theorem toy_meeting : pr (both (fun _ : Unit => (1 : ℝ)) (iid (fun _ : Bool × Bool => (1 / 4 : ℝ)) 3))
      (fun z => Miss (![(true, true), (true, false)]) z.2) = 1 / 8 ∧
    pr (both (fun _ : Unit => (1 : ℝ)) (iid (fun _ : Bool × Bool => (1 / 4 : ℝ)) 3))
      (fun z => Miss (![(true, true), (true, false)]) z.2) ≤ 27 / 64 := by
  constructor
  · rw [miss_fixed]; simp [pr, Fintype.sum_prod_type, Fin.forall_fin_two]; norm_num
  · have := meeting_lemma (Bool × Bool) Unit (fun _ => 1 / 4) (fun _ => 1) 2 3 (fun _ => ![(true, true), (true, false)]) 1 0 0
      ⟨fun _ => by norm_num, by simp⟩ unit_law (by norm_num) (by simp) le_rfl
      (fun i => by simp [pr]) (fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [pr])
    refine this.trans (le_of_eq ?_); simp; norm_num

/-- Toy: SearchSame is below 1 for four words, h(x,y,z) = x + z, N = 512, N' = 1, τ = 1/16. -/
theorem toy_searchSame : let T := fun _ : ZMod 4 => (1 / 4 : ℝ); let h := fun t : ZMod 4 × ZMod 4 × ZMod 4 => t.1 + t.2.2
    pr (both (both T (iid (both T T) 1)) (iid (both T (both T T)) 512))
      (fun z => Miss (fun i => h (z.1.1, z.1.2 i)) (fun j => h (z.2 j))) ≤ 19 / 20 := by
  intro T h
  obtain ⟨e, b, -⟩ := searchSame (ZMod 4) (ZMod 4) h T 512 1 (1 / 16) ⟨fun _ => by norm_num [T], by simp [T]⟩ (by norm_num)
  rw [← e] at b
  have g : pr (both T (both (both T T) (both T T))) (fun z => h (z.1, z.2.1) = h (z.1, z.2.2)) = 1 / 4 := by
    simp [pr, both, T, h, Fintype.sum_prod_type]; norm_num
  have x : Real.exp (-4) ≤ 1 / 5 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 4])
  rw [g] at b
  refine b.trans ?_
  have : (-(1 / 16 : ℝ) * (1 / Fintype.card (ZMod 4)) * (512 : ℕ) * (1 : ℕ) / 2) = -4 := by simp; norm_num
  rw [this]; norm_num; linarith

/-- Mutant: drop the collision term 2kγ. -/
theorem mutant_no_collision_term : ¬ MeetingDial 4 0 (0 ≤ ·) := by
  intro hm
  have := hm Bool Unit (fun _ => 1 / 2) (fun _ => 1) 4 1 (fun _ _ => true) 1 0 1
    ⟨fun _ => by norm_num, by simp⟩ unit_law (by norm_num) (by simp; norm_num) zero_le_one
    (fun i => by simp [pr]) (fun i j h => by simp [pr])
  rw [miss_fixed] at this
  simp [pr] at this; norm_num at this
/-- Mutant: drop the light term 4λ. -/
theorem mutant_no_light_term : ¬ MeetingDial 0 2 (0 ≤ ·) := by
  intro hm
  have := hm Bool Unit (fun b => if b then 0 else 1) (fun _ => 1) 1 1 (fun _ _ => true) 1 1 0
    ⟨fun b => by cases b <;> simp, by simp⟩ unit_law (by norm_num) (by simp; norm_num) le_rfl
    (fun i => pr_le_one unit_law _) (fun i j h => absurd (Subsingleton.elim i j) h)
  rw [miss_fixed] at this
  simp [pr] at this; norm_num at this
/-- Mutant: no sign premise on γ (k = 1 has no pair). -/
theorem mutant_no_sign : ¬ MeetingDial 4 2 (fun _ => True) := by
  intro hm
  have := hm Bool Unit (fun _ => 1 / 2) (fun _ => 1) 1 1 (fun _ _ => true) 1 0 (-1)
    ⟨fun _ => by norm_num, by simp⟩ unit_law (by norm_num) (by simp; norm_num) trivial
    (fun i => by simp [pr]) (fun i j h => absurd (Subsingleton.elim i j) h)
  rw [miss_fixed] at this
  simp [pr] at this; norm_num at this

/-- With injective hashes, every stamped word can be closed. Injectivity needs infinitely many words; the mutants below use this over ℕ to show that a meeting is needed. -/
theorem binding {W : Type} [Zero W] (H : Hs W) (P : W → Prop) (hc : Function.Injective H.ch)
    (hn : ∀ a b c d, H.nd a b = H.nd c d → a = c ∧ b = d) (hl : ∀ a b c d, H.ls a b = H.ls c d → a = c ∧ b = d)
    {n : W} (hs : Stamp H P n) : ∀ m, Opens H n m → ∀ w ∈ m, P w := by
  have tr : ∀ d r m, Tree H d r m → ∀ d' r' m', Tree H d' r' m' → d = d' → r = r' → m = m' := by
    intro d r m h
    induction h with
    | chunk c _ => intro d' r' m' h' e1 e2; cases h' with
      | chunk c' _ => rw [hc e2]
      | node => omega
    | node _ _ i1 i2 => intro d' r' m' h' e1 e2; cases h' with
      | chunk c' _ => omega
      | node a b => rw [i1 _ _ _ a (by omega) (hn _ _ _ _ e2).1, i2 _ _ _ b (by omega) (hn _ _ _ _ e2).2]
  have op : ∀ n m m', Opens H n m → Opens H n m' → m = m' := by
    rintro n m m' ⟨d, r, _, t, rfl⟩ ⟨d', r', _, t', e⟩
    exact tr _ _ _ t _ _ _ t' (hl _ _ _ _ e).1 (hl _ _ _ _ e).2
  induction hs with
  | @close x hx =>
    intro m hm w hw
    rw [op _ _ _ hm (opensL H [x] (by simp))] at hw
    have : w = x := by simpa using Multiset.mem_of_mem_filter hw
    exact this ▸ hx
  | one _ g ih =>
    intro m hm w hw
    obtain ⟨ml, mr, my, d, md, a, b, c, _, e⟩ := g
    rw [op _ _ _ b (opensL H [] (by simp)), op _ _ _ c hm] at e
    have : w ∈ m + md := by simp [hw]
    rw [e] at this
    exact ih _ a w (by simpa using this)
  | two _ _ g i1 i2 =>
    intro m hm w hw
    obtain ⟨ml, mr, my, d, md, a, b, c, _, e⟩ := g
    rw [op _ _ _ c hm] at e
    have : w ∈ m + md := by simp [hw]
    rw [e, Multiset.mem_add] at this
    exact this.elim (i1 _ a w) (i2 _ b w)

def Hinj : Hs ℕ := ⟨Encodable.encode, Nat.pair, Nat.pair⟩
/-- Mutant: Wanted without the meeting premise. -/
theorem mutant_no_meeting : ¬ ∀ (W : Type) [Zero W] (H : Hs W) (P : W → Prop) (n : W) (m : Multiset W),
    (∃ x, P x) → Opens H n m → Stamp H P n := by
  intro hm
  have o := opensL Hinj [4] (by simp)
  have := binding Hinj (· = 1) Encodable.encode_injective (fun _ _ _ _ => Nat.pair_eq_pair.mp)
    (fun _ _ _ _ => Nat.pair_eq_pair.mp) (hm ℕ Hinj (· = 1) _ _ ⟨1, rfl⟩ o) _ o 4 (by simp)
  omega

/-- One planted meeting, all else injective. -/
def Hone : Hs ℕ := ⟨fun c => Encodable.encode
  (if c = [4, 5, 6] ++ List.replicate 13 0 then [1, 2, 3] ++ List.replicate 13 0 else c), Nat.pair, Nat.pair⟩
theorem hone_meet : hch Hone [1, 2, 3] = hch Hone [4, 5, 6] := by simp [hch, Hone]
/-- Toy: word 4 cannot be closed, yet the list [4] is stamped after one meeting. -/
theorem toy_wanted : Stamp Hone (· ≤ 3) (L Hone [4]) :=
  wanted ℕ Hone (· ≤ 3) _ _ ⟨1, by norm_num⟩ (opensL Hone [4] (by simp)) (fun w hw => by
    have : w = 4 := by simpa using hw
    subst this
    exact ⟨1, 2, 3, 5, 6, by norm_num, by norm_num, by norm_num, hone_meet⟩)

/-- Toy and mutant: one round, η = 1/8; the gap is exactly 2Rη = 1/4, so Rη fails. -/
theorem toy_lift : let K := fun (_ y : Bool) => if y then (5 / 8 : ℝ) else 3 / 8
    let K' := fun (_ y : Bool) => if y then (3 / 8 : ℝ) else 5 / 8
    (∀ s, (∑ y, |K s y - 1 / 2|) / 2 ≤ 1 / 8 ∧ (∑ y, |K' s y - 1 / 2|) / 2 ≤ 1 / 8) ∧
    |run (fun _ y => y) ⊥ (· = true) K 1 true - run (fun _ y => y) ⊥ (· = true) K' 1 true| = 2 * 1 * (1 / 8) ∧
    run (fun _ y => y) ⊥ ⊥ K 1 true = 0 ∧ run (fun _ y => y) ⊥ ⊥ K' 1 true = 0 := by
  intro K K'
  refine ⟨fun s => ?_, ?_, ?_, ?_⟩
  · simp [K, K']; norm_num [abs_of_nonneg, abs_of_neg]
  · simp [run, K, K']; norm_num [abs_of_nonneg]
  · simp [run]
  · simp [run]
end SearchSampler
