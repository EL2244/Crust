import ThresholdCircuits.Formulas.Basic
import Shared.Probability.Basic
import Shared.Probability.Part

/-!
# A formula is a branching program

A formula of size `s` and degree `m` becomes a weighted branching program with `m` layers of `s` states. Each transition
reads one cell. The cells over which the formula sums become `s` further cells, with uniformly random contents.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

/-- Two groups of random cells can be averaged one after the other. -/
theorem ex_unif_sum {I J A : Type} [Finite I] [Finite J] [Finite A] [Nonempty A] (φ : (I ⊕ J → A) → ℝ) :
    (unif (I ⊕ J → A)).ex φ = (unif (I → A)).ex fun x => (unif (J → A)).ex fun y => φ (Sum.elim x y) :=
  (ex_unif_equiv (Equiv.sumArrowEquivProdArrow I J A).symm φ).symm.trans (ex_unif_pair _)

variable {κ κ' Q Q' : Type} [Fintype Q] [Fintype Q'] {B m m' : ℕ} {f g : (κ → ℕ) → ℤ}

/-- `g` is a combination of the functions `ψ q`, in which each weight depends on one cell and is at most `B`. -/
def IsStep (B : ℕ) (ψ : Q → (κ → ℕ) → ℤ) (g : (κ → ℕ) → ℤ) : Prop :=
  ∃ (cell : Q → κ) (w : Q → ℕ → ℤ), (∀ q a, |w q a| ≤ B) ∧ ∀ z, g z = ∑ q, w q (z (cell q)) * ψ q z

variable (Q) in
/-- A program with the states `Q` computes `f` in `m` steps. Here `φ t q` is its value from the state `q` with `t` steps
to go. -/
def Branching (B m : ℕ) (f : (κ → ℕ) → ℤ) : Prop :=
  ∃ φ : ℕ → Q → (κ → ℕ) → ℤ, (∀ q z, φ 0 q z = 1) ∧ (∀ t < m, ∀ q, IsStep B (φ t) (φ (t + 1) q)) ∧ ∃ q, φ m q = f

theorem IsStep.add {ψ : Q → _} {ψ' : Q' → _} (hf : IsStep B ψ f) (hg : IsStep B ψ' g) :
    IsStep B (Sum.elim ψ ψ') fun z => f z + g z := by
  obtain ⟨c, w, hw, e⟩ := hf
  obtain ⟨c', w', hw', e'⟩ := hg
  exact ⟨Sum.elim c c', Sum.elim w w', Sum.forall.2 ⟨hw, hw'⟩, fun z => by simp [e, e']⟩

theorem IsStep.zero [Nonempty κ] (ψ : Q → (κ → ℕ) → ℤ) : IsStep B ψ fun _ => 0 :=
  ⟨fun _ => Classical.arbitrary κ, 0, by simp, by simp⟩

namespace Branching

theorem congr (h : Branching Q B m f) (e : ∀ z, g z = f z) : Branching Q B m g := (funext e : g = f) ▸ h

/-- A single step reads one cell. -/
theorem read [Nonempty Q] (i : κ) (w : ℕ → ℤ) (hw : ∀ a, |w a| ≤ B) : Branching Q B 1 fun z : κ → ℕ => w (z i) := by
  classical
  let q₀ := Classical.arbitrary Q
  refine ⟨fun t _ z => if t = 0 then 1 else w (z i), by simp, fun t ht _ => ?_, q₀, by simp⟩
  obtain rfl : t = 0 := by omega
  exact ⟨fun _ => i, fun q a => if q = q₀ then w a else 0, fun q a => by dsimp only; split_ifs <;> simp [hw], by simp⟩

theorem rename (h : Branching Q B m f) (ρ : κ → κ') : Branching Q B m fun z : κ' → ℕ => f (z ∘ ρ) := by
  obtain ⟨φ, zero, step, q, rfl⟩ := h
  refine ⟨fun t q z => φ t q (z ∘ ρ), fun _ _ => zero _ _, fun t ht q => ?_, q, rfl⟩
  obtain ⟨c, w, hw, e⟩ := step t ht q
  exact ⟨ρ ∘ c, w, hw, fun z => e _⟩

/-- A program can use more states. -/
theorem embed (h : Branching Q B m f) (le : Fintype.card Q ≤ Fintype.card Q') : Branching Q' B m f := by
  classical
  obtain ⟨φ, zero, step, q, rfl⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  have : Nonempty Q := ⟨q⟩
  obtain ⟨r, hr⟩ : ∃ r : Q' → Q, ∀ q, r (e q) = q := e.injective.hasLeftInverse
  refine ⟨fun t q => φ t (r q), fun _ => zero _, fun t ht q => ?_, e q, by simp [hr]⟩
  obtain ⟨c, w, hw, h⟩ := step t ht (r q)
  refine ⟨fun q => c (r q), fun q a => if q ∈ Set.range e then w (r q) a else 0,
    fun q a => by dsimp only; split_ifs <;> simp [hw], fun z => (h z).trans ?_⟩
  exact Fintype.sum_of_injective e e.injective _ _ (fun q hq => by simp only [ite_eq_right hq, zero_mul]) (by simp [hr])

/-- For a product, run one program after the other. -/
theorem mul (hf : Branching Q B m f) (hg : Branching Q B m' g) : Branching Q B (m + m') fun z => f z * g z := by
  obtain ⟨φ, zero, step, q, rfl⟩ := hf
  obtain ⟨ψ, zero', step', q', rfl⟩ := hg
  refine ⟨fun t => if t < m' then ψ t else fun q z => φ (t - m') q z * ψ m' q' z, fun q z => ?_, fun t ht q => ?_,
    q, by simp⟩
  · obtain rfl | pos := m'.eq_zero_or_pos <;> simp [*]
  dsimp only
  obtain lt | rfl | gt := lt_trichotomy (t + 1) m'
  · rw [ite_eq_left lt, ite_eq_left (by omega)]; exact step' t (by omega) q
  · simpa [zero] using step' t t.lt_succ_self q'
  · obtain ⟨c, w, hw, e⟩ := step (t - m') (by omega) q
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show t + 1 - m' = t - m' + 1 by omega]
    exact ⟨c, w, hw, fun z => by simp only [e, sum_mul, mul_assoc]⟩

/-- For a sum, put the two programs side by side. -/
theorem add [Nonempty κ] (hf : Branching Q B m f) (hg : Branching Q' B m g) (pos : 0 < m) :
    Branching (Q ⊕ Q') B m fun z => f z + g z := by
  obtain ⟨φ, zero, step, q, rfl⟩ := hf
  obtain ⟨ψ, zero', step', q', rfl⟩ := hg
  refine ⟨fun t => if t < m then Sum.elim (φ t) (ψ t) else fun _ z => φ m q z + ψ m q' z, by simp [pos, zero, zero'],
    fun t ht p => ?_, .inl q, by simp⟩
  simp only [ite_eq_left ht]
  split_ifs with lt
  · rcases p with p | p
    · simpa using (step t ht p).add (.zero (ψ t))
    · simpa using (IsStep.zero (φ t)).add (step' t ht p)
  · obtain rfl : m = t + 1 := by omega
    exact (step t ht q).add (step' t ht q')

/-- With more states, the weights can be `0` and `±1`. -/
theorem unit_weights (h : Branching Q B m f) (pos : 0 < B) : Branching (Q × Fin B) 1 m f := by
  obtain ⟨φ, zero, step, q, rfl⟩ := h
  refine ⟨fun t q => φ t q.1, fun _ => zero _, fun t ht q => ?_, (q, ⟨0, pos⟩), rfl⟩
  obtain ⟨c, w, hw, e⟩ := step t ht q.1
  have unary (x : ℤ) (B : ℕ) :
      ∑ i ∈ range B, (if i < x then 1 else if x < -i then -1 else 0 : ℤ) = max (-B : ℤ) (min x B) := by
    induction B with
    | zero => simp
    | succ B ih => rw [sum_range_succ, ih]; split_ifs <;> omega
  refine ⟨fun p => c p.1, fun p a => if (p.2 : ℕ) < w p.1 a then 1 else if w p.1 a < -(p.2 : ℕ) then -1 else 0,
    fun q a => by dsimp only; split_ifs <;> simp, fun z => (e z).trans ?_⟩
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  have := abs_le.1 (hw p (z (c p)))
  have h := unary (w p (z (c p))) B
  rw [Finset.sum_range] at h
  simp only [← sum_mul, h]
  congr 1
  omega

end Branching

variable {ι A J J' : Type} [Fintype A] [Nonempty A] [Fintype J] [Fintype J'] (num : A ≃ Fin B)

variable (J Q) in
/-- `f` is the expected value of a program that also reads the random cells `J`. -/
def Averaged (m : ℕ) (f : (ι → ℕ) → ℤ) : Prop :=
  ∃ F : (ι ⊕ J → ℕ) → ℤ, Branching Q B m F ∧
    ∀ x, (f x : ℝ) = (unif (J → A)).ex fun z => F (Sum.elim x fun j => num (z j))

variable {num}

/-- A program can ignore further random cells. -/
theorem Averaged.embed {f : (ι → ℕ) → ℤ} (h : Averaged Q J num m f) (le : Fintype.card J ≤ Fintype.card J') :
    Averaged Q J' num m f := by
  obtain ⟨F, hF, eF⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  refine ⟨_, hF.rename (Sum.map id e), fun x => ?_⟩
  rw [eF, ← ex_unif_comp (law_restrict e.injective)]
  simp only [Sum.elim_comp_map]
  rfl

/-- **The normal form of a formula.** -/
theorem IsFormula.averaged {s : ℕ} {f : (ι → ℕ) → ℤ} (h : IsFormula s m f) (num : A ≃ Fin B) (hB : s ≤ B) :
    ∀ (Q J : Type) [Fintype Q] [Fintype J] [Nonempty Q] [Nonempty J], s ≤ Fintype.card Q → s ≤ Fintype.card J →
      Averaged Q J num m f := by
  have fin {ι s m} {f : (ι → ℕ) → ℤ} (h : IsFormula s m f) : Nonempty (Fin s) := ⟨⟨0, h.one_le.1⟩⟩
  induction h with intro Q J _ _ _ _ hQ hJ
  | const c =>
    exact ⟨_, .read (.inr (Classical.arbitrary J)) (fun _ => c) fun _ => by rw [Int.abs_eq_natAbs]; omega, by simp⟩
  | test i a =>
    exact ⟨_, .read (.inl i) (fun b => if b = a then 1 else 0) fun _ => by split_ifs <;> simp; omega,
      fun _ => (Law.ex_const _ _).symm⟩
  | @add ι s s' m f g hf hg ihf ihg =>
    have := fin hf
    have := fin hg
    obtain ⟨F, hF, eF⟩ := ihf (by omega) (Fin s) J (by simp) (by omega)
    obtain ⟨G, hG, eG⟩ := ihg (by omega) (Fin s') J (by simp) (by omega)
    exact ⟨_, (hF.add hG hf.one_le.2).embed (by simpa), by simp [eF, eG, Law.ex_add]⟩
  | @mul ι s s' m m' f g hf hg ihf ihg =>
    have := fin hf
    have := fin hg
    obtain ⟨F, hF, eF⟩ := ihf (by omega) Q (Fin s) (by omega) (by simp)
    obtain ⟨G, hG, eG⟩ := ihg (by omega) Q (Fin s') (by omega) (by simp)
    refine Averaged.embed (J := Fin s ⊕ Fin s')
      ⟨_, (hF.rename (Sum.map id .inl)).mul (hG.rename (Sum.map id .inr)), fun x => ?_⟩ (by simpa)
    simp only [ex_unif_sum, Sum.elim_comp_map, Int.cast_mul, eF, eG]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, id, Law.ex_const_mul, Law.ex_mul_const]
  | @sum ι s m f n hf ih =>
    have := fin hf
    obtain ⟨F, hF, eF⟩ := ih (by omega) Q (Fin s) (by omega) (by simp)
    obtain rfl | pos := n.eq_zero_or_pos
    · exact ⟨_, (hF.rename fun _ => .inr (Classical.arbitrary J)).mul
        (.read (.inr (Classical.arbitrary J)) (fun _ => 0) (by simp)), by simp⟩
    -- The new cell becomes a random cell, and one more step makes up for its probability.
    have body := hF.rename (κ' := ι ⊕ Unit ⊕ Fin s) (Sum.elim (·.elim (.inr (.inl ())) .inl) (.inr ∘ .inr))
    refine Averaged.embed (J := Unit ⊕ Fin s) ⟨_, body.mul (.read (.inr (.inl ())) (fun a => if a < n then B else 0)
      fun _ => by split_ifs <;> simp), fun x => ?_⟩ (by simp; omega)
    have hB' : (B : ℝ) ≠ 0 := by norm_cast; omega
    calc _ = ∑ a ∈ range B, if a < n then (f fun o => o.elim a x : ℝ) else 0 := by
          rw [← sum_filter, Int.cast_sum]; congr 1; ext; simp; omega
      _ = (unif (Unit → A)).ex fun a =>
            (f fun o => o.elim (num (a ())) x : ℝ) * if num (a ()) < n then (B : ℝ) else 0 := by
          rw [← ex_unif_equiv (Equiv.funUnique Unit A).symm, ex_unif, Finset.sum_range, ← num.sum_comp, sum_div,
            Fintype.card_congr num]
          exact sum_congr rfl fun a _ => by by_cases h : num a < n <;> simp [h, hB']
      _ = _ := by
          rw [ex_unif_sum]
          refine Law.ex_congr _ fun a => ?_
          rw [eF, ← Law.ex_mul_const]
          refine Law.ex_congr _ fun z => ?_
          push_cast
          congr 3
          funext i
          rcases i with (_ | _) | _ <;> rfl
  | @mono ι s s' m m' f hf hs hm ih =>
    obtain ⟨F, hF, eF⟩ := ih (by omega) Q J (by omega) (by omega)
    refine ⟨F, ?_, eF⟩
    induction m', hm using Nat.le_induction with
    | base => exact hF
    | succ k _ ih =>
      have := hf.one_le
      exact (ih.mul (.read (.inr (Classical.arbitrary J)) (fun _ => 1) fun _ => by simp; omega)).congr (by simp)

end ThresholdCircuits
