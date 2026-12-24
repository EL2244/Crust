import NoAdvice.Hint.Labels
import NoAdvice.Objects.Notions

/-! # Longer labels

The labels of our puzzles are short, because each of their bits uses up samples. Use each label as a key of the weak
pseudorandom function, publish its evaluation points, and take its values as the new label. The label that is not
selected was a uniform key, so its values look uniform. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Unif

/-- The new selected labels. -/
def longLabels {R I A : Type} {κ π : ℕ} (φ : R × (I → F2) → I → V κ) (f : V κ → V π → F2)
    (y : (R × (I → F2 → A → V π)) × (I → F2)) (v : I) (t : A) : F2 := f (φ (y.1.1, y.2) v) (y.1.2 v (y.2 v) t)

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {R I A Ω : α → Type} [∀ a, Coded (R a)] [∀ a, Coded (I a)]
  [∀ a, Fintype (I a)] [∀ a, Coded (A a)] [∀ a, Finite (A a)] [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)]
  [∀ a, Nonempty (Ω a)] {κ π : α → ℕ} {φ : ∀ a, R a × (I a → F2) → I a → V (κ a)} {draw : ∀ a, Ω a → R a × (I a → F2)}
  {v₀ : ∀ a, I a} {f : ∀ a, V (κ a) → V (π a) → F2}

theorem SecureFunction.fewer_points {A' : α → Type} [∀ a, Coded (A' a)] [∀ a, Finite (A' a)] (h : SecureFunction e A f)
    (hA : Listed e A) (hA' : Listed e A') (le : ∀ a, Nat.card (A' a) ≤ Nat.card (A a)) : SecureFunction e A' f := by
  obtain ⟨Ξ, _, _, _, P, hΞ, hP, shift, secure⟩ := h
  obtain ⟨j, hj⟩ := hA'.exists_embedding hA le
  have := hj.unlam
  exact ⟨Ξ, inferInstance, inferInstance, inferInstance, fun a ξ k i => P a ξ k (j a i), hΞ, by ptime,
    fun a ξ => .pi fun i => (IsShift.apply (j a i)).comp (shift a ξ),
    (secure.map fun a y => (fun i => y.1 (j a i), fun i => y.2 (j a i))).congr (fun _ => rfl) fun a =>
      (law_comp_snd (fun _ : Ξ a × V (κ a) => law_restrict (Ω := F2) (j a).injective) _).symm⟩

/-- **A hard bit stays hard** if every label is used as a key of the weak pseudorandom function, and replaced by its
values. -/
theorem hardOnAverage_longLabels
    (hard : Unpredictable e (fun a => puzzle (φ a) (draw a)) fun a ω => (draw a ω.1).2 (v₀ a))
    (secure : SecureFunction e A f) (hI : Listed e I) (hA : Listed e A) (hκ : PTime e κ) (hv : PTime e v₀)
    (hΩ : Coins e Ω) (hφ : PTime (ext e fun a => R a × (I a → F2)) fun p => φ p.1 p.2)
    (hdraw : PTime (ext e Ω) fun p => draw p.1 p.2)
    (hf : PTime (ext (ext e fun a => V (κ a)) fun p => V (π p.1)) fun q => f q.1.1 q.1.2 q.2) :
    HardOnAverage e (fun a => longLabels (A := A a) (φ a) (f a)) v₀ := by
  obtain ⟨Ξ, _, _, _, P, hΞ, hP, -, secure⟩ := secure
  -- The sampler draws the points of the selected keys, and fresh keys with their points for the other labels.
  refine ⟨fun a => (Ω a × (I a → Ξ a)) × (I a → Ξ a × V (κ a)), inferInstance, inferInstance, inferInstance,
    fun a ω => (((draw a ω.1.1).1,
      fun v b => if b = (draw a ω.1.1).2 v then P a (ω.1.2 v) (φ a (draw a ω.1.1) v) else P a (ω.2 v).1 (ω.2 v).2),
      (draw a ω.1.1).2), by ptime, by ptime, ?_⟩
  let shown (t : F2) (a) (ω : Ω a × (I a → Ξ a)) (y : I a → (A a → V (π a)) × (A a → F2)) :=
    ((((draw a ω.1).1, fun v (b : F2) => if b = (draw a ω.1).2 v then P a (ω.2 v) (φ a (draw a ω.1) v) else (y v).1),
      fun v (b : F2) => if b = (draw a ω.1).2 v then fun i =>
        f a (φ a (draw a ω.1) v) (P a (ω.2 v) (φ a (draw a ω.1) v) i) else (y v).2), (draw a ω.1).2 (v₀ a) + t)
  have others := Secure.pi (ι := I) (fun a _ (p : Ξ a × V (κ a)) => (P a p.1 p.2, fun i => f a p.2 (P a p.1 p.2 i)))
    (fun a _ (p : (Ξ a × V (κ a)) × (A a → F2)) => (P a p.1.1 p.1.2, p.2)) secure.weaken
  have swap (t) := others.step (shown t) (by ptime) (by simp only [shown]; ptime)
  have reduce := Secure.step hard fun a (ξ : I a → F2 → Ξ a) y =>
    (((y.1.1, fun v b => P a (ξ v b) (y.1.2 v b)), fun v b i => f a (y.1.2 v b) (P a (ξ v b) (y.1.2 v b) i)), y.2)
  have real (t a) : (law fun p : (Ω a × (I a → Ξ a)) × (I a → Ξ a × V (κ a)) =>
      shown t a p.1 fun v => (P a (p.2 v).1 (p.2 v).2, fun i => f a (p.2 v).2 (P a (p.2 v).1 (p.2 v).2 i))) =
      law fun p : (I a → F2 → Ξ a) × Ω a × (I a → V (κ a)) =>
        ((((draw a p.2.1).1, fun v b => P a (p.1 v b) ((puzzle (φ a) (draw a) p.2).2 v b)),
          fun v b i => f a ((puzzle (φ a) (draw a) p.2).2 v b) (P a (p.1 v b) ((puzzle (φ a) (draw a) p.2).2 v b) i)),
          (draw a p.2.1).2 (v₀ a) + t) := by
    let σ : Ω a × ((I a → Ξ a) × (I a → Ξ a)) × (I a → V (κ a)) ≃ (Ω a × (I a → Ξ a)) × (I a → Ξ a × V (κ a)) :=
      ⟨fun ω => ((ω.1, ω.2.1.1), fun v => (ω.2.1.2 v, φ a (draw a ω.1) v + ω.2.2 v)),
        fun ω => (ω.1.1, (ω.1.2, fun v => (ω.2 v).1), fun v => -φ a (draw a ω.1.1) v + (ω.2 v).2),
        fun _ => by simp only [neg_add_cancel_left], fun _ => by simp only [add_neg_cancel_left]⟩
    refine (law_equiv σ _).symm.trans (Eq.trans (law_prod_congr fun ω => ?_) (law_left_comm _).symm)
    refine Eq.trans (law_congr fun p => ?_) (law_comp_fst (fun _ => law_sorted (X := Ξ a) (draw a ω).2) _)
    refine Prod.ext (Prod.ext (Prod.ext rfl (funext₂ fun v b => ?_)) (funext₂ fun v b => ?_)) rfl <;>
      by_cases h : b = (draw a ω).2 v <;> simp [shown, σ, puzzle, labels_eq_ite, h]
  have ideal (t a) : (law fun p : ((Ω a × (I a → Ξ a)) × (I a → Ξ a × V (κ a))) × (I a → F2 → A a → F2) =>
      shown t a p.1.1 fun v => (P a (p.1.2 v).1 (p.1.2 v).2, p.2 v ((draw a p.1.1.1).2 v + 1))) =
      law fun p : (Ω a × (I a → Ξ a)) × (I a → (Ξ a × V (κ a)) × (A a → F2)) =>
        shown t a p.1 fun v => (P a (p.2 v).1.1 (p.2 v).1.2, (p.2 v).2) :=
    (law_equiv (Equiv.prodAssoc ..).symm _).symm.trans (law_prod_congr fun ω => law_comp (law_pi_pair_unif fun v =>
      law_pair_unif (law_id (Ω := Ξ a × V (κ a))) fun _ => law_apply (K := fun _ : F2 => A a → F2)
        ((draw a ω.1).2 v + 1)) fun y => shown t a ω fun v => (P a (y v).1.1 (y v).1.2, (y v).2))
  have first := real 0
  simp only [add_zero] at first
  have other : ∀ b c : F2, ¬b = c → c + 1 = b := by decide
  refine (((swap 0).symm.trans (reduce.congr first (real 1))).trans (swap 1)).congr
    (fun a => Eq.trans (law_congr fun p => ?_) (ideal 0 a)) fun a => Eq.trans (law_congr fun p => ?_) (ideal 1 a) <;>
  · refine Prod.ext (Prod.ext rfl (funext₂ fun v b => ?_)) (by simp [shown])
    by_cases h : b = (draw a p.1.1.1).2 v
    · funext i
      simp [shown, plant₂, longLabels, h]
    · simp [shown, plant₂, h, other _ _ h]

end NoAdvice
