import Foundations.Prob.Indist

/-! # One group of uniform masks hides a bit

Flipping all the masks of a group flips the bit of the seed and keeps the published differences. This takes the place of
the paper's packed secret sharing. -/

noncomputable section
namespace ManyRounds.Hiding
open Pke Finset Function Classical

variable {Q K G I : Type} [Fintype G] (first : I)

/-- A mask is named by a question, a bit of its seed, a group, and a number within the group. -/
def differences (masks : Q × K × G × I → F2) (m : Q × K × G × I) : F2 := masks m + masks (m.1, m.2.1, m.2.2.1, first)

def seeds (masks : Q × K × G × I → F2) (e : Q) (k : K) : F2 := ∑ g, masks (e, k, g, first)

/-- The given masks, with new values y for the fresh ones. -/
def refresh {M : Type} {fresh : M → Prop} (masks : M → F2) (y : {m // fresh m} → F2) : M → F2 :=
  extend Subtype.val y masks

theorem seeds_are_uniform [Finite Q] [Finite K] [Finite I] {fresh : Q × K × G × I → Prop} (yes : Q → Prop)
    [DecidablePred yes] (enough : ∀ e, ¬yes e → ∀ k, ∃ g, ∀ i, fresh (e, k, g, i)) (masks : Q × K × G × I → F2) :
    (law fun y : {m // fresh m} → F2 => (differences first (refresh masks y), seeds first (refresh masks y))) =
      law fun p : ({m // fresh m} → F2) × (Q → K → F2) =>
        (differences first (refresh masks p.1), fun e => if yes e then seeds first (refresh masks p.1) e else p.2 e) := by
  choose group isFresh using enough
  let flip (d : Q → K → F2) (m : Q × K × G × I) : F2 :=
    if no : ¬yes m.1 then if m.2.2.1 = group m.1 no m.2.1 then d m.1 m.2.1 else 0 else 0
  have flipped (d : Q → K → F2) (y : {m // fresh m} → F2) (m : Q × K × G × I) :
      refresh masks (y + fun m => flip d m.1) m = refresh masks y m + flip d m := by
    by_cases h : fresh m
    · simp only [refresh, extend_val_apply h, Pi.add_apply]
    · obtain ⟨e, k, g, i⟩ := m
      have (no : ¬yes e) : g ≠ group e no k := fun same => h (same ▸ isFresh e no k i)
      by_cases no : yes e <;> simp [refresh, extend_val_apply' h, flip, no, this]
  conv =>
    lhs
    rw [← law_fst (Ξ := Q → K → F2), ← law_comp_fst fun d => law_add_right fun m : {m // fresh m} => flip d m.1]
  conv => rhs; rw [← law_comp_snd fun y : {m // fresh m} → F2 => law_add_left (seeds first (refresh masks y))]
  refine law_congr fun ⟨y, d⟩ => Prod.ext (funext fun m => ?_) (funext fun e => funext fun k => ?_)
  · simp only [differences, flipped]
    exact (by decide : ∀ a b c : F2, a + c + (b + c) = a + b) _ _ (flip d m)
  · simp only [seeds, flipped, sum_add_distrib]
    by_cases no : yes e
    · simp [flip, no, seeds]
    · rw [sum_eq_single (f := fun g => flip d (e, k, g, first)) (group e no k) (fun g _ ne => by simp [flip, ne]) (by simp)]
      simp [flip, no, seeds]

/-- The same for masks whose fresh part y is close to uniform given some z that determines the others. An observer F sees
z as well. -/
theorem seeds_are_close [Finite Q] [Finite K] [Finite I] {fresh : Q × K × G × I → Prop} (yes : Q → Prop)
    [DecidablePred yes] (enough : ∀ e, ¬yes e → ∀ k, ∃ g, ∀ i, fresh (e, k, g, i)) {Ω Z α : Type} [Finite Ω] [Nonempty Ω]
    [Finite Z] [Nonempty Z] {z : Ω → Z} {y : Ω → {m // fresh m} → F2} {δ : ℝ}
    (close : Close δ (law fun ω => (z ω, y ω)) (unif _)) {masks : Ω → Q × K × G × I → F2} {others : Z → Q × K × G × I → F2}
    (split : ∀ ω, masks ω = refresh (others (z ω)) (y ω)) (F : Z → (Q × K × G × I → F2) × (Q → K → F2) → α) :
    Close (δ + δ) (law fun ω => F (z ω) (differences first (masks ω), seeds first (masks ω)))
      (law fun p : Ω × (Q → K → F2) =>
        F (z p.1) (differences first (masks p.1), fun e => if yes e then seeds first (masks p.1) e else p.2 e)) := by
  let real (a : Z × ({m // fresh m} → F2)) :=
    F a.1 (differences first (refresh (others a.1) a.2), seeds first (refresh (others a.1) a.2))
  let ideal (a : Z × ({m // fresh m} → F2)) (o : Q → K → F2) := F a.1 (differences first (refresh (others a.1) a.2),
    fun e => if yes e then seeds first (refresh (others a.1) a.2) e else o e)
  have equal : law real = (unif _).bind fun o => law (ideal · o) := by
    refine Eq.trans ?_ ((law_equiv (Equiv.prodAssoc Z _ _).symm _).trans (law_prod' fun p => ideal p.1 p.2))
    exact law_prod_congr fun a => law_comp_congr (seeds_are_uniform first yes enough (others a)) (F a)
  simp only [split]
  refine (close.map real).trans ?_
  rw [unif_map, equal, law_prod']
  exact Close.bind _ fun o => (close.map (ideal · o)).symm

end ManyRounds.Hiding
