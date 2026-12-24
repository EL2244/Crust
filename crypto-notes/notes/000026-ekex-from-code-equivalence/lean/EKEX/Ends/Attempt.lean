import EKEX.Ends.Posing
import EKEX.Ends.Listener
import EKEX.Ends.Tools
import EKEX.Geometry.Typical
import EKEX.Geometry.Minors

/-! # One attempt to find a short parity check

Shuffle the code and hope that one of its eligible parity checks now has its odd entries on the coordinates `J` and `K`. Shorten at
`J`, guess the entries on `K`, pose a commitment to the listener, and complete its answer to a parity check. -/

noncomputable section
namespace EKEX.Ends
open Geometry Finset LinearCode Classical
variable {p : ℕ} [Modulus p] {J K U : Type} [Coordinates J] [Coordinates K] [Coordinates U]

/-- The part of a vector that the listener is to find. -/
def unmarked (z : K ⊕ U → ZMod p) : K ⊕ U → ZMod p := Sum.elim 0 (z ∘ Sum.inr)

/-- What the solver is looking for, and how. -/
structure Search (p : ℕ) (J K U : Type) where
  /-- The parity checks that are in position. -/
  InPlace : (J ⊕ (K ⊕ U) → ZMod p) → Prop
  /-- The guess of the entries on `K`. -/
  marks : Law (K → ZMod p)
  /-- How many dimensions are dropped and added before the last. -/
  (d t : ℕ)

/-- The posed code and syndrome, the guessed entries, and the listener's answer. -/
abbrev Exchange (p : ℕ) [Modulus p] (K U : Type) : Type := (Code p (K ⊕ U) × (K ⊕ U → ZMod p)) × (K → ZMod p) × (K ⊕ U → ZMod p)

/-- All guesses are right for `z`, and the listener has heard it. -/
def Hits (z : K ⊕ U → ZMod p) (o : Exchange p K U) : Prop :=
  Posed z o.1 ∧ o.2.1 = z ∘ Sum.inl ∧ ∃ c : ZMod p, c ≠ 0 ∧ o.2.2 = c • unmarked z

/-- The parity check of `Y` that the answer suggests, if it has to be scaled by `c`. -/
def candidate (Y : Code p (J ⊕ (K ⊕ U))) (o : Exchange p K U) (c : ZMod p) : J ⊕ (K ⊕ U) → ZMod p :=
  Sum.elim (0 : J → ZMod p) (c • o.2.2 + Sum.elim o.2.1 0) - correction Y (univ.disjSum ∅) (Sum.elim 0 (c • o.2.2 + Sum.elim o.2.1 0))

variable {Y : Code p (J ⊕ (K ⊕ U))} {z z' : J ⊕ (K ⊕ U) → ZMod p} {o : Exchange p K U}

theorem eq_of_unmarked (ind : Independent (Fintype.card J + Fintype.card K) Y) (m : z ∈ Y.dual) (m' : z' ∈ Y.dual)
    (same : ∀ i, z (.inr (.inr i)) = z' (.inr (.inr i))) : z = z' :=
  sub_eq_zero.1 (detects_iff.1 (ind (univ.disjSum (univ.disjSum ∅)) (by simp)) _
    (mem_space.2 <| by rintro (j | k | i) n; exacts [by simp at n, by simp at n, sub_eq_zero.2 (same i)]) (sub_mem m m'))

theorem Hits.candidate (hit : Hits (z ∘ Sum.inr) o) (ind : Independent (Fintype.card J + Fintype.card K) Y) (m : z ∈ Y.dual) :
    ∃ c, candidate Y o c = z := by
  obtain ⟨-, marks, c, n, heard⟩ := hit
  have e : c⁻¹ • o.2.2 + Sum.elim o.2.1 0 = z ∘ Sum.inr := by
    rw [heard, inv_smul_smul₀ n, marks]; ext (k | i) <;> simp [unmarked]
  refine ⟨c⁻¹, eq_of_unmarked ind
    (sub_correction_mem (y := Sum.elim (0 : J → ZMod p) (z ∘ Sum.inr) - z) ?_ (by rwa [e, sub_sub_cancel])) m fun i => ?_⟩
  · rw [mem_space]; rintro (j | i) k; exacts [by simp at k, sub_self _]
  · rw [Ends.candidate, e, Pi.sub_apply, mem_space.1 correction_mem_space _ (by simp), sub_zero]; rfl

namespace Search
variable (S : Search p J K U) (Λ : Commitment p (K ⊕ U) → Law (K ⊕ U → ZMod p))

/-- A check in position has an opening from `ν` as its unmarked part, and its marked entries are guessed with probability `κ`. -/
structure Fits (ν : Law (K ⊕ U → ZMod p)) (κ : ℝ) : Prop where
  opens : ∀ z, S.InPlace z → unmarked (z ∘ Sum.inr) ∈ ν.support
  guessed : ∀ z, S.InPlace z → κ ≤ S.marks.mass ((z ∘ Sum.inr) ∘ Sum.inl)
  pos : 0 < κ
  rigid : ∀ e ∈ ν.support, ∀ c : ZMod p, c • e ∈ ν.support → c = 1 ∨ c = -1

def ask (X : Code p (K ⊕ U)) : Law (Exchange p K U) :=
  ((pose S.d S.t X).prod S.marks).bind fun x => (Λ (commit x.1.1 (x.1.2 - Sum.elim x.2 0))).map fun w => (x.1, x.2, w)

/-- The first candidate that is in position and is `Wanted`, back in the order of the original code. -/
def outcome (X : Code p (J ⊕ (K ⊕ U))) (Wanted : (J ⊕ (K ⊕ U) → ZMod p) → Prop) (π : Equiv.Perm (J ⊕ (K ⊕ U))) (o : Exchange p K U) :
    Option (J ⊕ (K ⊕ U) → ZMod p) :=
  pick (fun c => S.InPlace (candidate (X.restrict π) o c) ∧ Wanted (candidate (X.restrict π) o c ∘ π.symm))
    (fun c => some (candidate (X.restrict π) o c ∘ π.symm)) none

def attempt (X : Code p (J ⊕ (K ⊕ U))) (Wanted : (J ⊕ (K ⊕ U) → ZMod p) → Prop) : Law (Option (J ⊕ (K ⊕ U) → ZMod p)) :=
  (unif (Equiv.Perm _)).bind fun π => (S.ask Λ (shortened (X.restrict π))).map (S.outcome X Wanted π)

/-- The probability that a shuffle puts `z` in position. -/
def share (z : J ⊕ (K ⊕ U) → ZMod p) : ℝ := (unif (Equiv.Perm (J ⊕ (K ⊕ U)))).pr fun π => S.InPlace (z ∘ π)

/-- The probability of a hit, given that `z` is in position. -/
def chance (X : Code p (J ⊕ (K ⊕ U))) (z : J ⊕ (K ⊕ U) → ZMod p) : ℝ :=
  ((unif (Equiv.Perm (J ⊕ (K ⊕ U)))).cond fun π => S.InPlace (z ∘ π)).ex fun π =>
    (S.ask Λ (shortened (X.restrict π))).pr (Hits ((z ∘ π) ∘ Sum.inr))

variable {S Λ} {ν : Law (K ⊕ U → ZMod p)} {κ : ℝ} {X : Code p (J ⊕ (K ⊕ U))} {Wanted : (J ⊕ (K ⊕ U) → ZMod p) → Prop}
  {π : Equiv.Perm (J ⊕ (K ⊕ U))}

theorem outcome_sound (e : S.outcome X Wanted π o = some z) : S.InPlace (z ∘ π) ∧ Wanted z := by
  rcases pick_spec (fun c => S.InPlace (candidate (X.restrict π) o c) ∧ Wanted (candidate (X.restrict π) o c ∘ π.symm))
    (fun c => some (candidate (X.restrict π) o c ∘ π.symm)) none with ⟨c, k, l⟩ | ⟨-, l⟩
  · obtain rfl := Option.some.inj (l.symm.trans e)
    exact ⟨by simpa [Function.comp_def] using k.1, k.2⟩
  · cases l.symm.trans e

theorem pr_attempt_le {Z : Finset (J ⊕ (K ⊕ U) → ZMod p)} (all : ∀ z (π : Equiv.Perm _), S.InPlace (z ∘ π) → Wanted z → z ∈ Z) :
    (S.attempt Λ X Wanted).pr (· ≠ none) ≤ ∑ z ∈ Z, S.share z := by
  refine le_trans ?_ (Law.pr_exists_mem_le ..)
  rw [attempt, Law.pr_bind, Law.pr_eq]
  refine Law.ex_mono _ fun π => ?_
  split
  · exact Law.pr_le_one ..
  · next n =>
    refine ((Law.pr_map ..).trans (Law.pr_eq_zero _ fun o k => n ?_)).le
    obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 k
    exact ⟨z, all z π (outcome_sound e).1 (outcome_sound e).2, (outcome_sound e).1⟩

/-- One exchange hits at most one parity check. The syndrome tells `z` from `-z`. -/
theorem Fits.hits_unique (F : S.Fits ν κ) (ind : Independent (Fintype.card J + Fintype.card K) Y) (m : z ∈ Y.dual) (m' : z' ∈ Y.dual)
    (placed : S.InPlace z) (placed' : S.InPlace z') (hit : Hits (z ∘ Sum.inr) o) (hit' : Hits (z' ∘ Sum.inr) o) : z' = z := by
  obtain ⟨posed, -, c, -, e⟩ := hit
  obtain ⟨posed', -, c', n, e'⟩ := hit'
  have same : unmarked (z' ∘ Sum.inr) = (c'⁻¹ * c) • unmarked (z ∘ Sum.inr) := by rw [mul_smul, ← e, e', inv_smul_smul₀ n]
  have all : z' = (c'⁻¹ * c) • z := eq_of_unmarked ind m' (Submodule.smul_mem _ _ m) fun i => congrFun same (.inr i)
  rcases F.rigid _ (F.opens z placed) _ (same ▸ F.opens z' placed') with k | k <;> rw [k] at all
  · rwa [one_smul] at all
  refine absurd ((Submodule.smul_mem_iff _ (two_ne_zero (α := ZMod p))).1 ?_) posed.2
  convert sub_mem posed'.1 posed.1 using 1
  ext i; simp [all]; ring

omit [Coordinates J] [Coordinates K] [Coordinates U] in
theorem _root_.EKEX.Ends.comp_mem_dual {I : Type} [Fintype I] {X : Code p I} {z : I → ZMod p} (π : Equiv.Perm I) :
    z ∘ π ∈ (X.restrict π).dual ↔ z ∈ X.dual := by
  rw [← Isom.ofPerm_smul_code, ← Isom.ofPerm_smul, ← smul_dual, Geometry.smul_mem_smul]

omit [Coordinates J] [Coordinates K] [Coordinates U] in
theorem _root_.EKEX.Geometry.Independent.restrict {I : Type} [Fintype I] {X : Code p I} {w : ℕ} (ind : Independent w X) (π : Equiv.Perm I) :
    Independent w (X.restrict π) := fun B le => detects_iff.2 fun y on m => by
  have e : y = (y ∘ π.symm) ∘ π := by ext; simp
  rw [e, detects_iff.1 (ind (B.image π) (card_image_le.trans le)) (y ∘ π.symm)
    (mem_space.2 fun i n => mem_space.1 on _ fun k => n (mem_image.2 ⟨_, k, by simp⟩)) ((comp_mem_dual π).1 (e ▸ m))]; rfl

/-- So the chances of the wanted parity checks add up. -/
theorem Fits.le_pr_attempt (F : S.Fits ν κ) (ind : Independent (Fintype.card J + Fintype.card K) X) {Z : Finset (J ⊕ (K ⊕ U) → ZMod p)}
    (wanted : ∀ z ∈ Z, z ∈ X.dual ∧ Wanted z) : ∑ z ∈ Z, S.share z * S.chance Λ X z ≤ (S.attempt Λ X Wanted).pr (· ≠ none) := by
  simp only [share, chance, Law.pr_mul_ex_cond, ← Law.ex_sum, attempt, Law.pr_bind, Law.pr_map]
  refine Law.ex_mono _ fun π => ?_
  have check (z) (m : z ∈ Z) := (comp_mem_dual π).2 (wanted z m).1
  rw [← sum_filter, ← Law.ex_card_filter, Law.pr_eq]
  refine Law.ex_mono _ fun o => ?_
  split
  · refine Nat.cast_le_one.2 (card_le_one.2 fun z m z' m' => ?_)
    simp only [mem_filter] at m m'
    exact π.surjective.injective_comp_right (F.hits_unique (ind.restrict π) (check z' m'.1.1) (check z m.1.1) m'.1.2 m.1.2 m'.2 m.2)
  · next n =>
    refine (Nat.cast_eq_zero.2 (card_eq_zero.2 (filter_eq_empty_iff.2 fun z m hit => n ?_))).le
    obtain ⟨m, placed⟩ := mem_filter.1 m
    obtain ⟨c, e⟩ := hit.candidate (ind.restrict π) (check z m)
    rcases pick_spec (fun c => S.InPlace (candidate (X.restrict π) o c) ∧ Wanted (candidate (X.restrict π) o c ∘ π.symm))
      (fun c => some (candidate (X.restrict π) o c ∘ π.symm)) none with ⟨_, -, l⟩ | ⟨l, -⟩
    · exact l.trans_ne (Option.some_ne_none _)
    · exact (l c (by rw [e]; exact ⟨placed, by simpa [Function.comp_def] using (wanted z m).2⟩)).elim

end Search

end EKEX.Ends
