import SecretSBoxes.Cipher.Middle
import SecretSBoxes.Cipher.TwoSums

/-!
# A sample is an example of a function of two sums (Proposition 9.8)

Solve equation (4.1) for the first word of the column. The diagonal and the rest of the column are uniform, so each middle
S-box turns a sample into a random example of a secret function of these `2 K - 1` words.

Blocks have `K = n + 2` columns here.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Cipher
open Complexity
variable {n w M : ℕ}

/-- A key together with its mixing, which is secret too. -/
structure FullKey (n w : ℕ) where
  mixing : Mixing (n + 2) w
  key : Key (n + 2) w
  admissible : Admissible mixing

/-- The cipher under a full key. -/
def FullKey.cipher (κ : FullKey n w) : Block (n + 2) w → Block (n + 2) w := encrypt κ.mixing κ.key

/-- A middle S-box is named by the column `k` that it writes to and its row `i`. It reads diagonal `k + i`. -/
abbrev MiddleBox (n : ℕ) : Type := Fin (n + 2) × Fin (n + 2)

/-- The words of a point, apart from the first of each sum: `K - 1` on the diagonal, and `K - 2` in the column. -/
abbrev Others (n : ℕ) : Type := Fin (n + 1) ⊕ Fin n

/-- The point of a diagonal `a` and a column `b` has all their words but `b 0`. -/
def point (a b : Column (n + 2) w) : Point (Others n) w :=
  (fun s => if s then Fin.tail b 0 else a 0, Sum.elim (Fin.tail a) (Fin.tail (Fin.tail b)))

theorem point_isProj {X : Type} [Bits X] {a b : X → Column (n + 2) w} (diagonal : IsProj a) (column : IsProj b) :
    IsProj fun x => point (a x) (b x) :=
  .prodMk (.pi fun _ => .ite _ ((IsProj.apply 0).comp column.tail) ((IsProj.apply 0).comp diagonal))
    (.sumElim diagonal.tail column.tail.tail)

/-- A point and the missing word are the same thing as a diagonal and a column. -/
def pointEquiv : Column (n + 2) w × Column (n + 2) w ≃ Point (Others n) w × Word w where
  toFun z := (point z.1 z.2, z.2 0)
  invFun z := (Fin.cons (z.1.1 false) (z.1.2 ∘ .inl), Fin.cons z.2 (Fin.cons (z.1.1 true) (z.1.2 ∘ .inr)))
  left_inv z := by simp [point]
  right_inv z := Prod.ext (Prod.ext (funext fun s => by cases s <;> simp [point]) (by simp [point])) (by simp)

namespace FullKey
variable (κ : FullKey n w) (l : MiddleBox n)

/-- The permutations `A` of equation (4.1), on the diagonal. -/
def before : Fin (n + 2) → SBox w := (κ.admissible 0 (l.1 + l.2)).1.summand (fun j => κ.key 0 (l.1 + l.2 + j) j) l.2

/-- The permutations `B` of equation (4.1), on the column. -/
def after : Fin (n + 2) → SBox w := (κ.admissible 1 l.1).2.summand (fun j => (κ.key 2 l.1 j).symm) l.2

/-- Equation (4.1), solved for the first word of the column. -/
def link : TwoSums (Sum.isRight : Others n → Bool) w where
  first s := if s then κ.after l 1 else κ.before l 0
  other := Sum.elim (fun j => κ.before l j.succ) fun j => κ.after l j.succ.succ
  outer z := (κ.after l 0).symm (κ.key 1 (l.1 + l.2) l.2 (z false) - z true)
  sensitive z z' s same equal := by
    replace equal := (κ.after l 0).symm.injective equal
    cases s
    · rw [show z true = z' true from same, sub_left_inj] at equal
      exact Equiv.injective _ equal
    · rwa [show z false = z' false from same, sub_right_inj] at equal

theorem link_iff (a b : Column (n + 2) w) : (κ.link l).eval (point a b) = b 0 ↔
    κ.key 1 (l.1 + l.2) l.2 (middleInputs κ.mixing κ.key (l.1 + l.2) a l.2) = middleOutputs κ.mixing κ.key l.1 b l.2 := by
  have diagonal : (κ.link l).sums (point a b) false = ∑ j, κ.before l j (a j) := by
    rw [Fin.sum_univ_succ]
    simp [TwoSums.sums, link, point, Fintype.sum_sum_type, Fin.tail]
  have column : κ.after l 0 (b 0) + (κ.link l).sums (point a b) true = ∑ j, κ.after l j (b j) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [TwoSums.sums, link, point, Fintype.sum_sum_type, Fin.tail]
  refine (Equiv.symm_apply_eq (κ.after l 0)).trans (sub_eq_iff_eq_add.trans (Eq.congr (congrArg _ ?_) ?_))
  · exact diagonal.trans ((κ.admissible 0 _).1.layer_eq_sum _ a l.2).symm
  · exact column.trans ((κ.admissible 1 _).2.layer_eq_sum _ b l.2).symm

end FullKey

/-- A sample, as the middle S-box `l` sees it. -/
def asExample (l : MiddleBox n) (sample : Block (n + 2) w × Block (n + 2) w) : Point (Others n) w × Word w :=
  pointEquiv (shiftRows sample.1 (l.1 + l.2), sample.2 l.1)

theorem diagonal_isProj {K : ℕ} (k : Fin K) : IsProj fun x : Block K w => shiftRows x k := by
  unfold shiftRows
  fun_prop

theorem asExample_isProj (l : MiddleBox n) : IsProj (asExample (w := w) l) :=
  have column := (IsProj.apply l.1).comp (IsProj.id (α := Block (n + 2) w × Block (n + 2) w)).snd
  (point_isProj ((diagonal_isProj (l.1 + l.2)).comp IsProj.id.fst) column).prodMk ((IsProj.apply 0).comp column)

/-- **A sample is a random example** of the function of each middle S-box. -/
theorem sample_as_example (κ : FullKey n w) (l : MiddleBox n) :
    (law fun x => (x, κ.cipher x)).map (asExample l) = law fun p => (p, (κ.link l).eval p) := by
  have value (x) : (κ.link l).eval (asExample l (x, κ.cipher x)).1 = (asExample l (x, κ.cipher x)).2 :=
    (κ.link_iff l _ _).2 (middle_link κ.mixing κ.key x l.1 l.2)
  have mass (p) : (law fun x => (asExample l (x, κ.cipher x)).1).mass p = N w / N w ^ (n + 2) / N w ^ (n + 2) := by
    obtain ⟨⟨a, b⟩, spelled⟩ := pointEquiv.surjective (p, (κ.link l).eval p)
    obtain ⟨same_point, same_value⟩ := Prod.mk.inj spelled
    have linked := (κ.link_iff l a b).1 ((congrArg _ same_point).trans same_value.symm)
    refine Eq.trans (Law.pr_congr (unif _) fun x => ?_) (pr_diagonal_and_column κ.mixing κ.key l.1 l.2 linked)
    rw [← Prod.mk.injEq, ← pointEquiv.injective.eq_iff, spelled]
    exact ⟨fun same => Prod.ext same ((value x).symm.trans (congrArg _ same)), congrArg Prod.fst⟩
  rw [← law_comp (Law.eq_unif_of_mass_eq fun p p' => (mass p).trans (mass p').symm), law_map]
  exact law_congr fun x => Prod.ext rfl (value x).symm

theorem samples_as_examples (κ : FullKey n w) (l : MiddleBox n) (M : ℕ) :
    ((samples κ.cipher M).map fun data i => asExample l (data i)) = samples (κ.link l).eval M := by
  rw [samples_eq_iid, samples_eq_iid, ← Law.pi_map _ fun _ => asExample l, sample_as_example]

end SecretSBoxes.Cipher
