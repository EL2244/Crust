import ThreeXors.Paper.StatementsInFull
import Shared.Cryptography.Indist

/-! # What the translation uses about attackers

The statements and the proof present the same data with its bits in different orders. This makes no difference to
circuits, classical or quantum. -/

namespace ThreeXors.Paper
open Complexity Cryptography
variable {X Y : Type} [Complexity.Bits X] [Complexity.Bits Y]

/-- f drops some bits of its argument and reorders the others. -/
def Selects (f : X → Y) : Prop := ∃ source : Idx Y → Idx X, source.Injective ∧ ∀ x i, bit i (f x) = bit (source i) x

theorem Selects.isProj {f : X → Y} : Selects f → IsProj f
  | ⟨source, _, copies⟩, i => .inl ⟨source i, funext fun x => (copies x i).symm⟩

/-- If no bit is dropped, then the inverse is a projection too. -/
theorem Selects.isProj_inverse {f : X → Y} {g : Y → X} (h : Selects f) (le : len X ≤ len Y) (inverse : ∀ y, f (g y) = y) :
    IsProj g := by
  obtain ⟨source, distinct, copies⟩ := h
  refine (distinct.bijective_of_nat_card_le le).2.forall.2 fun i => .inl ⟨i, funext fun y => ?_⟩
  rw [← copies, inverse]

/-- A projection that takes every value has no constant bit, and no bit twice. -/
theorem selects_of_surjective [AddCommGroup Y] [LinearBits Y] {f : X → Y} (proj : IsProj f) (onto : f.Surjective) : Selects f := by
  classical
  have any (y : Idx Y → F2) : ∃ x, ∀ i, bit i (f x) = y i := (LinearBits.surj.comp onto y).imp fun _ => congrFun
  have copy (i : Idx Y) : ∃ j, ∀ x, bit i (f x) = bit j x := by
    rcases proj i with ⟨j, same⟩ | ⟨c, constant⟩
    · exact ⟨j, congrFun same.symm⟩
    · obtain ⟨x, other⟩ := any fun _ => c + 1
      simpa using (congrFun constant x).trans (other i)
  choose source copies using copy
  refine ⟨source, fun i j same => ?_, fun x i => copies i x⟩
  obtain ⟨x, only⟩ := any fun k => if k = j then 1 else 0
  have : bit i (f x) = bit j (f x) := by rw [copies, copies, same]
  simpa [only] using this

/-- Indistinguishability against V passes to smaller attackers, and to a selection of the bits. -/
def Attackers.IsNatural (V : Attackers) : Prop :=
  ∀ {X Y : Type} [Complexity.Bits X] [Complexity.Bits Y] {μ ν : Law X} {f : X → Y} {S S' : ℕ} {ε : ℝ},
    V.Indist μ ν S ε → Selects f → S' ≤ S → V.Indist (μ.map f) (ν.map f) S' ε

theorem circuits_isNatural : circuits.IsNatural := fun h selects le D hD => h _ ((hD.comp_proj selects.isProj).mono le)

/-! ## Changing the public index of a generator -/

variable {V : Attackers} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {p n m S S' : ℕ} {ε : ℝ}
  {F : X → Str n → Str m}

theorem pseudorandom_iff_of_uniform {π : X → Y} (uniform : law π = unif Y) {F' : Y → Str n → Str m}
    (same : ∀ w, F' (π w) = F w) : V.Pseudorandom F' S ε ↔
      V.Indist (law fun q : X × Str n => (π q.1, F q.1 q.2)) (law fun q : X × Str m => (π q.1, q.2)) S ε := by
  have pair (a : ℕ) : (law fun q : X × Str a => (π q.1, q.2)) = unif _ := by
    rw [← unif_prod_unif, ← uniform, law, ← unif_prod_unif]
    rfl
  rw [Attackers.Pseudorandom, ← pair m, ← law_comp (pair n)]
  simp only [same]

/-- A generator stays pseudorandom if its public index is replaced by a uniform string of some of its bits. -/
theorem Attackers.Pseudorandom.reindex (h : V.Pseudorandom F S ε) (natural : V.IsNatural) {π : X → Str p}
    (proj : IsProj π) (uniform : law π = unif _) {F' : Str p → Str n → Str m} (same : ∀ w, F' (π w) = F w)
    (le : S' ≤ S) : V.Pseudorandom F' S' ε := by
  have onto : π.Surjective := fun y => mem_support_law.1 (uniform ▸ mem_support_unif y)
  exact (pseudorandom_iff_of_uniform uniform same).2 <| natural (f := Prod.map π id) h
    (selects_of_surjective ((proj.comp IsProj.id.fst).prodMk IsProj.id.snd) (onto.prodMap Function.surjective_id)) le

end ThreeXors.Paper
