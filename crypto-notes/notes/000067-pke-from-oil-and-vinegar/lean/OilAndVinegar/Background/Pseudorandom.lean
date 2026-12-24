import OilAndVinegar.Background.FieldCoins
import OilAndVinegar.Background.Uniform

/-!
# Reductions between ensembles

`μ ≋ ν` says that circuits of polynomial size cannot tell two ensembles apart. A reduction is shown to take polynomial
time by the tactic `polytime`. Its side conditions `Listed`, `Bounded` and `PSpace` say that a type can be listed in
polynomial time, that its elements are short, and that their bits can be read and written.
-/

noncomputable section
namespace OilAndVinegar
open Complexity Cryptography Filter Shared

variable {X Y A : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Bits (Y n)] {μ ν : ∀ n, Law (X n)} {μ' : ∀ n, Law (Y n)}

/-- The library's `Indistinguishable` for circuits of polynomial size, as a relation that can be chained with `calc`. -/
abbrev Alike (μ ν : ∀ n, Law (X n)) : Prop := Indistinguishable μ ν

@[inherit_doc] scoped infix:50 " ≋ " => Alike

instance : @Trans (∀ n, Law (X n)) _ _ Alike Alike Alike := ⟨Indistinguishable.trans⟩

theorem polyBounded_card {I : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Coded (I n)] (h : Listed enc I) :
    PolyBounded fun n => Fintype.card (I n) :=
  polyBounded_of_pbound (PTime.fintypeCard h).pbound

/-! ## Reductions that run in polynomial time -/

section Efficient
variable [∀ n, Coded (X n)] [∀ n, Coded (Idx (X n))] [∀ n, Coded (Y n)] [∀ n, Coded (Idx (Y n))] [∀ n, Coded (A n)]

/-- An algorithm has circuits of one polynomial size, whatever advice is wired in. -/
theorem exists_circuit_bound (f : ∀ n, X n → A n → Y n)
    (fast : PTime (ext enc fun n => X n × A n) fun p => f p.1 p.2.1 p.2.2) (hA : Bounded enc A := by polytime)
    (hX : PSpace enc X := by polytime) (hY : PSpace enc Y := by polytime) :
    ∃ size, PolyBounded size ∧ ∀ n a, HasCirc (f n · a) (size n) := by
  obtain ⟨size, small, circuit⟩ := PTime.hasCirc (e := ext enc A) (X := fun p => X p.1) (Y := fun p => Y p.1)
    (f := fun p x => f p.1 x p.2) (by ptime) (hX.pull _ ptree_ext) (hY.pull _ ptree_ext)
  obtain ⟨bound, h_bound, le⟩ := small.exists_forall_le hA
  exact ⟨bound, polyBounded_of_pbound h_bound, fun n a => (circuit ⟨n, a⟩).mono (le ⟨n, a⟩)⟩

/-- A reduction keeps two ensembles indistinguishable. Its coins need not be easy to draw, since attackers are
circuits. -/
theorem reduction (h : μ ≋ ν) (coins : ∀ n, Law (A n)) (f : ∀ n, X n → A n → Y n)
    (fast : PTime (ext enc fun n => X n × A n) fun p => f p.1 p.2.1 p.2.2) (hA : Bounded enc A := by polytime)
    (hX : PSpace enc X := by polytime) (hY : PSpace enc Y := by polytime) :
    (fun n => (μ n).bind fun x => (coins n).map (f n x)) ≋ fun n => (ν n).bind fun x => (coins n).map (f n x) :=
  let ⟨size, small, circuit⟩ := exists_circuit_bound f fast hA hX hY
  h.bind_map coins fun a => ⟨size, small, fun n => circuit n (a n)⟩

end Efficient

/-! ## Pseudorandom ensembles -/

namespace LooksRandom
variable [∀ n, Finite (X n)] [∀ n, Nonempty (X n)] [∀ n, Finite (Y n)] [∀ n, Nonempty (Y n)]

theorem of_eq (h : ∀ n, μ n = unif (X n)) : LooksRandom μ := Indistinguishable.of_eq h

theorem congr (h : LooksRandom μ) (eq : ∀ n, ν n = μ n) : LooksRandom ν := (funext eq : ν = μ) ▸ h

theorem prod (h : LooksRandom μ) (h' : LooksRandom μ') : LooksRandom fun n => (μ n).prod (μ' n) :=
  (Indistinguishable.prod h h').trans (.of_eq fun _ => unif_prod_unif)

/-- Parts of a pseudorandom string may be rearranged or dropped. `IsProj` says that `f` needs wires only. -/
theorem rewire (h : LooksRandom μ) (f : ∀ n, X n → Y n) (wires : ∀ n, IsProj (f n))
    (uniform : ∀ n, law (f n) = unif (Y n)) : LooksRandom fun n => (μ n).map (f n) :=
  (Indistinguishable.map h (.of_isProj wires)).trans (.of_eq uniform)

/-- A reduction that sends uniform strings to uniform strings sends pseudorandom strings to pseudorandom strings. -/
theorem reduction [∀ n, Coded (X n)] [∀ n, Coded (Idx (X n))] [∀ n, Coded (Y n)] [∀ n, Coded (Idx (Y n))]
    [∀ n, Coded (A n)] (h : LooksRandom μ) (coins : ∀ n, Law (A n)) (f : ∀ n, X n → A n → Y n)
    (fast : PTime (ext enc fun n => X n × A n) fun p => f p.1 p.2.1 p.2.2)
    (real : ∀ n, ((μ n).bind fun x => (coins n).map (f n x)) = μ' n)
    (ideal : ∀ n, ((unif (X n)).bind fun x => (coins n).map (f n x)) = unif (Y n)) (hA : Bounded enc A := by polytime)
    (hX : PSpace enc X := by polytime) (hY : PSpace enc Y := by polytime) : LooksRandom μ' := by
  simpa only [LooksRandom, real, ideal] using OilAndVinegar.reduction h coins f fast hA hX hY

end LooksRandom
end OilAndVinegar
