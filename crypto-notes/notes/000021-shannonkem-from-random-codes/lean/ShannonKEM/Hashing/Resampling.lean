import ShannonKEM.Hashing.Dependence
import Shared.Probability.Basic
/-!
# The streams of a random hash function are uniform and independent

The values for one use can be drawn after all the others. Bits that are read at different places are
jointly uniform.
-/
noncomputable section
namespace ShannonKEM.KEM.Params
open Function
variable {P : Params} {use other : ℕ} {G H : P.Hash} {ι κ A B Ω : Type}

/-- The hash function `H`, with the values of `G` for one use. -/
def withUse (use : ℕ) (G H : P.Hash) : P.Hash := fun q => if useOf q = use then G q else H q

theorem agree_withUse_self (use : ℕ) (G H : P.Hash) : Agree use (withUse use G H) G :=
  fun _ hq => ite_eq_left hq

theorem agree_withUse (other use : ℕ) (G H : P.Hash) (h : other ≠ use := by decide) :
    Agree other (withUse use G H) H := fun _ hq => ite_eq_right (hq ▸ h)

theorem ex_withUse (use : ℕ) (φ : P.Hash → ℝ) :
    (unif P.Hash).ex φ = (unif P.Hash).ex fun H => (unif P.Hash).ex fun G => φ (withUse use G H) := by
  have := congrArg (·.ex φ)
    (Law.pi_resample (fun _ : Bits P.HashInput => unif (Bits (Fin 1088))) (useOf · = use))
  rw [← unif_pi] at this
  exact this.symm

/-- The bits of a random table at different places are jointly uniform. -/
theorem law_read [Finite ι] [Finite A] [Finite B] {place : ι → A × B} (inj : Injective place) :
    law (fun (H : A → Bits B) i => H (place i).1 (place i).2) = unif (Bits ι) :=
  law_of_surjective (Ω := A → Bits B)
    { toFun := fun H i => H (place i).1 (place i).2, map_zero' := rfl, map_add' := fun _ _ => rfl }
    fun x => ⟨fun a b => extend place x 0 (a, b), funext fun i => inj.extend_apply x 0 i⟩

theorem law_curried [Finite ι] [Finite κ] [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A]
    {X : Ω → κ × ι → A} (h : law X = unif _) : law (fun ω k i => X ω (k, i)) = unif (κ → ι → A) :=
  (law_comp h fun f k i => f (k, i)).trans <| law_bijective
    ⟨fun _ _ e => funext fun p => congrFun (congrFun e p.1) p.2, fun f => ⟨fun p => f p.1 p.2, rfl⟩⟩

/-- Bits from different streams, or from different positions of one stream, are jointly uniform. -/
theorem law_streams [Finite ι] (hu : use < 256) (seed : ι → Seed) (link : ι → Bits (Fin 256))
    (x : ι → P.Point) (position : ι → ℕ) (small : ∀ i, position i < 2 ^ 56)
    (inj : ∀ i j, seed i = seed j → link i = link j → x i = x j → position i = position j → i = j) :
    law (fun (H : P.Hash) i => stream H use (seed i) (link i) (x i) (position i)) = unif (Bits ι) := by
  let place (i : ι) : Bits P.HashInput × Fin 1088 :=
    (hashInput use (position i / 1088) (seed i) (link i) (x i),
      ⟨position i % 1088, Nat.mod_lt _ (by decide)⟩)
  have different : Injective place := fun i j h => by
    obtain ⟨block, a, b, c⟩ := (hashInput_inj hu (by have := small i; omega)
      (by have := small j; omega)).1 (congrArg Prod.fst h)
    have bit : position i % 1088 = position j % 1088 := congrArg (·.2.1) h
    exact inj i j a b c (by omega)
  exact (law_congr fun H => funext fun i => bitAt_of_lt _ _).trans (law_read different)

theorem law_stream [Finite ι] (hu : use < 256) (seed link) (x : P.Point) {position : ι → ℕ}
    (small : ∀ i, position i < 2 ^ 56) (inj : Injective position) :
    law (fun (H : P.Hash) i => stream H use seed link x (position i)) = unif (Bits ι) :=
  law_streams hu _ _ _ position small fun _ _ _ _ _ h => inj h

end ShannonKEM.KEM.Params
