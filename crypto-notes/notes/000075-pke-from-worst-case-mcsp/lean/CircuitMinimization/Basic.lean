import Foundations.Bits.Strings
import Foundations.Math.Growth
import Foundations.Prob.Hiding

/-! # The working vocabulary

The proofs that stand on Three XORs use its model, from Foundations. There F2 is the field of bits and V n the space of strings
of n bits. HasCirc f s says that a map between any two types made of bits has a circuit with s gates, and IsShift f that each of its
output bits depends on at most one input bit. A random variable is a function X of uniform coins, law X is its distribution, and
μ ≈[s, ε] ν says that circuits of size s tell μ from ν with advantage at most ε. -/

noncomputable section
namespace CircuitMinimization
open Pke

/-- A finite set of equally likely outcomes. A function of the coins need not be efficient. -/
structure Coins : Type 1 where
  of ::
  carrier : Type
  [finite : Finite carrier]
  [nonempty : Nonempty carrier]

instance : CoeSort Coins Type := ⟨Coins.carrier⟩
attribute [instance] Coins.finite Coins.nonempty

/-- The random string Y is pseudorandom at level L given X: circuits of size 2^L that see X tell Y from a uniform string with
advantage at most 2^-L. -/
def PseudorandomGiven {Ω α β : Type} [Finite Ω] [Nonempty Ω] [Bits α] [Bits β] [Finite β] [Nonempty β]
    (L : ℕ) (X : Ω → α) (Y : Ω → β) : Prop :=
  (law fun ω => (X ω, Y ω)) ≈[2 ^ L, 1 / 2 ^ L] law fun p : Ω × β => (X p.1, p.2)

/-- The outputs stay pseudorandom if we keep only some of them and show, in place of X, a string whose bits are cheap to compute
from X. That string may be very long, because a distinguisher reads few of its bits. -/
theorem PseudorandomGiven.weaken {Ω α α' A A' : Type} [Finite Ω] [Nonempty Ω] [Bits α] [Bits α'] [Fintype A] [Fintype A']
    {L L' t : ℕ} {X : Ω → α} {Y : Ω → A → F2} (h : PseudorandomGiven L X Y) {view : α → α'} (cheap : LocalCirc view t)
    {keep : A' → A} (distinct : Function.Injective keep) (room : 2 ^ L' + (2 * 2 ^ L' + 1) * t ≤ 2 ^ L) :
    PseudorandomGiven L' (fun ω => view (X ω)) fun ω a => Y ω (keep a) := by
  have shown := Indist.map_local h (f := fun p : α × (A → F2) => (view p.1, fun a => p.2 (keep a)))
    ((cheap.comp_proj IsProj.id.fst).prodMk (IsProj.localCirc (by fun_prop))) room
  have kept : (law fun p : Ω × (A → F2) => (view (X p.1), fun a => p.2 (keep a))) =
      law fun p : Ω × (A' → F2) => (view (X p.1), p.2) :=
    law_comp_snd (fun _ : Ω => law_restrict (Ω := F2) distinct) fun p => (view (X p.1), p.2)
  simp only [law_map] at shown
  rw [kept] at shown
  exact shown.mono le_rfl (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Nat.le_add_right _ _).trans room))

end CircuitMinimization
