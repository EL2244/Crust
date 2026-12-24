import QuantumSponge.Circuit.Cheap
import QuantumSponge.Circuit.Family
import QuantumSponge.Hashing.SpongeScheme

/-! # The parameters of one call of the simulator -/

noncomputable section
namespace QuantumSponge.Circuit
variable [Family]

/-- Sponges that share a permutation. A block of a smaller rate is a block of `r` bits that ends in zeros. -/
structure Sponges : Type where
  (r c : ℕ)
  pos : 0 < r
  iv : Word (r + c)
  pad : Message → List (Word r)
  compliant : SpongeCompliant pad
  rate : Member → ℕ
  rate_mem : ∀ g, 0 < rate g ∧ rate g ≤ r
  d : Member → ℕ∞

/-- The padding rule of the member `g`. -/
abbrev Sponges.padOf (s : Sponges) (g : Member) (M : List Bit) : List (Word s.r) := s.pad (Family.message.symm (g, M))

abbrev Sponges.scheme (s : Sponges) :
    Scheme (Equiv.Perm (Word (s.r + s.c))) (Bool × Word (s.r + s.c)) (Word s.r) (Word (s.r + s.c)) (Word s.c) Message (s.r + s.c) :=
  .sponge le_rfl s.iv (.permutation _) (fun _ _ _ => rfl) s.compliant (fun m => s.rate (Family.message m).1) (fun _ => s.rate_mem _)
    fun m => s.d (Family.message m).1

/-- Also the number `t` of earlier calls, and the size `σ` of circuits that undo the padding on all paths that can occur. -/
structure Parameters : Type extends Sponges where
  (t σ : ℕ)
  unpads : ∀ g, Unpads (toSponges.padOf g) (t + 2) σ

/-- After the call the tree has at most `t + 1` vertices and its root. One more row is used in writing out a path. -/
@[reducible] instance : Scale Parameters where
  rows p := p.t + 3
  width p := p.r + p.c
  rows_pos _ := Nat.succ_pos _
  width_pos p := Nat.add_pos_left p.pos _
  extra p := p.σ

@[reducible] instance : Lengths Parameters := ⟨fun p => p.d⟩

theorem narrow_state : Narrow fun p : Parameters => p.r + p.c := Soft.refl

theorem narrow_outer : Narrow fun p : Parameters => p.r := narrow_of_le fun _ => Nat.le_add_right _ _

theorem narrow_inner : Narrow fun p : Parameters => p.c := narrow_of_le fun _ => Nat.le_add_left _ _

theorem affordable_path : Affordable fun p : Parameters => (p.t + 2) * p.r :=
  affordable_memory.mono fun _ => Nat.mul_le_mul (Nat.le_succ _) (Nat.le_add_right _ _)

end QuantumSponge.Circuit
