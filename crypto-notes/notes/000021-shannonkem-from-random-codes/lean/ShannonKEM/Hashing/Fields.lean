import ShannonKEM.Definitions.KEM
/-!
# The fields of a hash input
-/
namespace ShannonKEM.KEM.Params
open Sum
variable {P : Params}

/-- The first byte of a hash input. -/
def useOf (q : Bits P.HashInput) : ℕ := toNumber (bitAt fun i : Fin 64 => q (inl (inl (inl i)))) 8

/-- The number of the block that it asks for. -/
def blockOf (q : Bits P.HashInput) : ℕ :=
  toNumber (fun i => bitAt (fun i : Fin 64 => q (inl (inl (inl i)))) (8 + i)) 56

/-- Its seed, or in the final hash its pre-key. -/
def seedOf (q : Bits P.HashInput) : Seed := fun i => q (inl (inl (inr i)))

def linkOf (q : Bits P.HashInput) : Bits (Fin 256) := fun i => q (inl (inr i))

def pointOf (q : Bits P.HashInput) : P.Point := fun i => q (inr i)

end ShannonKEM.KEM.Params
