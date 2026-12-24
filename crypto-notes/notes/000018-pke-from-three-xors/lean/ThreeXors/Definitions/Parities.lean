import ThreeXors.Definitions

/-! # Parities and noise

Three short definitions that the other files of this folder share. -/

/-- The XOR of n bits. -/
def ThreeXors.sum (n : Nat) (g : Fin n → Fin 2) : Fin 2 := Fin.foldl n (fun s j => s + g j) 0
/-- The AND of n bits. -/
def ThreeXors.prod (n : Nat) (g : Fin n → Fin 2) : Fin 2 := Fin.foldl n (fun s j => s * g j) 1

/-- For a uniform coin and a ≤ b, a noise bit that is 1 with probability a/b. -/
def NoisyParity.flip {b : Nat} (a : Nat) (coin : Fin b) : Fin 2 := if coin.val < a then 1 else 0
