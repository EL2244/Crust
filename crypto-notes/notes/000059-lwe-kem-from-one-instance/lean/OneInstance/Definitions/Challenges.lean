import OneInstance.Definitions.Scheme

/-!
# Experiments with many ciphertexts (Section 7)

Only the statement of Lemma 7.2 needs these definitions.
-/

noncomputable section
namespace OneInstance.Parameters
open Complexity Cryptography Matrix

variable (P : Parameters) {J : ℕ} {O : Type}

/-- The matrix `Â`, which is `Aᵀ` with the rows `y i` appended. -/
def keyMatrix (key : P.PublicKey) : P.TestMatrix := fromRows key.1ᵀ (of key.2)

/-- A challenge consists of the `ℓB` vectors that mask one message. -/
abbrev Challenge := Fin ℓB → P.TestVector

/-- `J` honest challenges: the syndromes under `Â` of independent outputs of Sample. -/
def challenges (J : ℕ) (Â : P.TestMatrix) : Law (Fin J → P.Challenge) := ((P.sample.map (syndrome Â)).iid _).iid _

/-- An experiment is anything, attacker included, that is done with `Â` and `J` challenges. Its outcome lies in `O`. -/
abbrev Experiment (J : ℕ) (O : Type) := P.TestMatrix → (Fin J → P.Challenge) → Law O

/-- The outcome for the given public key and honest challenges. -/
def withKey (X : P.Experiment J O) (key : P.PublicKey) : Law O :=
  (P.challenges J (P.keyMatrix key)).bind (X (P.keyMatrix key))

/-- The outcome for the given `Â`, if the challenge `c` is `v` and the others are honest. -/
def withChallenge (X : P.Experiment J O) (c : Fin J) (Â : P.TestMatrix) (v : P.Challenge) : Law O :=
  (P.challenges J Â).bind fun honest => X Â (Function.update honest c v)

/-- The outcome when everything is honest. -/
def real (X : P.Experiment J O) : Law O := P.scheme.gen.bind fun keys => P.withKey X keys.1

/-- The outcome when the key and the challenge `c` are uniform. -/
def uniformAt (X : P.Experiment J O) (c : Fin J) : Law O :=
  (unif P.TestMatrix).bind fun Â => (unif P.Challenge).bind (P.withChallenge X c Â)

/-- A list of vectors with `y` at the position `i`, uniform vectors before it, and syndromes under `C` after it. -/
def insertAt {k : ℕ} (i : Fin k) (C : P.TestMatrix) (y : P.TestVector) : Law (Fin k → P.TestVector) :=
  Law.pi fun j => if j < i then unif _ else if j = i then .pure y else P.sample.map (syndrome C)

open Classical

/-- The test that inserts its input as the vector `y i` of the public key, and accepts if the event `F` occurs. It uses the
first `n` rows only. -/
def keyTest (X : P.Experiment J O) (F : O → Prop) (i : Fin P.ℓA) : P.Test := fun (C, y) =>
  (P.insertAt i C y).bind fun v => (P.withKey X (C.toRows₁, fun j => v j ∘ .inl)).map fun o => decide (F o)

/-- The test that inserts its input as the syndrome `j` of the challenge `c`, and accepts if the event `F` occurs. -/
def challengeTest (X : P.Experiment J O) (F : O → Prop) (c : Fin J) (j : Fin ℓB) : P.Test := fun (C, y) =>
  (P.insertAt j C y).bind fun v => (P.withChallenge X c C v).map fun o => decide (F o)

end OneInstance.Parameters
