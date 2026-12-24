import ShannonKEM.Hashing.Inputs
/-!
# Which part of the hash function each algorithm reads

The uses are 1 for the rows, 2 for the masks, 3 and 4 for key generation, 5 for the sender's
randomness, 6 for the chain and 20 for the shared key.
-/
namespace ShannonKEM.KEM.Params
variable {P : Params} {H H' H'' : P.Hash} {use : ℕ}

/-- Two hash functions have the same values for one use. -/
def Agree (use : ℕ) (H H' : P.Hash) : Prop := ∀ q, useOf q = use → H q = H' q

theorem Agree.rfl : Agree use H H := fun _ _ => Eq.refl _

theorem Agree.symm (h : Agree use H H') : Agree use H' H := fun q hq => (h q hq).symm

theorem Agree.trans (h : Agree use H H') (h' : Agree use H' H'') : Agree use H H'' :=
  fun q hq => (h q hq).trans (h' q hq)

theorem Agree.apply (h : Agree use H H') (hu : use < 256) (block seed link x) :
    H (hashInput use block seed link x) = H' (hashInput use block seed link x) :=
  h _ (useOf_hashInput.trans (Nat.mod_eq_of_lt hu))

theorem stream_congr (h : Agree use H H') (hu : use < 256 := by decide) :
    stream H use = stream H' use := by
  funext seed link x p
  simp only [stream, h.apply hu]

theorem stream640_congr (h : Agree use H H') (hu : use < 256 := by decide) :
    stream640 H use = stream640 H' use := by
  funext x
  rw [stream640, stream640, stream_congr h hu]

theorem row_congr (h : Agree 1 H H') : row H = row H' := by
  funext seed i
  simp only [row, h.apply (by decide)]

theorem matrix_congr (h : Agree 1 H H') : matrix H = matrix H' := by
  unfold matrix
  rw [row_congr h]

theorem extendedMatrix_congr (h : Agree 1 H H') : extendedMatrix H = extendedMatrix H' := by
  unfold extendedMatrix
  rw [matrix_congr h]

theorem publicKey_congr (h : Agree 1 H H') : publicKey H = publicKey H' := by
  unfold publicKey
  rw [matrix_congr h]

theorem masks_congr (h : Agree 2 H H') : masks H = masks H' := by
  unfold masks
  rw [stream640_congr h]

theorem mask_congr (h : Agree 2 H H') : mask H = mask H' := by
  unfold mask
  rw [masks_congr h]

theorem keyGen_congr (h3 : Agree 3 H H') (h4 : Agree 4 H H') : keyGen H = keyGen H' := by
  unfold keyGen
  rw [stream_congr h3, stream640_congr h4]

theorem link_congr (h : Agree 6 H H') : link H = link H' := by
  funext seed x j
  induction j with
  | zero => rfl
  | succ j ih => rw [link, link, ih, h.apply (by decide)]

theorem chainSum_congr (h : Agree 6 H H') : chainSum H = chainSum H' := by
  funext seed x
  simp only [chainSum, link_congr h, h.apply (by decide)]

theorem coins_congr (h5 : Agree 5 H H') (h6 : Agree 6 H H') : coins H = coins H' := by
  unfold coins
  rw [stream_congr h5, chainSum_congr h6]

theorem preKey_congr (h5 : Agree 5 H H') (h6 : Agree 6 H H') : preKey H = preKey H' := by
  unfold preKey
  rw [coins_congr h5 h6]

theorem encryptWith_congr (h1 : Agree 1 H H') (h2 : Agree 2 H H') :
    encryptWith H = encryptWith H' := by
  unfold encryptWith
  rw [extendedMatrix_congr h1, row_congr h1, masks_congr h2, mask_congr h2]

theorem encrypt_congr (h1 : Agree 1 H H') (h2 : Agree 2 H H') (h5 : Agree 5 H H')
    (h6 : Agree 6 H H') : encrypt H = encrypt H' := by
  unfold encrypt
  rw [encryptWith_congr h1 h2, coins_congr h5 h6]

namespace Implementation
variable (X : P.Implementation)

theorem decrypt_congr (h1 : Agree 1 H H') (h2 : Agree 2 H H') : X.decrypt H = X.decrypt H' := by
  unfold decrypt
  rw [row_congr h1, masks_congr h2]

theorem recover_congr (h1 : Agree 1 H H') (h2 : Agree 2 H H') (h5 : Agree 5 H H')
    (h6 : Agree 6 H H') : X.recover H = X.recover H' := by
  unfold recover
  rw [X.decrypt_congr h1 h2, encrypt_congr h1 h2 h5 h6, preKey_congr h5 h6, publicKey_congr h1]

theorem derive_congr (h : Agree 20 H H') : X.derive H = X.derive H' := by
  funext pk preKey ct
  simp only [derive, h.apply (by decide)]

end Implementation
end ShannonKEM.KEM.Params
