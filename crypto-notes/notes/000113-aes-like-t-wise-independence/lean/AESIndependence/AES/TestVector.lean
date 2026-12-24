import AESIndependence.AES.Field

/-!
# The definition of AES agrees with the standard's example

This is the example for AES-128 in Appendix C.1 of FIPS 197 (2001). The kernel evaluates the ten rounds one by one.
-/

namespace AESIndependence.AES

/-- The state whose sixteen bytes, column by column, are the digits of `n`. -/
def ofHex (n : ℕ) : State := fun c i => .ofNat 8 (n >>> (8 * (15 - (4 * c.val + i.val))))

/-- The round keys that the key schedule makes from the key 000102…0f. -/
def exampleKeys (j : ℕ) : State := ofHex <| List.getD
  [0x000102030405060708090a0b0c0d0e0f, 0xd6aa74fdd2af72fadaa678f1d6ab76fe, 0xb692cf0b643dbdf1be9bc5006830b3fe,
   0xb6ff744ed2c2c9bf6c590cbf0469bf41, 0x47f7f7bc95353e03f96c32bcfd058dfd, 0x3caaa3e8a99f9deb50f3af57adf622aa,
   0x5e390f7df7a69296a7553dc10aa31f6b, 0x14f9701ae35fe28c440adf4d4ea9c026, 0x47438735a41c65b9e016baf4aebf7ad2,
   0x549932d1f08557681093ed9cbe2c974e, 0x13111d7fe3944a17f307a78b4d2b30c5] j 0

/-- The state after each key. -/
def exampleStates (j : ℕ) : State := ofHex <| List.getD
  [0x00102030405060708090a0b0c0d0e0f0, 0x89d810e8855ace682d1843d8cb128fe4, 0x4915598f55e5d7a0daca94fa1f0a63f7,
   0xfa636a2825b339c940668a3157244d17, 0x247240236966b3fa6ed2753288425b6c, 0xc81677bc9b7ac93b25027992b0261996,
   0xc62fe109f75eedc3cc79395d84f9cf5d, 0xd1876c0f79c4300ab45594add66ff41f, 0xfde3bad205e5d0d73547964ef1fe37f1,
   0xbd6e7c3df2b5779e0b61216e8b10b689, 0x69c4e0d86a7b0430d8cdb78070b4c55a] j 0

theorem test_vector : encrypt 10 (exampleKeys ·) (ofHex 0x00112233445566778899aabbccddeeff) =
    ofHex 0x69c4e0d86a7b0430d8cdb78070b4c55a := by
  have start : addRoundKey (exampleKeys 0) (ofHex 0x00112233445566778899aabbccddeeff) = exampleStates 0 :=
    funext₂ (by decide +kernel)
  have step : ∀ j < 10, ∀ c i, round (j + 1 = 10) (exampleKeys (j + 1)) (exampleStates j) c i =
      exampleStates (j + 1) c i := by
    unfold round subBytes sbox
    simp only [inv_eq_inverseTable]
    decide +kernel
  have run (n : ℕ) (hn : n ≤ 10) :
      Fin.foldl n (fun x j => round (j.val + 1 = 10) (exampleKeys (j.val + 1)) x) (exampleStates 0) =
        exampleStates n := by
    induction n with
    | zero => exact Fin.foldl_zero _ _
    | succ n ih =>
      simp only [Fin.foldl_succ_last, Fin.val_castSucc, Fin.val_last, ih (by omega)]
      exact funext₂ (step n hn)
  simp only [encrypt, Fin.val_zero, Fin.val_succ, start]
  exact run 10 le_rfl

end AESIndependence.AES
