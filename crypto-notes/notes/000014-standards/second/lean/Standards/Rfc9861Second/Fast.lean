import Standards.Rfc9861Second.Appendix

/-! The pseudocode runs in place of the body, and absorbs from an array, where a block costs its own length
and not that of the input. -/
namespace Standards.Rfc9861Second.Fast

def extract (a : Array Byte) (n r : Nat) (h : n + r ≤ a.size) : Vector Byte r := .ofFn fun j => a[n + j.val]

theorem first_drop (s : Bytes) (n r h h') : first r (s.drop n) h = extract s.toArray n r h' := by
  ext1; simp [extract]

/-- The first loop of A.2 and A.3, followed by `k`. -/
def loop (r c : Nat) (hr : 0 < r ∧ r + c = 200) (a : Array Byte)
    (k : (offset : Nat) → Vector Byte 200 → offset ≤ a.size → Vector Byte 200)
    (offset : Nat) (state : Vector Byte 200) (h : offset ≤ a.size) : Vector Byte 200 :=
  if hw : offset + r < a.size then
    loop r c hr a k (offset + r) (A.KP (state ^^^ (extract a offset r (by omega) ++ zeroBytes c).cast hr.2)) (by omega)
  else k offset state h
termination_by a.size - offset

theorem slice_eq (s : Bytes) (n r c h h' e e') : ((slice s n (n + r) h ++ zeroBytes c).cast e : Vector Byte 200) =
    (extract s.toArray n r h' ++ zeroBytes c).cast e' := by
  apply Vector.toList_inj.1
  rw [← first_drop s n r (by simp at *; omega)]; simp [slice, Vector.toList_cast]

theorem loop128 (s : Bytes) (offset state h hr) :
    loop 168 32 hr s.toArray (A.TurboSHAKE128.absorb s) offset state h = A.TurboSHAKE128.absorb s offset state h := by
  fun_induction loop 168 32 hr s.toArray (A.TurboSHAKE128.absorb s) offset state h with
  | case1 offset state h hw ih =>
    rw [ih, A.TurboSHAKE128.absorb.eq_1 s offset]
    split
    · rw [slice_eq]
    · simp at hw; omega
  | case2 => rfl

theorem loop256 (s : Bytes) (offset state h hr) :
    loop 136 64 hr s.toArray (A.TurboSHAKE256.absorb s) offset state h = A.TurboSHAKE256.absorb s offset state h := by
  fun_induction loop 136 64 hr s.toArray (A.TurboSHAKE256.absorb s) offset state h with
  | case1 offset state h hw ih =>
    rw [ih, A.TurboSHAKE256.absorb.eq_1 s offset]
    split
    · rw [slice_eq]
    · simp at hw; omega
  | case2 => rfl

def A.TurboSHAKE128 (message : Bytes) (separationByte : Byte) (outputByteLen : Nat) : Vector Byte outputByteLen :=
  let input := message ++ [separationByte]
  let state := loop 168 32 (by omega) input.toArray (A.TurboSHAKE128.absorb input) 0 (zeroBytes 200) (by omega)
  (A.TurboSHAKE128.squeeze (zeroBytes 0) outputByteLen state).cast (by omega)

def A.TurboSHAKE256 (message : Bytes) (separationByte : Byte) (outputByteLen : Nat) : Vector Byte outputByteLen :=
  let input := message ++ [separationByte]
  let state := loop 136 64 (by omega) input.toArray (A.TurboSHAKE256.absorb input) 0 (zeroBytes 200) (by omega)
  (A.TurboSHAKE256.squeeze (zeroBytes 0) outputByteLen state).cast (by omega)

@[csimp] theorem A.TurboSHAKE128_eq : @Rfc9861Second.A.TurboSHAKE128 = @A.TurboSHAKE128 := by
  funext M D L; simp only [Rfc9861Second.A.TurboSHAKE128, A.TurboSHAKE128, loop128]

@[csimp] theorem A.TurboSHAKE256_eq : @Rfc9861Second.A.TurboSHAKE256 = @A.TurboSHAKE256 := by
  funext M D L; simp only [Rfc9861Second.A.TurboSHAKE256, A.TurboSHAKE256, loop256]

def TurboSHAKE128 (M : Bytes) (D : Byte := 0x1F) (L : Nat) (_ : IsDomain D := by decide) := A.TurboSHAKE128 M D L
def TurboSHAKE256 (M : Bytes) (D : Byte := 0x1F) (L : Nat) (_ : IsDomain D := by decide) := A.TurboSHAKE256 M D L

@[csimp] theorem TurboSHAKE128_eq : @Rfc9861Second.TurboSHAKE128 = @TurboSHAKE128 := by
  funext M D L h; rw [← Rfc9861Second.A.TurboSHAKE128_eq, A.TurboSHAKE128_eq]; rfl

@[csimp] theorem TurboSHAKE256_eq : @Rfc9861Second.TurboSHAKE256 = @TurboSHAKE256 := by
  funext M D L h; rw [← Rfc9861Second.A.TurboSHAKE256_eq, A.TurboSHAKE256_eq]; rfl

@[csimp] theorem KT128_eq : @KT128 = @Rfc9861Second.A.KT128 := by funext M C L h; rw [Rfc9861Second.A.KT128_eq]
@[csimp] theorem KT256_eq : @KT256 = @Rfc9861Second.A.KT256 := by funext M C L h; rw [Rfc9861Second.A.KT256_eq]

end Standards.Rfc9861Second.Fast
