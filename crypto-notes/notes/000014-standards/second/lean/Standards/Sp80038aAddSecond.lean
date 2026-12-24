import Standards.Sp80038aSecond

/-!
# Addendum to SP 800-38A, Three Variants of Ciphertext Stealing for CBC Mode (October 2010), second text

In the notation of the steps, `||` is `++`, and a prime stands for a star: `Pₙ'` is `P_n*` and `Z''` is `Z**`.
The name `Cₘ` stands for `C_(n-1)`. The steps that name `C_(n-1)` need `n ≥ 2`. For `n = 1` the input is one
complete block, and each algorithm is the CBC mode.
-/
namespace Standards.Sp80038aAddSecond
open Sp80038aSecond

variable {b : Nat} [NeZero b]

/-- 2: what the first step of each algorithm says of `n` and `d`. -/
theorem sizes {len n d : Nat} (h : b ≤ len) (hn : n = ceilDiv len b) (hd : d = len - (n - 1) * b) :
    1 ≤ n ∧ 1 ≤ d ∧ d ≤ b ∧ len = (n - 1) * b + d ∧ (n = 1 → len = b ∧ d = b) ∧
      (n ≠ 1 → len = (n - 2) * b + b + d) := by
  have := NeZero.ne b
  have upper := hn ▸ le_ceilDiv_mul len b
  have lower : ¬len ≤ (n - 1) * b := fun e => by
    have := ceilDiv_le e; have : n = 0 := by omega
    subst this; omega
  match n with
  | 0 => omega
  | 1 => omega
  | k + 2 => simp only [Nat.add_mul, show k + 2 - 1 = k + 1 from rfl, Nat.add_sub_cancel] at *; omega

/-- 2: the first `k` complete blocks of `X`. -/
def blocks (b : Nat) [NeZero b] (k : Nat) (X : Bits) (h : k * b ≤ len(X) := by bound) : Vector (Block b) k :=
  .ofFn fun i => block b X ⟨i, Nat.lt_of_lt_of_le i.isLt ((Nat.le_div_iff_mul_le (Nat.pos_of_neZero b)).2 h)⟩

/-! ## 2 Specification of CBC-CS1 -/

/-- CBC-CS1-Encrypt. -/
def CBC_CS1_Encrypt (CIPH_K : Block b → Block b) (IV : Block b) (P : Bits) (h : b ≤ len(P) := by bound) :
    Vector Bool len(P) :=
  -- 1.
  let n := ceilDiv len(P) b
  let d := len(P) - (n - 1) * b
  have := sizes (n := n) (d := d) h rfl rfl
  let Pₙ' := LSB d P
  -- 2.
  let PAD := zeros (b - d)
  let Pₙ : Block b := (Pₙ' ++ PAD).cast (by omega)
  -- 3.
  let C := CBC_Encrypt CIPH_K IV ((blocks b (n - 1) P).push Pₙ)
  if one : n = 1 then C[0].cast (by omega) else
  -- 4.
  let Cₘ' := MSB d C[n - 2]
  -- 5.
  ((first (n - 2) C.toList).flatten ++ Cₘ' ++ C[n - 1]).cast (by omega)

/-- CBC-CS1-Decrypt. -/
def CBC_CS1_Decrypt (CIPH_K' : Block b → Block b) (IV : Block b) (C : Bits) (h : b ≤ len(C) := by bound) :
    Vector Bool len(C) :=
  -- 1.
  let n := ceilDiv len(C) b
  let d := len(C) - (n - 1) * b
  have := sizes (n := n) (d := d) h rfl rfl
  let Cₙ := LSB b C
  if one : n = 1 then (CBC_Decrypt CIPH_K' IV #v[Cₙ])[0].cast (by omega) else
  let Cₘ' := MSB d (LSB (d + b) C)
  -- 2.
  let Z' := MSB d (CIPH_K' Cₙ)
  let Z'' := LSB (b - d) (CIPH_K' Cₙ)
  -- 3.
  let Cₘ : Block b := (Cₘ' ++ Z'').cast (by omega)
  -- 4.
  let P := CBC_Decrypt CIPH_K' IV ((blocks b (n - 2) C).push Cₘ)
  -- 5.
  let Pₙ' := Cₘ' ^^^ Z'
  -- 6.
  (P.flatten ++ Pₙ').cast (by rw [Nat.add_mul]; omega)

/-! ## 3 Specification of CBC-CS2 -/

/-- CBC-CS2-Encrypt. -/
def CBC_CS2_Encrypt (CIPH_K : Block b → Block b) (IV : Block b) (P : Bits) (h : b ≤ len(P) := by bound) :
    Vector Bool len(P) :=
  -- 1.
  let n := ceilDiv len(P) b
  let d := len(P) - (n - 1) * b
  have := sizes (n := n) (d := d) h rfl rfl
  -- 2.
  let C := CBC_CS1_Encrypt CIPH_K IV P
  -- 3.
  if complete : d = b then C else
  let Cₘ' := MSB d (LSB (d + b) C)
  let Cₙ := LSB b C
  ((blocks b (n - 2) C).flatten ++ Cₙ ++ Cₘ').cast (by omega)

/-- CBC-CS2-Decrypt. -/
def CBC_CS2_Decrypt (CIPH_K' : Block b → Block b) (IV : Block b) (C : Bits) (h : b ≤ len(C) := by bound) :
    Vector Bool len(C) :=
  -- 1.
  let n := ceilDiv len(C) b
  let d := len(C) - (n - 1) * b
  have := sizes (n := n) (d := d) h rfl rfl
  -- 2.
  if complete : d = b then CBC_CS1_Decrypt CIPH_K' IV C else
  let Cₘ := MSB b (LSB (b + d) C)
  let Cₙ' := LSB d C
  -- 3.
  let C' := (blocks b (n - 2) C).flatten ++ Cₙ' ++ Cₘ
  -- 4.
  (CBC_CS1_Decrypt CIPH_K' IV C').cast (by bound)

/-! ## 4 Specification of CBC-CS3 -/

/-- CBC-CS3-Encrypt. -/
def CBC_CS3_Encrypt (CIPH_K : Block b → Block b) (IV : Block b) (P : Bits) (h : b ≤ len(P) := by bound) :
    Vector Bool len(P) :=
  let n := ceilDiv len(P) b
  let d := len(P) - (n - 1) * b
  have := sizes (n := n) (d := d) h rfl rfl
  -- 1.
  let C := CBC_CS1_Encrypt CIPH_K IV P
  if one : n = 1 then C else
  let Cₘ' := MSB d (LSB (d + b) C)
  let Cₙ := LSB b C
  -- 2.
  ((blocks b (n - 2) C).flatten ++ Cₙ ++ Cₘ').cast (by omega)

/-- CBC-CS3-Decrypt. -/
def CBC_CS3_Decrypt (CIPH_K' : Block b → Block b) (IV : Block b) (C : Bits) (h : b ≤ len(C) := by bound) :
    Vector Bool len(C) :=
  -- 1.
  let n := ceilDiv len(C) b
  let d := len(C) - (n - 1) * b
  have := sizes (n := n) (d := d) h rfl rfl
  if one : n = 1 then CBC_CS1_Decrypt CIPH_K' IV C else
  let Cₘ := MSB b (LSB (b + d) C)
  let Cₙ' := LSB d C
  -- 2.
  (CBC_CS1_Decrypt CIPH_K' IV ((blocks b (n - 2) C).flatten ++ Cₙ' ++ Cₘ)).cast (by bound)

end Standards.Sp80038aAddSecond
