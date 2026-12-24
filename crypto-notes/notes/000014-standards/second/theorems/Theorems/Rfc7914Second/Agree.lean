import Standards.Basic.Lsb
import Standards.Rfc7914.Lemmas
import Theorems.Rfc7914Second
import Theorems.Rfc8018Second.Agree

/-! # RFC 7914: the two texts agree -/
namespace Standards.Rfc7914Second.Agree
open X690 Rfc8018Second Rfc8018Second.Agree
variable {r : Nat}

/-! ## 2 -/

theorem Parameters_iff (N r p dkLen : Nat) : (Parameters.of N r p dkLen).isSome ↔ Rfc7914.Parameters N r p dkLen := by
  rw [Rfc7914.Parameters_iff, Parameters.of, Option.isSome_dite, Nat.mul_assoc]
  refine and_congr_left' ⟨fun h => ⟨_, h.2.1, h.2.2, h.1⟩, ?_⟩
  rintro ⟨k, h, h', rfl⟩; simp [*]

theorem cost (c : Cost r) : Rfc7914.Cost c.N r :=
  ⟨Nat.one_lt_two_pow (Nat.ne_of_gt c.bounds.1), ⟨_, rfl⟩, Nat.pow_lt_pow_right (by decide) (by have := c.bounds; omega)⟩

theorem parameters (x : Parameters) : Rfc7914.Parameters x.cost.N x.r x.p x.dkLen :=
  ⟨cost _, ⟨x.p.2, (Nat.le_div_iff_mul_le (by have := x.cost.bounds; omega)).2 x.p_le⟩, x.dkLen.2, x.dkLen_le⟩

/-! ## 3 -/

/-- The words in the order of the first text. -/
def words (x : Matrix) : Vector Word 16 := x.flatten

theorem getElem_words (x : Matrix) (i : Nat) (h : i < 16) : (words x)[i] = x[i / 4][i % 4] := Vector.getElem_flatten ..

def transpose (x : Vector Word 16) : Vector Word 16 := .ofFn fun i => x[4 * (i.val % 4) + i.val / 4]

theorem getElem_transpose (x) (i : Nat) (h : i < 16) : (transpose x)[i] = x[4 * (i % 4) + i / 4] := Vector.getElem_ofFn ..

theorem ext16 {x y : Vector Word 16} (h : ∀ i : Fin 16, x[i.val] = y[i.val]) : x = y := Vector.ext fun i hi => h ⟨i, hi⟩

section
open Rfc7914 (quarterround columnround rowround doubleround)

theorem columns (x : Matrix) : transpose (words (round x)) = columnround (words x) := ext16 <| by
  simp [Fin.forall_fin_succ, getElem_transpose, getElem_words, round, quarter, columnround, quarterround, Vector.getElem_set]
  exact ⟨rfl, rfl⟩

theorem rows (x : Matrix) : words (round x) = rowround (transpose (words x)) := ext16 <| by
  simp [Fin.forall_fin_succ, getElem_transpose, getElem_words, round, quarter, rowround, quarterround, Vector.getElem_set]
  exact ⟨rfl, rfl⟩

theorem round_round (x : Matrix) : words (round (round x)) = doubleround (words x) := by
  rw [rows, columns, doubleround]

end

theorem words_eq (x : Matrix) : words (Vector.zipWith (Vector.zipWith (· + ·)) (Nat.repeat round 8 x) x) =
    Rfc7914.core (words x) := by
  rw [Rfc7914.core, ← Rfc7914.repeat_hom (f := fun x => round (round x)) words round_round]
  ext1; simp only [getElem_words, Vector.getElem_zipWith, Vector.getElem_add]; rfl

/-- The octets of a block. -/
abbrev octets (X : Block) : Vector Byte 64 := bytesLE (n := 64) X

theorem getElem_bytesLE {n : Nat} (X : BitVec (8 * n)) (a b : Nat) (ha : a < n) (hb : b < 8) :
    (bytesLE X)[a][b] = X.getLsbD (8 * a + b) := by simp [bytesLE, ← BitVec.getLsbD_eq_getElem, hb]

theorem testBit_natOfBytesLE (X : Bytes) (i : Nat) :
    (natOfBytesLE X).testBit i = (X[i / 8]?.map (·.getLsbD (i % 8))).getD false := by
  induction X generalizing i with
  | nil => simp [natOfBytesLE]
  | cons b X ih =>
    rw [show natOfBytesLE (b :: X) = 2 ^ 8 * natOfBytesLE X + b.toNat from Nat.add_comm ..,
      Nat.testBit_two_pow_mul_add _ b.isLt]
    split
    · simp [show i / 8 = 0 by omega, show i % 8 = i by omega, BitVec.getLsbD]
    · simp [ih, show i / 8 = (i - 8) / 8 + 1 by omega, show (i - 8) % 8 = i % 8 by omega]

theorem getLsbD_number (x : List Word) (i : Nat) :
    (x.foldr (fun w (X : Block) => X <<< 32 ||| w.setWidth 512) 0).getLsbD i =
    (decide (i < 512) && (x[i / 32]?.map (·.getLsbD (i % 32))).getD false) := by
  induction x generalizing i with
  | nil => simp
  | cons w x ih =>
    by_cases h : i < 32
    · simp [h, show i / 32 = 0 by omega, show i % 32 = i by omega]
    · rw [List.foldr_cons, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, ih, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_of_ge w i (by omega), show i / 32 = (i - 32) / 32 + 1 by omega, show (i - 32) % 32 = i % 32 by omega]
      by_cases i < 512 <;> simp [*]; omega

theorem Salsa_eq (X : Block) : octets (Salsa X) = Rfc7914.Salsa (octets X) := by
  have : words (matrix X) = .ofFn fun i : Fin 16 =>
      BitVec.ofNat 32 (natOfBytesLE (block 4 (octets X).toList ⟨i, by bound⟩)) := by
    ext i hi b hb
    simp [getElem_words, matrix, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, testBit_natOfBytesLE, hb,
      bytesLE, show b / 8 < 4 by omega, show 4 * i + b / 8 < 64 by omega, show b % 8 < 8 by omega]
    congr 1; omega
  ext a ha b hb
  rw [Rfc7914.Salsa, ← this, ← words_eq, getElem_bytesLE, Salsa, number, ← Vector.foldr_toList, getLsbD_number]
  show (_ && (Option.map _ (words _).toList[_]?).getD _) = _
  generalize words _ = w
  rw [Vector.getElem_flatten (n := 16) (m := 4)]
  simp [getElem_bytesLE, show 8 * a + b < 512 by omega, show (8 * a + b) / 32 = a / 4 by omega, show a / 4 < 16 by omega,
    show (8 * a + b) % 32 = 8 * (a % 4) + b by omega]

/-! ## 4 and 5 -/

theorem octets_xor (X Y : Block) : octets (X ^^^ Y) = octets X ^^^ octets Y := by
  ext a ha b hb; simp [getElem_bytesLE]

theorem blocks_octets (B : Blocks r) : Rfc7914.blocks r B.octets = B.map octets := by
  rw [← Rfc7914.blocks_flatten (B.map octets), Blocks.octets, Vector.flatMap_def]

theorem octets_ofOctets (X : Vector Byte (128 * r)) : (Blocks.ofOctets X).octets = X := by
  ext a ha b hb
  simp [Blocks.octets, Blocks.ofOctets, getElem_bytesLE, -BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat,
    testBit_natOfBytesLE, show 8 * (a % 64) + b < 512 by omega, show (8 * (a % 64) + b) / 8 = a % 64 by omega,
    show (8 * (a % 64) + b) % 8 = b by omega, show a % 64 < 64 by omega, Nat.div_add_mod]
  rfl

theorem blocks_inj {X Y : Vector Byte (128 * r)} (e : Rfc7914.blocks r X = Rfc7914.blocks r Y) : X = Y := by
  rw [← Rfc7914.flatten_blocks X, e, Rfc7914.flatten_blocks]

theorem scryptBlockMix_eq (B : Blocks r) (h) : (scryptBlockMix B h).octets = Rfc7914.scryptBlockMix r B.octets h := by
  refine blocks_inj (Vector.ext fun a ha => ?_)
  rw [Rfc7914.getElem_scryptBlockMix, blocks_octets, blocks_octets, Rfc7914.Y, Vector.toList_map, ← List.map_take,
    List.foldl_map, Vector.getElem_map, Vector.getElem_map]
  rw [List.foldl_hom octets (g₁ := fun X B => Salsa (X ^^^ B)) fun _ _ => by rw [← octets_xor, ← Salsa_eq]]
  simp only [scryptBlockMix, Vector.getElem_ofFn, getElem_first, List.getElem_scanl, shuffle]
  split <;> rfl

theorem Integerify_eq (B : Blocks r) (h) : Integerify B h = Rfc7914.Integerify r B.octets h := by
  rw [Rfc7914.Integerify, blocks_octets, Vector.getElem_map, Integerify]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_natOfBytesLE]
  by_cases hi : i < 512
  · simp [getElem_bytesLE, show i / 8 < 64 by omega, show i % 8 < 8 by omega, Nat.div_add_mod, hi]; rfl
  · simp [show ¬ i / 8 < 64 by omega, ← BitVec.getLsbD.eq_1, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hi)]

theorem zipWith_eq (X Y : Blocks r) : Blocks.octets (Vector.zipWith (· ^^^ ·) X Y) = X.octets ^^^ Y.octets := by
  ext1 a ha; simp [Blocks.octets, octets_xor]

theorem scryptROMix_eq (c : Cost r) (B : Blocks r) :
    (scryptROMix c B).octets = Rfc7914.scryptROMix r B.octets c.N (cost c) := by
  have h := (cost c).pos.2
  have orbit := Rfc7914.repeat_hom (f := (scryptBlockMix · h)) (f' := (Rfc7914.scryptBlockMix r · h)) Blocks.octets
    (scryptBlockMix_eq · h)
  rw [Rfc7914.scryptROMix_eq]
  simp only [scryptROMix, getElem_orbit, ← repeat_eq, ← orbit]
  exact Rfc7914.repeat_hom Blocks.octets (fun X => by
    rw [scryptBlockMix_eq, zipWith_eq, ← Integerify_eq, val_mod, ← Int.natCast_emod, Int.toNat_natCast]) ..

/-! ## 6 -/

theorem PBKDF2_HMAC_SHA256_eq (P S : Bytes) (c dkLen : Positive) : (PBKDF2_HMAC_SHA256 P S c dkLen).toOption =
    if h : _ then some (Rfc7914.PBKDF2_HMAC_SHA256 P S c dkLen h) else none := by
  rw [PBKDF2_HMAC_SHA256, HMAC_eq, Rfc8018Second.Agree.PBKDF2_eq]
  split
  next h => exact Rfc7914.PBKDF2_HMAC_SHA256_eq P S c h
  next h =>
    exact Option.not_isSome_iff_eq_none.1 fun s =>
      have := (Rfc8018.isSome_PBKDF2 ..).1 s; h ⟨this.2, c.2, dkLen.2, this.1⟩

/-- The first text has the limits of SHA-256 as a precondition. -/
theorem scrypt_eq (x : Parameters) (S P : Bytes) : (scrypt x S P).toOption =
    if h : Rfc7914.Takes P S then some (Rfc7914.scrypt P S x.cost.N x.r x.p x.dkLen (parameters x) h) else none := by
  have := x.cost.bounds; have := x.p_le; have := x.dkLen_le; have := x.dkLen.2
  have : 0 < x.p * (128 * x.r) := Nat.mul_pos x.p.2 (by omega)
  rw [scrypt, toOption_bind, PBKDF2_HMAC_SHA256_eq]
  by_cases h : Rfc7914.Takes P S
  · rw [dif_yes h, dif_yes ⟨h, by decide, this, x.p_le⟩, Option.bind_some, PBKDF2_HMAC_SHA256_eq,
      dif_yes ⟨⟨h.1, by simp; omega⟩, by decide, x.dkLen.2, x.dkLen_le⟩,
      Rfc7914.scrypt_eq _ _ _ h ⟨h, by decide, this, x.p_le⟩ (by simp; rw [Nat.mul_div_cancel _ (by omega)])
        ⟨⟨h.1, by simp; omega⟩, by decide, x.dkLen.2, x.dkLen_le⟩]
    simp only [scryptROMix_eq, octets_ofOctets]
    have {S S' h h'} (e : S = S') :
        Rfc7914.PBKDF2_HMAC_SHA256 P S 1 x.dkLen h = Rfc7914.PBKDF2_HMAC_SHA256 P S' 1 x.dkLen h' := by subst e; rfl
    refine congrArg some (this (congrArg (Vector.toList ∘ Vector.flatten ∘ Vector.ofFn) (funext fun i => ?_)))
    refine congrArg (Rfc7914.scryptROMix _ · _ _) (Vector.ext fun _ _ => ?_)
    simp [block, Nat.mul_comm]
  · rw [dif_no h, dif_no fun h' => h h'.1]; rfl

/-! ## 7 -/

theorem id_scrypt_eq : id_scrypt = Rfc7914.id_scrypt := rfl

theorem scrypt_params_eq (v : Value) : scrypt_params.read v = (ofValue v).map fun p : Rfc7914.Scrypt_params =>
    ⟨p.salt, p.costParameter, p.blockSize, p.parallelizationParameter, p.keyLength⟩ := by
  have := Rfc7914.Scrypt_params.lawful
  refine Option.ext fun x => ?_
  simp only [scrypt_params.read, SEQUENCE_eq_some, bind_eq_some, pure_eq_some, component_eq_some, OPTIONAL_eq_some,
    positive_eq, OCTET_STRING_eq_some, Option.map_eq_some_iff, ofValue_eq_some]
  constructor
  · rintro ⟨_, rfl, S, _, ⟨_, rfl, rfl⟩, N, _, ⟨_, rfl, rfl⟩, r, _, ⟨_, rfl, rfl⟩, p, _, ⟨_, rfl, rfl⟩, _, _,
      ⟨_, n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, -⟩, rfl, rfl⟩
    · exact ⟨⟨S, N, r, p, n⟩, rfl, rfl⟩
    · exact ⟨⟨S, N, r, p, none⟩, rfl, rfl⟩
  · rintro ⟨⟨S, N, r, p, n⟩, rfl, rfl⟩
    refine ⟨_, rfl, S, _, ⟨_, rfl, rfl⟩, N, _, ⟨_, rfl, rfl⟩, r, _, ⟨_, rfl, rfl⟩, p, _, ⟨_, rfl, rfl⟩, n, [], ?_, rfl, rfl⟩
    cases n with
    | none => exact .inr ⟨rfl, rfl, nofun⟩
    | some n => exact .inl ⟨_, n, rfl, rfl, rfl⟩

/-- Parameters outside the bounds of Section 2 name no function here, and in the first text a function that refuses
every input. -/
theorem derivation_eq {a : Rfc8017.AlgorithmIdentifier} (e : a.algorithm = id_scrypt) :
    match derivation (algorithm a), Rfc7914.PBES2_KDFs a with
    | some D, some D₁ => conveyed D = conveyed₁ D₁
    | none, some D₁ => ∀ P dkLen, D₁.KDF P D₁.S D₁.c dkLen = none
    | some _, none => False
    | none, none => True := by
  obtain ⟨o, _ | v⟩ := a <;> cases e
  · trivial
  simp +decide only [derivation, Rfc7914.PBES2_KDFs, algorithm, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
    scrypt_params_eq]
  cases ofValue (α := Rfc7914.Scrypt_params) v with
  | none => trivial
  | some s =>
    simp only [Option.map_some, Option.bind_some]
    cases e : Parameters.of .. with
    | none =>
      exact fun P n => dif_no (fun h => by simpa [e] using (Parameters_iff _ _ _ 1).2 ⟨h.1.1, h.1.2.1, by decide⟩) ..
    | some x =>
      obtain ⟨hN, hr, hp, -⟩ := Parameters.of_eq e
      refine Prod.ext rfl (funext fun n => funext fun P => ?_)
      obtain ⟨S, N, ⟨r, _⟩, p, _⟩ := s
      obtain rfl : x.cost.N = N := Subtype.ext hN
      obtain rfl : x.p = p := Subtype.ext hp
      cases hr
      simp only [conveyed, conveyed₁, Rfc7914.scrypt.KDF]
      split
      next h =>
        have := parameters {x with dkLen := n, dkLen_le := h}
        rw [scrypt_eq]; simp only [show Rfc7914.Parameters x.cost.N x.r x.p n from this, true_and]
      next h => rw [dif_no fun h' : Rfc7914.Parameters .. ∧ _ => h h'.1.2.2.2]; rfl

/-- The other identifiers are those of RFC 8018. -/
theorem derivation_other {a : Rfc8017.AlgorithmIdentifier} (e : a.algorithm ≠ id_scrypt) :
    conveyed <$> derivation (algorithm a) = conveyed₁ <$> Rfc7914.PBES2_KDFs a := by
  rw [derivation, if_no (show ¬(algorithm a).algorithm = _ from e), Rfc8018Second.Agree.derivation_eq]
  exact congrArg _ (if_yes e ..).symm

end Standards.Rfc7914Second.Agree
