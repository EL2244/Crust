import Words
/-! The fields K and E of Section A, the embedding of bytes, the basis β_j and the bits of a word. -/
open Finset Polynomial
namespace AesLineSignature
open Line
set_option maxRecDepth 4000

section words
variable {K : Type} [Field K] [CharP K 2] (θ : K)
lemma io_top (k a) : io θ (k + 1) a = io θ k a + if a.testBit k then θ ^ k else 0 := by
  induction k generalizing a with
  | zero => simp [io, Nat.testBit_zero]
  | succ k ih => rw [io, ih, io.eq_2 θ a k, Nat.testBit_succ]; split_ifs <;> ring
lemma io_mod (k a) : io θ k (a % 2 ^ k) = io θ k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [io, io, pow_succ', Nat.mod_mul_right_div_self, ih, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
lemma io_small (k m a) (h : a < 2 ^ k) : io θ (k + m) a = io θ k a := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← add_assoc, io_succ θ _ _ (h.trans_le (Nat.pow_le_pow_right two_pos (by omega))), ih]
lemma io_pow (i m) : io θ (i + 1 + m) (2 ^ i) = θ ^ i := by
  rw [io_small θ _ _ _ (Nat.pow_lt_pow_right one_lt_two (by omega)), io_top, ← io_mod]; simp [io_zero]

def xt64 (a : ℕ) : ℕ := (2 * a) ^^^ (if a.testBit 63 then 27 else 0)
def mulW : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, a, b => (if b % 2 = 1 then a else 0) ^^^ mulW n (xt64 a) (b / 2)
/-- the product of two words -/
def mul64 (a b : ℕ) : ℕ := mulW 64 a b % 2 ^ 64
def sqs : ℕ → ℕ → ℕ
  | 0, a => a
  | n + 1, a => sqs n (mul64 a a)
def trace : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, a => a ^^^ trace n (mul64 a a)
variable (hθ : θ ^ 64 + θ ^ 4 + θ ^ 3 + θ + 1 = 0)
include hθ
lemma io_xt64 (a) : io θ 64 (xt64 a) = θ * io θ 64 a := by
  have e : io θ 64 27 = θ ^ 64 := by
    rw [io_small θ 5 59 27 (by decide)]; simp [io]
    linear_combination hθ - CharTwo.add_self_eq_zero (θ ^ 64)
  rw [xt64, io_xor, io.eq_2 θ _ 63, io_top θ 63 a]
  split_ifs with h h' h'
  any_goals omega
  · rw [e, Nat.mul_div_cancel_left _ two_pos]; ring
  · rw [io_zero, Nat.mul_div_cancel_left _ two_pos]; ring
lemma io_mulW (n a b) : io θ 64 (mulW n a b) = io θ 64 a * io θ n b := by
  induction n generalizing a b with
  | zero => rw [mulW, io_zero, io, mul_zero]
  | succ n ih =>
    rw [mulW, io_xor, ih, io_xt64 θ hθ a, io.eq_2 θ _ n]
    split_ifs <;> (try simp only [io_zero]) <;> ring
lemma io_mul64 (a b) : io θ 64 (mul64 a b) = io θ 64 a * io θ 64 b := by rw [mul64, io_mod, io_mulW θ hθ]
lemma io_sqs (n a) : io θ 64 (sqs n a) = io θ 64 a ^ 2 ^ n := by
  induction n generalizing a with
  | zero => simp [sqs]
  | succ n ih => rw [sqs, ih, io_mul64 θ hθ, ← sq, ← pow_mul, pow_succ']
lemma io_trace (n a) : io θ 64 (trace n a) = ∑ i ∈ range n, io θ 64 a ^ 2 ^ i := by
  induction n generalizing a with
  | zero => simp [trace, io_zero]
  | succ n ih =>
    rw [trace, io_xor, ih, io_mul64 θ hθ, sum_range_succ', add_comm]
    rw [pow_zero, pow_one]
    exact congrArg (· + _) (sum_congr rfl fun i _ => by rw [← sq, ← pow_mul, pow_succ'])
/-- θ lies in no field of 2^n elements with n < 64 -/
lemma period {n} (n0 : 0 < n) (h : θ ^ 2 ^ n = θ) : 64 ≤ n := by
  have e1 : io θ 64 2 = θ := (io_pow θ 1 62).trans (pow_one θ)
  have e0 : io θ 64 1 = 1 := io_pow θ 0 63 |>.trans (pow_zero θ)
  have p : ∀ m, Function.IsPeriodicPt (frobenius K 2) m θ ↔ θ ^ 2 ^ m = θ := fun m => by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_frobenius]
  have a : θ ^ 2 ^ 64 = θ := by rw [← e1, ← io_sqs θ hθ, show sqs 64 2 = 2 by decide +kernel]
  by_contra c
  have b := (p 32).1 ((((p n).2 h).gcd ((p 64).2 a)).trans_dvd
    ((by decide +kernel : ∀ n < 64, 0 < n → n.gcd 64 ∣ 32) n (by omega) n0))
  have := io_mul64 θ hθ (sqs 32 2 ^^^ 2) 0x53cad161bf5a89c7
  rw [show mul64 _ _ = 1 by decide +kernel, e0, io_xor, io_sqs θ hθ, e1, b, CharTwo.add_self_eq_zero] at this
  simp at this
end words

lemma pow_card_degree {F L : Type} [Field F] [Field L] [Algebra F L] [Fintype F] {θ : L} (h : IsIntegral F θ) :
    θ ^ Fintype.card F ^ (minpoly F θ).natDegree = θ := by
  have := IntermediateField.adjoin.finiteDimensional h
  have : Finite (IntermediateField.adjoin F {θ}) := Module.finite_of_finite F
  have := Fintype.ofFinite (IntermediateField.adjoin F {θ})
  have e := FiniteField.pow_card (IntermediateField.AdjoinSimple.gen F θ)
  rw [Module.card_eq_pow_finrank (K := F), IntermediateField.adjoin.finrank h] at e
  exact congrArg Subtype.val e

noncomputable def fK : (ZMod 2)[X] := X ^ 64 + X ^ 4 + X ^ 3 + X + 1
lemma fK_deg : fK.natDegree = 64 := by unfold fK; compute_degree!
lemma fK_monic : fK.Monic := by unfold fK; monicity!
theorem fK_irreducible : Irreducible fK := by
  obtain ⟨θ, h⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (ZMod 2)) fK
    (degree_ne_of_natDegree_ne (n := 0) (by rw [fK_deg]; decide))
  have i : IsIntegral (ZMod 2) θ := ⟨fK, fK_monic, h⟩
  have d := period θ (by simpa [fK] using h) (minpoly.natDegree_pos i) (by simpa using pow_card_degree i)
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic i) fK_monic (minpoly.dvd _ _ h) (fK_deg ▸ d)]
  exact minpoly.irreducible i
instance : Fact (Irreducible fK) := ⟨fK_irreducible⟩

/-- F_2[X]/(X^64 + X^4 + X^3 + X + 1) -/
abbrev K0 := AdjoinRoot fK
noncomputable abbrev x0 : K0 := AdjoinRoot.root fK
instance : CharP K0 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K0).injective 2
lemma hx0 : x0 ^ 64 + x0 ^ 4 + x0 ^ 3 + x0 + 1 = 0 := by
  have := AdjoinRoot.eval₂_root fK
  rw [show eval₂ _ _ fK = eval₂ _ _ (X ^ 64 + X ^ 4 + X ^ 3 + X + 1) from rfl] at this
  simpa using this
noncomputable abbrev pb := AdjoinRoot.powerBasis fK_monic.ne_zero
noncomputable instance : Fintype K0 := Module.fintypeOfFintype pb.basis
lemma card_K0 : Fintype.card K0 = 2 ^ 64 := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), pb.finrank, AdjoinRoot.powerBasis_dim, fK_deg, ZMod.card]
noncomputable def poly : Fin (2 ^ 64) ≃ K0 := Equiv.ofBijective (fun a => io x0 64 a) <|
  (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun w => by
    rw [← pb.basis.sum_repr w]
    refine sum_induction _ (fun w => ∃ a : Fin (2 ^ 64), io x0 64 a = w) ?_ ⟨0, io_zero _ _⟩ fun i _ => ?_
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨⟨a ^^^ b, Nat.xor_lt_two_pow a.2 b.2⟩, io_xor ..⟩
    · have hi : i.1 < 64 := fK_deg ▸ i.2
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (pb.basis.repr w i) with e | e <;> rw [e]
      · exact ⟨0, by rw [zero_smul]; exact io_zero _ _⟩
      · refine ⟨⟨2 ^ i.1, Nat.pow_lt_pow_right one_lt_two hi⟩, ?_⟩
        rw [one_smul, pb.basis_eq_pow, ← io_pow (θ := pb.gen) i (63 - i), show i.1 + 1 + (63 - i.1) = 64 by omega]
        rfl, by rw [card_K0, Fintype.card_fin]⟩


/-- The words K, with a product that runs. `word` identifies them with F_2[X]/(X^64 + X^4 + X^3 + X + 1). -/
def K := Fin (2 ^ 64)
instance : DecidableEq K := inferInstanceAs (DecidableEq (Fin (2 ^ 64)))
instance : Finite K := inferInstanceAs (Finite (Fin (2 ^ 64)))
noncomputable instance : Fintype K := .ofFinite K
lemma card_K : Fintype.card K = 2 ^ 64 := Nat.card_eq_fintype_card.symm.trans (Nat.card_fin _)
def K.of (n : ℕ) : K := ⟨n % 2 ^ 64, Nat.mod_lt _ (by decide)⟩
instance : Add K := ⟨fun a b => ⟨a.1 ^^^ b.1, Nat.xor_lt_two_pow a.2 b.2⟩⟩
instance : Mul K := ⟨fun a b => ⟨mul64 a.1 b.1, Nat.mod_lt _ (by decide)⟩⟩
instance : Neg K := ⟨id⟩
instance : Zero K := ⟨.of 0⟩
instance : One K := ⟨.of 1⟩
lemma poly_add (a b : K) : poly (a + b) = poly a + poly b := io_xor ..
lemma poly_mul (a b : K) : poly (a * b) = poly a * poly b := io_mul64 x0 hx0 ..
lemma poly_zero : poly (0 : K) = 0 := io_zero ..
lemma poly_one : poly (1 : K) = 1 := (io_pow x0 0 63).trans (pow_zero _)
instance : CommRing K := CommRing.ofMinimalAxioms
  (fun _ _ _ => poly.injective (by simp only [poly_add]; ring))
  (fun _ => poly.injective (by rw [poly_add, poly_zero, zero_add]))
  (fun _ => poly.injective (by rw [poly_add, poly_zero]; exact CharTwo.add_self_eq_zero _))
  (fun _ _ _ => poly.injective (by simp only [poly_mul]; ring))
  (fun _ _ => poly.injective (by simp only [poly_mul]; ring))
  (fun _ => poly.injective (by rw [poly_mul, poly_one, one_mul]))
  (fun _ _ _ => poly.injective (by simp only [poly_add, poly_mul]; ring))
/-- bit i of a word is the coefficient of X^i -/
noncomputable def word : K ≃+* AdjoinRoot fK := { poly with map_mul' := poly_mul, map_add' := poly_add }
def K.inv : ℕ → K → K
  | 0, _ => 1
  | n + 1, a => (a * a) * inv n (a * a)
lemma K.inv_mul (n) (a : K) : inv n a * a ^ 2 = a ^ 2 ^ (n + 1) := by
  induction n generalizing a with
  | zero => simp [inv]
  | succ n ih => rw [inv, pow_succ' 2, pow_mul, sq a, ← ih (a * a)]; ring
instance : Field K where
  inv := K.inv 63
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel a h := word.injective <| mul_right_cancel₀ (word.map_ne_zero_iff.2 h) <| by
    have := congrArg word (K.inv_mul 63 a)
    rw [map_pow word a (2 ^ _), ← card_K0, FiniteField.pow_card] at this
    rw [← map_mul, map_one, one_mul, ← this]
    exact congrArg word (by ring)
  inv_zero := by decide +kernel
  nnqsmul := _
  qsmul := _
instance : CharP K 2 := RingHom.charP word.toRingHom word.injective 2
def xK : K := .of 2
lemma hx : xK ^ 64 + xK ^ 4 + xK ^ 3 + xK + 1 = 0 := by decide +kernel
lemma io_word (a : K) : io xK 64 a.1 = a := by
  have : ∀ k n, word (io xK k n) = io x0 k n := fun k => by
    induction k with
    | zero => exact fun _ => map_zero _
    | succ k ih =>
      intro n
      rw [io, io, map_add, map_mul, ih, show word xK = x0 from (io_pow x0 1 62).trans (pow_one _)]
      split_ifs <;> simp
  exact word.injective (this ..)

/-- the embedding sends the AES generator to the word 0x033ce8beddc8a656 -/
def gen : K := .of 0x033ce8beddc8a656
lemma gen_root : gen ^ 8 + gen ^ 4 + gen ^ 3 + gen + 1 = 0 := by decide +kernel
def emb8 : B →+* K where
  toFun a := io gen 8 a.1
  map_one' := by simp [show (1 : B).1 = 1 from rfl, io]
  map_mul' a b := io_mul gen gen_root 8 _ _ a.2
  map_zero' := io_zero _ _
  map_add' a b := io_xor gen 8 _ _
instance : Algebra B K := emb8.toAlgebra

instance : Fact (∀ r : K, r ^ 2 ≠ xK ^ 61 + 1 * r) := ⟨fun r h => by
  have t : ∀ n, ∑ i ∈ range n, (xK ^ 61) ^ 2 ^ i = r ^ 2 ^ n + r := fun n => by
    induction n with
    | zero => simp [CharTwo.add_self_eq_zero]
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ' 2 n, pow_mul r, h, one_mul, add_pow_char_pow]; ring
  have := io_trace xK hx 64 (2 ^ 61)
  rw [show trace 64 (2 ^ 61) = 2 ^ 0 by decide +kernel, io_pow xK 0 63, io_pow xK 61 2, t, ← card_K,
    FiniteField.pow_card, CharTwo.add_self_eq_zero] at this
  simp at this⟩
/-- E = K[z]/(z^2 + z + X^61) -/
abbrev E := QuadraticAlgebra K (xK ^ 61) 1
instance : Algebra B E := Algebra.ofModule
  (fun r x y => by ext <;> simp [Algebra.smul_def] <;> ring) fun r x y => by ext <;> simp [Algebra.smul_def] <;> ring
instance : CharP E 2 := charP_of_injective_algebraMap (algebraMap B E).injective 2
noncomputable instance : Fintype E := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd _ _).symm

/-- β_j = X^(j mod 8) z^(j div 8) -/
def beta (j : Fin 16) : E := if j.1 < 8 then ⟨xK ^ j.1, 0⟩ else ⟨0, xK ^ (j.1 - 8)⟩
lemma beta_indep : LinearIndependent B beta := by
  have i : IsIntegral B xK := .of_finite _ _
  have d := period xK hx (n := 8 * (minpoly B xK).natDegree) (by have := minpoly.natDegree_pos i; omega)
    (by rw [pow_mul]; exact pow_card_degree i)
  have l := Fintype.linearIndependent_iff.1 ((linearIndependent_pow (K := B) xK).comp
    (Fin.castLE (n := 8) (by omega)) (Fin.castLE_injective _))
  refine Fintype.linearIndependent_iff.2 fun c h => ?_
  rw [Fin.sum_univ_add (a := 8) (b := 8)] at h
  have a := l (fun i => c (Fin.castAdd 8 i)) (by
    simpa [beta, Fin.sum_univ_eight] using congrArg QuadraticAlgebra.re h)
  have b := l (fun i => c (Fin.natAdd 8 i)) (by
    simpa [beta, Fin.sum_univ_eight] using congrArg QuadraticAlgebra.im h)
  exact Fin.addCases (m := 8) (n := 8) a b

/-- the bytes of X^0, .., X^63 in the basis X^j, eight to a number -/
def unTab : List ℕ := [
    0x0000000000000001, 0x0000000000000100, 0x0000000000010000, 0x0000000001000000, 0x0000000100000000,
    0x0000010000000000, 0x0001000000000000, 0x0100000000000000, 0x03ff4bf91fc53330, 0xfa51240fe4676550,
    0x44196ff31f6d0e4b, 0xd50199f2908af374, 0x6504b5c59a370a1a, 0xabf6479c1898ab1e, 0x105336db953f1ae2,
    0x635f079cd4feff2d, 0xfa70bff293c536be, 0x65829284bd3ee04b, 0x2dd106bb1172fa1e, 0xa6430aba24a75831,
    0xb289025e31424989, 0x44390d8b438e2064, 0xf563e1ae73a4dc74, 0x67ae4a3479cb3040, 0x07ec2096da33977e,
    0xe5eb7c036efae790, 0xdf5a3b20cc14c96d, 0x20fa9ff9c2eef6e1, 0x9a4d5ad02325db5a, 0xf80a4e0211bd4aa5,
    0x1996f4effbd39d2b, 0xbddb1682dfce8686, 0x075f55356a5e356f, 0x569edfb30358f690, 0x643d930e70075339,
    0x912fc78f3704bb2e, 0x8734a28fe9fbe86e, 0xa60cdf78bfe41fe3, 0xfd5cc0c572059b89, 0x40364fbc20fe4edb,
    0xf6f0e1047ff3afb4, 0xf1b43d280feca510, 0xbca3fb814d8b9880, 0x7c4d1d5e3085005f, 0xc971254fa6c14398,
    0x31b98dbabe28b46c, 0xeac98e5c11467847, 0xecdae00fd5940466, 0xf58012eb45408fc6, 0x845d0f029d988240,
    0xcabb8f1cfdda64b3, 0xfe0903f1845bca3c, 0x10efa65a5ffbae8b, 0xdfcf8656104a962d, 0xb547e9259cb1b6e1,
    0x83199cffed1cd1f4, 0x87e398b524e44923, 0x7136e5b5a04552e3, 0xa51edc66fd1d83f3, 0xea450397aacdded9,
    0x60572bb45e329a66, 0xf7464a687ef428ee, 0x44e01ad017aecc20, 0x2c74bafa53489874]
def unN : List ℕ → ℕ → ℕ
  | [], _ => 0
  | t :: T, w => (if w % 2 = 1 then t else 0) ^^^ unN T (w / 2)
def pk8 (c : ℕ) : K := ∑ j : Fin 8, β (c / 2 ^ (8 * j.1)) • xK ^ j.1
lemma pk8_xor (a b) : pk8 (a ^^^ b) = pk8 a + pk8 b := by
  rw [pk8, pk8, pk8, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_smul, Nat.xor_div_two_pow]
  exact congrArg (· • _) (Fin.ext (Nat.xor_mod_two_pow (n := 8)))
lemma pk8_unN (T : List ℕ) (t : K) (h : ∀ i < T.length, pk8 (T.getD i 0) = t * xK ^ i) (w) :
    pk8 (unN T w) = t * io xK T.length w := by
  have z : pk8 0 = 0 := by decide +kernel
  induction T generalizing t w with
  | nil => rw [unN, z]; simp [io]
  | cons a T ih =>
    rw [unN, pk8_xor, ih (t * xK) fun i hi => by simpa [pow_succ', mul_assoc] using h (i + 1) (by simpa),
      List.length_cons, io]
    have := h 0 (by simp)
    split_ifs <;> simp_all [mul_add, mul_assoc]
def unpack (a : E) (j : Fin 16) : B := β (unN unTab (if j.1 < 8 then a.re else a.im).1 / 2 ^ (8 * (j.1 % 8)))
lemma beta_unpack (a : E) : ∑ j, unpack a j • beta j = a := by
  have : ∀ w : K, pk8 (unN unTab w.1) = w := fun w =>
    (pk8_unN unTab 1 (by decide +kernel) _).trans ((one_mul _).trans (io_word w))
  rw [Fin.sum_univ_add (a := 8) (b := 8)]
  ext
  · rw [← this a.re]; simp [unpack, beta, pk8, Fin.sum_univ_eight]
  · rw [← this a.im]; simp [unpack, beta, pk8, Fin.sum_univ_eight]

/-- byte i of two words, least significant first -/
def byte (a : K × K) (i : ℕ) : B := β (if i < 8 then a.1.1 / 256 ^ i else a.2.1 / 256 ^ (i - 8))
def bytes (a : K × K) : (Fin 15 → B) × B := (fun i => byte a i, byte a 15)
lemma bytes_bij : Function.Bijective bytes :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h => by
    have e : ∀ i < 16, (byte a i).1 = (byte b i).1 := fun i hi => congrArg Fin.val <| by
      by_cases q : i < 15
      · exact congrFun (congrArg Prod.fst h) ⟨i, q⟩
      · obtain rfl : i = 15 := by omega
        exact congrArg Prod.snd h
    have := a.1.2; have := a.2.2; have := b.1.2; have := b.2.2
    have := e 0; have := e 1; have := e 2; have := e 3; have := e 4; have := e 5; have := e 6; have := e 7
    have := e 8; have := e 9; have := e 10; have := e 11; have := e 12; have := e 13; have := e 14; have := e 15
    simp only [byte, β] at *
    norm_num at *
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)), by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_K, show Fintype.card B = 256 from rfl]
      norm_num⟩

/-- the words, fields and bits of the page -/
def env : Env E K where
  hW := Nat.card_fin _
  be := beta
  hbe := beta_indep
  un := unpack
  be_un := beta_unpack
  ι := emb8
  pr := { (QuadraticAlgebra.equivProd _ _).symm with map_add' := fun _ _ => rfl }
  pr_smul _ _ _ := rfl
  raw := bytes
  raw_bij := bytes_bij
  low n := {w | w.1 % 2 ^ n = 0}
  hlow n hn := by
    have e : 2 ^ 64 = 2 ^ n * 2 ^ (64 - n) := by rw [← pow_add]; congr 1; omega
    rw [← card_range (2 ^ (64 - n)), ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun w _ => w.1 / 2 ^ n)
      (fun w _ => mem_range.2 (Nat.div_lt_of_lt_mul (w.2.trans_eq e)))
      (fun w v hw hv e => Fin.ext (Nat.ext_div_mod e (hw.trans hv.symm))) fun k hk => ?_
    exact ⟨⟨2 ^ n * k, e ▸ Nat.mul_lt_mul_of_pos_left (mem_range.1 hk) (by positivity)⟩, Nat.mul_mod_right ..,
      Nat.mul_div_cancel_left _ (by positivity)⟩
#print axioms fK_irreducible
#print axioms word
#print axioms env
end AesLineSignature
