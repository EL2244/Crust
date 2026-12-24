import ThreeXors.PublicKeys.PathHiding.GarblingTheObfuscator

/-! # The components of the encoding

The abstract components of `NodeProgramAndEncoding` are built (`Kit.system`) from generators, an obfuscator for node
programs, and two programmable circuits: the inner one computes a garbled gate, and the outer one computes the
obfuscator. They are perfectly correct (`Kit.exact`), and they are secure if the generators and the obfuscator are
(`Kit.secure`). -/

open scoped Classical

section
noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Path.Pass

open Garble

variable {n s : ℕ} {ε : ℝ} {H P Y Γ : Type} [Bits H] [Bits P] [Bits Y] [AddCommGroup Y] [LinearBits Y] [Fintype Γ]
  {pad : V n → Pads n Γ} {N : Net (Idx H) (Idx P) Γ (Idx Y)} {f : (Idx H → F2) → (Idx P → F2) → Idx Y → F2}
  {F : H → P → Y} (h : N.Computes f) (eq : ∀ x p, f (bits x) (bits p) = bits (F x p))
include h eq

/-- Correctness of garbling (Lemma 12.40(a)), for a circuit that computes `F` on the bits of its arguments. -/
theorem evaluate_garble_bits (ω : Coins n Γ) (x : H) (T : Idx P → F2 → Pads n Γ) (p : P) :
    (bitsEquiv Y).symm (evaluate pad N (bits p) (fun c => T c (bits p c)) (garble pad N ω (bits x) T)) = F x p := by
  rw [evaluate_garble pad _ h, eq]
  exact (bitsEquiv Y).symm_apply_apply _

omit [AddCommGroup Y] [LinearBits Y] in
/-- Hidden inputs with the same value at `p` have indistinguishable garblings, if the pads that `p` does not select are
uniform. By Lemma 12.40(b), both are close to the same simulation. -/
theorem garble_bits_indist [DecidableEq Γ] (secure : Pseudorandom s ε pad) (x x' : H) (p : P) (act : Idx P → Pads n Γ)
    (same : F x p = F x' p) :
    (law fun q : Coins n Γ × _ => garble pad N q.1 (bits x) (plant₂ act (bits p) q.2)) ≈[s, 2 * Fintype.card Γ * ε]
      law fun q : Coins n Γ × _ => garble pad N q.1 (bits x') (plant₂ act (bits p) q.2) := by
  have one := garble_indist (bits p) act h secure (bits x)
  have two := garble_indist (bits p) act h secure (bits x')
  rw [eq, ← same, ← eq] at two
  exact (one.trans two.symm).mono le_rfl (by rw [mul_assoc, two_mul])

end Pke.Path.Pass
end
end

noncomputable section

set_option synthInstance.maxSize 8192

namespace Pke.Path.Pass

open Garble

variable {n u w σ o b : ℕ} {Γ : Type}

/-- What the outer garbling needs: the generators, the tree program and its depth, and an address for each bit of the
data of a node. -/
structure Base (n u w σ o : ℕ) : Type extends Generators n, Program (V σ) (V o) where
  depth : ℕ
  /-- The hidden input of the obfuscator's circuit that holds each bit of the data. -/
  place : Idx (Short n u w (V σ) (V o) (Key n u w)) → V w

/-- The tree program and its depth, with the tree of keys as the puncturable function. -/
def Base.frame (B : Base n u w σ o) : Frame n u w (V σ) (V o) (Key n u w) :=
  { B.toProgram, keys B.double with depth := B.depth }

/-- One garbled gate of the obfuscator, run on the data of the child with the seed `ζ`. -/
noncomputable def Base.piece (B : Base n u w σ o) (ζ : Seed n u (V σ) (Key n u w)) : V w → Wiring w → Piece n :=
  B.toGenerators.piece B.place (B.frame.normal ζ.1 ζ.2.1 ζ.2.2.1) ζ.2.2.2

/-- The hidden inputs of the inner circuit. -/
abbrev Hid (n u w σ : ℕ) : Type := Hidden n u w (V σ) (Key n u w) (Piece n)

/-- All that the node program needs. To the base it adds the inner circuit, with the gates `Γ`, and the generators for
the labels and for garbling this circuit. -/
structure Kit (n u w σ o : ℕ) (Γ : Type) : Type extends Base n u w σ o where
  /-- Expands a key into the two labels of each cell. -/
  lab : V n → Cell (Wiring w) (Piece n) → F2 → V n
  /-- Expands a label into two pads for each child: one masks a label of the child, and one serves in an inner
  garbling. -/
  pad : V n → F2 → V n × Pads n Γ
  /-- Expands a key into the coins of an inner garbling. -/
  innerCoins : V n → Coins n Γ
  /-- Expands the key of a gate of the inner circuit into its pad. -/
  innerPads : V n → Pads n Γ
  /-- The inner circuit. -/
  net : Net (Idx (Hid n u w σ)) (Cell (Wiring w) (Piece n)) Γ (Idx (Piece n))

/-- A garbling of the inner circuit. -/
abbrev Inner (n : ℕ) (Γ : Type) : Type := Garbled n Γ (Idx (Piece n))

/-- The data of a node program. -/
abbrev Data (n u w σ o : ℕ) (Γ : Type) : Type := Datum n u w (V σ) (V o) (Key n u w) (Wiring w) (Piece n) (Inner n Γ)

/-- An output of a node program. -/
abbrev Value (n w o : ℕ) (Γ : Type) : Type := Entry n (Cell (Wiring w) (Piece n)) (Inner n Γ) (V o)

/-- An obfuscator for node programs that outputs `b` bits, with a programmable circuit for it whose gates have addresses
of `w` bits. -/
structure Maker (n u w σ o b : ℕ) (Γ : Type) : Type where
  /-- Obfuscates the node program with the given data. It has one coin for each address. -/
  obf : Data n u w σ o Γ → (V w → F2) → V b
  /-- Runs an obfuscated node program. -/
  eval : V b → F2 × Group u w → Value n w o Γ
  /-- The circuit of `obf`, whose hidden inputs are the data and the coins. -/
  net : Net (F2 × V w) F2 (V w) (Fin b)

namespace Kit
variable [Fintype Γ] (K : Kit n u w σ o Γ) (M : Maker n u w σ o b Γ)

/-- The components from which the node program is built. -/
noncomputable def parts :
    Parts n u w (V σ) (V o) (Key n u w) (Wiring w) (Piece n) (Pads n Γ) (Coins n Γ) (Inner n Γ) where
  toFrame := K.frame
  lab := K.lab
  pad := K.pad
  coin := K.innerCoins
  mask := K.mask
  piece := K.toBase.piece
  garble ω h := garble K.innerPads K.net ω (bits h)
  evaluate y p r := (bitsEquiv _).symm (evaluate K.innerPads K.net y p r)

/-- The system assembled from the parts of the node program and the obfuscator. -/
noncomputable def system : System n u w (V σ) (V o) (Key n u w) (Wiring w) (Piece n) (Pads n Γ) (Coins n Γ)
    (Inner n Γ) (V b) (V w → F2) ((V w → Label n) × (Row (V w) → Label n)) where
  toParts := K.parts
  obf := M.obf
  eval := M.eval
  wiring := wiring M.net
  kids k := (K.seed k).1
  coins k := K.coins (K.seed k).2.1
  unpack := K.unpack M.net
  sim := K.sim M.net

/-- The inner circuit computes `choose`. -/
def Fits : Prop := ∃ f, K.net.Computes f ∧ ∀ h p, f (bits h) (bits p) = bits (choose K.toBase.piece h p)

/-- The obfuscator `M` suits the kit: it is perfectly correct on the node programs, and its circuit computes it on all
data without an override. Also, every depth fits in `u` bits. -/
structure Serves : Prop where
  depth_lt : K.depth < 2 ^ u
  eval : ∀ Δ ρ, M.eval (M.obf Δ ρ) = K.parts.program Δ
  net : ∃ f, M.net.Computes f ∧ ∀ D ρ, f (source K.place D ρ) 0 = M.obf (D, 0) ρ

/-- Every generator is pseudorandom. -/
structure Secure (s : ℕ) (ε : ℝ) : Prop extends K.toGenerators.Secure s ε where
  lab : Pseudorandom s ε K.lab
  pad : Pseudorandom s ε K.pad
  innerCoins : Pseudorandom s ε K.innerCoins
  innerPads : Pseudorandom s ε K.innerPads

/-- The number `c` bounds the circuit sizes and the lengths. -/
structure Small (c : ℕ) : Prop extends K.toGenerators.Small c where
  normal : ∀ i a k, HasCirc (K.frame.normal i a k) c
  short : len (Short n u w (V σ) (V o) (Key n u w)) + Fintype.card Γ + u + w ≤ c

variable {K M} (fits : K.Fits) (serves : K.Serves M)
include fits serves

/-- The components are perfectly correct. -/
theorem exact : (K.system M).Exact := by
  obtain ⟨f, hf, eq⟩ := fits
  obtain ⟨g, hg, eq'⟩ := serves.net
  exact ⟨serves.depth_lt, serves.eval, evaluate_garble_bits hf eq, fun i a k σ =>
    (Generators.unpack_piece hg _ _ σ).trans (eq' _ _)⟩

/-- The components are secure if the generators are pseudorandom and the obfuscator is secure on node programs. The
largest loss is that of the outer garbling. -/
theorem secure {s s' c : ℕ} {ε : ℝ} (h : K.Secure s ε) (small : K.Small c)
    (obf : ∀ Δ Δ', K.parts.program Δ = K.parts.program Δ' → law (M.obf Δ) ≈[s, ε] law (M.obf Δ'))
    (le : 27000 * (s' + 1) * 4 ^ w * (c + 1) ^ 3 ≤ s) :
    (K.system M).Secure s' (100 * 4 ^ w * (c + 4) * ε) := by
  classical
  obtain ⟨f, hf, eq⟩ := fits
  obtain ⟨g, hg, eq'⟩ := serves.net
  have short := small.short
  -- Each reduction, except that for the outer garbling, has size at most 4 (s' + 1) (c + 1)².
  have size {t : ℕ} (ht : t ≤ 4 * (s' + 1) * (c + 1) ^ 2) : t ≤ s :=
    ht.trans (le_trans (Nat.mul_le_mul (le_mul_of_le_of_one_le (by omega) (Nat.one_le_pow _ _ (by omega)))
      (Nat.pow_le_pow_right c.succ_pos (by omega))) le)
  have less : s' ≤ s := size (le_mul_of_le_of_one_le (by omega) (Nat.one_le_pow _ _ c.succ_pos))
  -- The loss of the outer garbling bounds all the other losses.
  have loss {a : ℕ} (ha : a ≤ 100 * 4 ^ w * (c + 4)) : a * ε ≤ 100 * 4 ^ w * (c + 4) * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast ha) h.double.nonneg
  have few {a : ℕ} (ha : a ≤ 2 * (c + 4)) : a * ε ≤ 100 * 4 ^ w * (c + 4) * ε :=
    loss (ha.trans (Nat.mul_le_mul_right _ (le_mul_of_le_of_one_le (by omega) (Nat.one_le_pow _ _ (by omega)))))
  have one : ε ≤ 100 * 4 ^ w * (c + 4) * ε := by simpa using few (a := 1) (by omega)
  refine ⟨fun Δ Δ' same => (obf Δ Δ' same).mono less one, fun g => ?_, h.lab.mono less one, h.pad.mono less one,
    h.innerCoins.mono less one, ?_, fun x x' p act same => ?_, fun i a k => ?_⟩
  -- The puncturable function.
  · refine (punc_indist h.double small.double (size ?_) g).mono le_rfl ?_
    · have : (u + w) * c ≤ c * c := Nat.mul_le_mul_right c (by omega)
      nlinarith
    · exact_mod_cast few (a := 2 * (u + w)) (by omega)
  -- The masks.
  · refine (Generators.pseudorandom_mask h.toSecure small.toSmall (size ?_)).mono le_rfl ?_
    · have : (2 * s' + 1) * ((w + 1) * c) ≤ (2 * s' + 1) * ((c + 1) * c) := by gcongr; omega
      nlinarith
    · exact_mod_cast loss (a := 2 ^ w * (w + 1))
        (Nat.mul_le_mul (le_mul_of_one_le_of_le (by omega) (Nat.pow_le_pow_left (by omega) w)) (by omega))
  -- The inner garbling.
  · refine (garble_bits_indist hf eq h.innerPads x x' p act same).mono less ?_
    exact_mod_cast few (a := 2 * Fintype.card Γ) (by omega)
  -- The outer garbling.
  · have pieces := Generators.piece_indist hg h.toSecure small.toSmall K.place (small.normal i a k) (by omega)
      (s' := s') (le_trans ?_ le)
    · simp only [eq'] at pieces
      refine pieces.mono le_rfl ?_
      exact_mod_cast loss (a := 100 * 4 ^ w * (w + 4)) (Nat.mul_le_mul_left _ (by omega))
    · calc _ ≤ 1000 * (s' + 1) * 4 ^ w * (3 * (c + 1)) ^ 3 := by gcongr; omega
        _ = _ := by ring

end Kit

end Pke.Path.Pass
