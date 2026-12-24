import Theorems.Rfc8645
import Theorems.Rfc8645Second.Mathematics

/-! The two texts of RFC 8645 agree on the notation and on external re-keying. A string of the first is `bitsMsb`
of a string of the second. The first has preconditions where the second refuses, so a theorem says that there is a
result exactly if the precondition holds, and that it is the same. -/
namespace Standards.Rfc8645Second.Agree
open Mathematics
variable {s m n k : ℕ}

theorem getElem_bits (X : V s) (i : ℕ) (h : i < s) : (bitsMsb X)[i] = X.getMsbD i := by
  simp [BitVec.getMsbD, h, ← BitVec.getLsbD_eq_getElem]

attribute [-simp] getElem_bitsMsb
attribute [local simp] getElem_bits getMsbD_piece getMsbD_join

/-- A cipher on strings of the first text. -/
def lift (E : V k → V n → V n) : Rfc8645.Cipher n k :=
  fun K X => bitsMsb (E (.ofNat k (int K)) (.ofNat n (int X)))

theorem lift_bits (E : V k → V n → V n) (K X) : lift E (bitsMsb K) (bitsMsb X) = bitsMsb (E K X) := by
  simp [lift, int, natOfBitsMsb_bitsMsb]

theorem lift_surjective : Function.Surjective (lift (n := n) (k := k)) := fun E =>
  ⟨fun K X => .ofNat n (int (E (bitsMsb K) (bitsMsb X))), by funext K X; simp [lift, int, bitsMsb_natOfBitsMsb]⟩

theorem xor (X Y : V s) : bitsMsb (X ^^^ Y) = bitsMsb X ^^^ bitsMsb Y := by ext; simp

theorem MSB (i : ℕ) (X : V s) (h) : bitsMsb (MSB i X h) = Standards.MSB i (bitsMsb X) := by
  ext j hj; simp [Rfc8645Second.MSB, hj]

theorem LSB (i : ℕ) (X : V s) (h) : bitsMsb (LSB i X h) = Standards.LSB i (bitsMsb X) := by
  ext j hj
  simp [Rfc8645Second.LSB, BitVec.getMsbD, hj, show i - 1 - j < i by omega, show s - i + j < s by omega,
    show s - 1 - (s - i + j) = i - 1 - j by omega, -BitVec.getLsbD_eq_getElem]

theorem Inc (c : ℕ) (X : V s) (h) : bitsMsb (Inc c X h) = Rfc8645.Inc c (bitsMsb X) h := by
  have low : int (Standards.LSB c (bitsMsb X)) = X.toNat % 2 ^ c := by
    rw [← LSB c X h, int, natOfBitsMsb_bitsMsb]; rfl
  have ⟨high, low'⟩ := toNat_advance h X 1
  ext i hi
  simp only [Sp80038d.inc, Vector.getElem_cast, Vector.getElem_append, getElem_MSB, Vector.getElem_toList, binary,
    getElem_bits, BitVec.getMsbD, ← BitVec.testBit_toNat, BitVec.toNat_ofNatLT, hi, decide_true, Bool.true_and]
  split
  · have := congrArg (·.testBit (s - 1 - i - c)) high
    simp only [Nat.testBit_div_two_pow, show s - 1 - i - c + c = s - 1 - i by omega] at this
    exact this
  · rw [val_mod, low, decide_eq_true (by omega), show c - 1 - (i - (s - c)) = s - 1 - i by omega]
    norm_cast
    rw [Int.toNat_natCast, Nat.mod_add_mod, ← low', Nat.testBit_mod_two_pow, decide_eq_true (by omega)]; rfl

theorem counter (c : ℕ) (X : V s) (h) (j : ℕ) : bitsMsb (advance c X j) = Rfc8645.counter c (bitsMsb X) j h := by
  rw [advance_eq h]
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Inc, ih]; rfl

theorem join [NeZero n] {b : ℕ} (G : ℕ → V n) (G' : Vector (Rfc8645.V n) b) (e : ∀ i h, G'[i]'h = bitsMsb (G i)) (h) :
    bitsMsb (join s G) = Standards.MSB s G'.flatten h := by
  ext i hi; simp [e, hi]

/-! ## 5 External re-keying -/

theorem Explicit (L : ℕ) (M : ℕ → Bits) (q : ℕ) : Explicit L (fun i => len(M (i + 1))) q ↔ Rfc8645.Explicit L M q := by
  simp [Rfc8645Second.Explicit, Rfc8645.Explicit, Rfc8645.total, Rfc8645.map_between fun i => len(M i), add_comm 1]

theorem implicit (L m q : ℕ) [NeZero m] : Implicit L m q ↔ q = Rfc8645.implicit L m := by
  rw [implicit_iff _ _ _ (NeZero.pos m), Nat.floor_div_eq_div]; rfl

theorem firstSection (L N : ℕ) (M : ℕ → Bits) (q : ℕ) : ExplicitInternal L N (fun i => len(M (i + 1))) q ↔
    Rfc8645.Explicit L (Rfc8645.firstSection N <| M ·) q := by
  simp [← Explicit, ExplicitInternal, Rfc8645.firstSection, min_comm]

variable (B : Cipher) (K : V B.k)

private theorem output (j h) : lift B.E (bitsMsb K) (binary j _ h) = bitsMsb (B.output K j) := by
  rw [binary, lift_bits, BitVec.ofNatLT_eq_ofNat]; rfl

theorem ExtParallelC (t : ℕ) (Y) : ExtParallelC B K t = .ok Y ↔
    ∃ h, bitsMsb Y = Rfc8645.ExtParallelC (lift B.E) (bitsMsb K) t h := by
  simp only [Rfc8645Second.ExtParallelC, Rfc8645.ExtParallelC, bind_eq, require_eq, pure_eq, exists_const,
    ← Rfc8645.ceilDiv_le_iff]
  have := B.octets
  refine ⟨fun ⟨h, e⟩ => ⟨by bound, ?_⟩, fun ⟨h, e⟩ => ⟨h.2, ?_⟩⟩ <;>
    rw [← join (B.output K) _ (by simp [output])] at *
  exacts [e ▸ rfl, (bitsMsb_inj e).symm]

theorem ExtSerialC (i : ℕ) (Y) : ExtSerialC B K i = .ok Y ↔
    ∃ h, bitsMsb Y = Rfc8645.ExtSerialC (lift B.E) (bitsMsb K) (i + 1) ⟨by omega, h⟩ := by
  have main (h) : Rfc8645.ExtSerialC (lift B.E) (bitsMsb K) (i + 1) ⟨by omega, h⟩ = bitsMsb (serial
      (fun K => Rfc8645Second.join _ fun j => B.output K (ceilDiv B.k B.n + j)) (Rfc8645Second.join _ <| B.output ·) K i) := by
    have : Nat.repeat (Rfc8645.ExtSerialC.next (lift B.E) · h) i (bitsMsb K) = bitsMsb (Nat.repeat
        (fun K => Rfc8645Second.join _ fun j => B.output K (ceilDiv B.k B.n + j)) i K) := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Nat.repeat, ih]; exact (join _ _ (by simp [output]) _).symm
    simp only [Rfc8645.ExtSerialC, Sp80038a.term, Rfc8645.getElem_chain, Nat.add_sub_cancel, this]
    exact (join (B.output _) _ (fun i hi => (Vector.getElem_ofFn hi).trans (output ..)) _).symm
  simp only [Rfc8645Second.ExtSerialC, bind_eq, require_eq, pure_eq, exists_const]
  have octets : Rfc8645.Octets B.n B.k := ⟨B.octets.2.1, B.octets.1⟩
  exact ⟨fun ⟨h, e⟩ => ⟨⟨octets, h⟩, by rw [main ⟨octets, h⟩, e]⟩,
    fun ⟨h, e⟩ => ⟨h.2, (bitsMsb_inj (e.trans (main h))).symm⟩⟩

/-- The first text gives keys and lengths in bits. -/
theorem HKDF_Expand (H : Hash) (K label : Bytes) (K' : Rfc8645.V k) (e : K'.toList = bitsOfBytesMsb K) {L l : ℕ}
    (hL : L = 8 * l) (h h₁ h₂) :
    (Rfc8645.HKDF_Expand H K' label L h).toList = bitsOfBytesMsb (Rfc5869.HKDF_Expand H K label l h₁ h₂) := by
  have (P : Bytes) (l' : ℕ) (h₃ h₄) (e : P = K) (e' : l' = l) :
      (Rfc5869.HKDF_Expand H P label l' h₃ h₄).toList = (Rfc5869.HKDF_Expand H K label l h₁ h₂).toList := by
    subst e e'; rfl
  rw [Rfc8645.HKDF_Expand, toList_first, this _ _ _ _ (bitsOfBytesMsb_inj (by
    rw [bitsOfBytesMsb_bytesOfBitsMsb, ← e]; rfl)) (by omega), List.take_of_length_le (by simp [hL])]

theorem Expandable (H : Hash) (label : Bytes) : Rfc8645.Expandable H k label k ↔
    ∃ κ, ∃ sizes, k = 8 * κ ∧ ∃ l : Expansion.Label ⟨H, κ, sizes⟩, l.val = label :=
  ⟨fun h => ⟨k / 8, by omega, by omega, ⟨label, h.2.2.2.2⟩, rfl⟩, by
    rintro ⟨κ, sizes, rfl, l, rfl⟩; have := l.2; simp at *; omega⟩

variable (F : Expansion) (S : F.Key) (S' : Rfc8645.V (8 * F.κ)) (e : S'.toList = bitsOfBytesMsb S)
include e

theorem ExtParallelH (label : F.Label) (t : ℕ) (Y) : ExtParallelH F label S t = .ok Y ↔
    ∃ h, bitsOfBytesMsb Y = Rfc8645.ExtParallelH F.H label S' t h := by
  have := F.sizes; have := label.2
  have eight : t * (8 * F.κ) = 8 * (t * F.κ) := by ac_rfl
  unfold Rfc8645Second.ExtParallelH Rfc8645.ExtParallelH
  dsimp only
  split
  · rw [Except.ok.injEq, exists_prop_of_true (by simp [eight]; omega),
      HKDF_Expand _ _ _ _ e eight _ (by simp; omega) (by simp; omega)]
    exact ⟨by rintro rfl; rfl, fun e => Vector.toList_inj.1 (bitsOfBytesMsb_inj e).symm⟩
  · simp only [reduceCtorEq, false_iff, not_exists, eight]; omega

theorem withEntropy (label : F.Label) (h) :
    bitsOfBytesMsb (F.derive label S) = Rfc8645.withEntropy F.H S' label h :=
  (HKDF_Expand _ _ _ _ e rfl h (by have := F.sizes; simp; omega) _).symm

theorem ExtSerialH (label1 label2 : F.Label) (i : ℕ) (Y) : ExtSerialH F label1 label2 S i = .ok Y ↔
    ∃ h, bitsOfBytesMsb Y = Rfc8645.ExtSerialH F.H label1 label2 S' (i + 1) h := by
  have ok (l : F.Label) := (Expandable F.H l).2 ⟨_, F.sizes, rfl, l, rfl⟩
  have : (Nat.repeat (Rfc8645.HKDF_Expand F.H · label2 _ (ok _)) i S').toList =
      bitsOfBytesMsb (Nat.repeat (F.derive label2) i S).toList := by
    induction i with
    | zero => exact e
    | succ i ih => exact (withEntropy F _ _ ih label2 _).symm
  have := withEntropy F _ _ this label1 (ok _)
  simp only [Rfc8645Second.ExtSerialH, Rfc8645.ExtSerialH, bind_eq, require_eq, pure_eq, exists_const, serial,
    Sp80038a.term, Rfc8645.getElem_chain, Nat.add_sub_cancel]
  exact ⟨fun h => ⟨⟨by omega, Subtype.val_injective.ne h.1, ok _, ok _⟩, h.2 ▸ this⟩, fun ⟨h, e⟩ =>
    ⟨fun l => h.2.1 (congrArg _ l), Vector.toList_inj.1 (bitsOfBytesMsb_inj (this.trans e.symm))⟩⟩

omit e
variable {Key : Type} (W : ℕ → ℕ) [∀ j, NeZero (W j)] (KDF : ℕ → Key → ℕ → Key)

/-- The levels 1 to `h`. -/
def levels (W : ℕ → ℕ) (KDF : ℕ → Key → ℕ → Key) (h : ℕ) : List (Level Key) :=
  (List.range h).map fun j => ⟨W (j + 1), KDF (j + 1)⟩

omit [∀ j, NeZero (W j)] in
theorem product (h : ℕ) : width (levels W KDF h) = Rfc8645.product W 1 h := by
  rw [Rfc8645.product, Rfc8645.map_between]; simp [width, levels, Function.comp_def, add_comm 1]

theorem node (K : Key) (h w : ℕ) : node K (levels W KDF h).reverse w = Rfc8645.node W KDF K h (w + 1) := by
  induction h generalizing w with
  | zero => rfl
  | succ h ih =>
    have := NeZero.pos (W (h + 1))
    rw [Rfc8645.node, ceilDiv, show w + 1 + (W (h + 1) - 1) = w + W (h + 1) by omega, Nat.add_div_right _ this, ← ih]
    simp [levels, List.range_succ, Rfc8645Second.node]

theorem ExtKeyTree (K : Key) (h : ℕ) (i) : ExtKeyTree (levels W KDF h) K i =
    Rfc8645.ExtKeyTree W KDF h K (i + 1) ⟨by omega, product W KDF h ▸ i.isLt⟩ := by
  rw [Rfc8645.ExtKeyTree_eq_node, ← node]; rfl

theorem threeLevels (KDF : Key → String → ℕ → Key) (W : ℕ) :
    threeLevels KDF W = levels (fun _ => W) (fun j K => KDF K s!"level{j}") 3 := rfl

end Standards.Rfc8645Second.Agree
