import EitherKEM.Specified.Polynomial
import ShannonKEM.Specification.Fields.SlotCode
/-!
# The specified message decoder is a small circuit

The circuit stores the distance from the received bits to the codeword of each slot. From these it adds up the distance
for every pair of symbols in every block. Then it decodes the two polynomials, one after the other.
-/
noncomputable section
namespace EitherKEM.Specified
open Complexity Circuits Circuits.Shannon Finset ShannonKEM.Slots
open ShannonKEM (Bit flat toNumber)
open ShannonKEM.ReedSolomon (Symbol val)
variable {α : Type} [Wired α] {C : MessageCode} {W T : α → ℕ → ℕ → Bit} {y : α → ℕ → Bit} {m : ℕ}

/-- The limits for which the gates are counted. -/
abbrev ModestCode (C : MessageCode) : Prop :=
  Modest C.first C.n ∧ Modest C.second C.n ∧ C.first.h ≤ 8 ∧ C.b = 8 ∧ C.G = 6 ∧ C.l ≤ 2 ^ 7

/-- The bits that the decoder reads of the masks, of the decoding table and of the received string are on wires. -/
structure OnWires (W T : α → ℕ → ℕ → Bit) (y : α → ℕ → Bit) : Prop where
  masks : ∀ s < 2 ^ 15, ∀ p < 2 ^ 7, IsProj (W · s p)
  table : ∀ s < 2 ^ 15, ∀ p < 2 ^ 7, IsProj (T · s p)
  received : ∀ p < 2 ^ 14, IsProj (y · p)

theorem OnWires.blockStream (wired : OnWires W T y) (modest : ModestCode C) (i : Fin C.n) {p : ℕ} (early : p < 2 ^ 7) :
    IsProj fun x => C.blockStream (W x) i p :=
  wired.masks _ (by rw [modest.2.2.2.1, modest.2.2.2.2.1]; omega) p early

/-- The products of all symbols by a multiplier. -/
theorem hasCirc_products {F : ShannonKEM.ReedSolomon.Level} (size : 7 ≤ F.h ∧ F.h ≤ 16) {S : α → ℕ → Bit}
    (wired : ∀ p < 32, IsProj (S · p)) : HasCirc (fun x => times F (toNumber (S x) 32)) (2 ^ 38) := by
  have lower := Nat.pow_le_pow_right two_pos size.1
  have upper := Nat.pow_le_pow_right two_pos size.2
  have length := Nat.mul_le_mul upper size.2
  have first (p : ℕ) : IsProj fun x => S x (p % 32) := wired _ (Nat.mod_lt _ (by decide))
  refine (((hasNumber_remainder first (q := 2 ^ F.h - 1) (by omega) 32).table
    fun g (a : Symbol F.h) => ShannonKEM.ReedSolomon.mul F.poly (1 + g) a).mono ?_).congr fun x => ?_
  · simp only [len_fun, len_F2, Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_one]
    omega
  · refine congrArg (times F) (sum_congr rfl fun p early => ?_)
    simp only [Nat.mod_eq_of_lt (mem_range.1 early)]

/-- The distance between the received bits of component `j` and the codeword of its slot `σ`. -/
def slotDistance (C : MessageCode) (W T : ℕ → ℕ → Bit) (y : ℕ → Bit) (j : ℕ) (σ : Symbol C.b) : ℕ :=
  #{p : Fin C.l | T (2 ^ C.b * j + val σ) p + W (2 ^ C.b * j + val σ) p ≠ y (j * C.l + p)}

theorem hasNumber_slotDistance (wired : OnWires W T y) (modest : ModestCode C) {j : ℕ} (few : j < 120)
    (σ : Symbol C.b) : HasNumber 8 (fun x => slotDistance C (W x) (T x) (y x) j σ) (2 ^ 13) := by
  obtain ⟨-, -, -, byte, -, short⟩ := modest
  have slot : 2 ^ C.b * j + val σ < 2 ^ 15 := by
    have := (val_eq_num σ).trans_lt (num_lt _)
    generalize val σ = v at *
    rw [byte] at *
    omega
  have start := Nat.mul_le_mul few.le short
  have differs (p : Fin C.l) := Decides.eq_const (HasCirc.op (fun u v => if u ≠ v then 1 else 0)
    (IsProj.op (· + ·) (wired.table _ slot p (by omega)) (wired.masks _ slot p (by omega)))
    ((wired.received (j * C.l + p) (by omega)).hasCirc (s := 0))) 1
  exact (HasNumber.count differs 7 (by simpa using short)).weaken le_rfl (by simp; omega) fun x => by
    simp [slotDistance]

/-- **All distances**, for every block and every pair of symbols. -/
theorem finds_distances (wired : OnWires W T y) (modest : ModestCode C) :
    Finds (fun x (D : Fin C.n → Symbol C.first.h → Symbol C.second.h → Fin 11 → F2) =>
      ∀ i a e, num (D i a e) = C.distance (W x) (T x) (y x) i a e) (2 ^ 45) := by
  have six : C.G = 6 := by omega
  have blocks : Fintype.card (Fin C.n) ≤ 20 := by simp; omega
  have products (F : ShannonKEM.ReedSolomon.Level) (fits : Modest F C.n) (start : ℕ) (early : start ≤ 64) :=
    hasCirc_table (v := fun x (i : Fin C.n) => times F (toNumber (fun p => C.blockStream (W x) i (start + p)) 32))
      (fun i => hasCirc_products (by omega) fun p _ => wired.blockStream modest i (by omega)) blocks
  have slots (q : Fin C.n × Fin C.G × Symbol C.b) := hasNumber_slotDistance wired modest (j := q.1 * C.G + q.2.1)
    (by have : q.1 * C.G = q.1 * 6 := congrArg _ six; omega) q.2.2
  refine (Finds.store ((products _ modest.1 32 (by decide)).prodMk (products _ modest.2.1 64 le_rfl))
    fun X _ e input products => Finds.storeNumbers (N := 2 ^ 15) (t := 20 * (2 ^ 8 * (2 ^ 16 * 2 ^ 16)))
      (fun q => (slots q).comp_proj input) (by simp [six, modest.2.2.2.1]; omega)
      fun Y _ e' input' slots => ?_).mono (by decide)
  have distance (i : Fin C.n) (a b) :
      HasNumber 11 (fun x => C.distance (W (e (e' x))) (T (e (e' x))) (y (e (e' x))) i a b) (2 ^ 16) := by
    have first := isProj_at (isProj_at (products.comp input').fst i) a
    have second := isProj_at (isProj_at (products.comp input').snd i) b
    have selected (c : ℕ) {u : Y → Symbol C.first.h} {v : Y → Symbol C.second.h} (hu : IsProj u) (hv : IsProj v) :
        HasCirc (fun x => slot C.b C.p (u x) (v x) c) (2 ^ 9) :=
      (hasCirc_evalAt _ _ (.pi fun _ => .pi fun _ => .ite _ (isProj_bitAt hv _) (isProj_bitAt hu _))).mono
        (by rw [modest.2.2.2.1]; decide)
    exact (HasNumber.sum (fun c : Fin C.G => hasNumber_lookup (fun σ => slots (i, c, σ)) (selected c first second)
      modest.2.2.2.1.le) 3 (by simp [six])).weaken le_rfl (by simp [six]) fun _ => rfl
  exact ⟨_, hasCirc_table (fun i => hasCirc_table (fun a => hasCirc_table (fun b => (distance i a b).circuit)
    (card_strings_le modest.2.1.1.1)) (card_strings_le modest.2.2.1)) blocks, fun x i a b => (distance i a b).num_bin x⟩

/-- The least of the distances for one symbol of the first polynomial. -/
theorem hasNumber_minimum {h : ℕ} (short : h ≤ 16) {D : α → Symbol h → Fin 11 → F2} (stored : IsProj D) :
    HasNumber 11 (fun x => ⨅ e, num (D x e)) (2 ^ 16 * 77) := by
  obtain ⟨nearest, circuit, least⟩ := finds_least (c := 11) univ_nonempty
    (fun e _ => (isProj_at stored e).hasCirc (s := 0)) (.wires IsProj.id) (by simp)
  refine (HasNumber.of_digits circuit).weaken le_rfl (Nat.mul_le_mul_right _ (card_strings_le short)) fun x => ?_
  obtain ⟨⟨e, -, found⟩, least⟩ := least x
  rw [found] at least ⊢
  exact le_antisymm (ciInf_le' _ e) (le_ciInf fun b => least b (mem_univ b))

/-- Clip the distances, and choose a polynomial. -/
theorem finds_polynomial {F : ShannonKEM.ReedSolomon.Level} {n : ℕ} (field : ShannonKEM.ReedSolomon.Whole F.h F.poly)
    (points : F.Apart n) (modest : Modest F n) {d : α → Fin n → Symbol F.h → ℕ} {pad : α → Fin n → Symbol F.h}
    (distances : ∀ i a, HasNumber 11 (d · i a) (2 ^ 16 * 77)) (pads : IsProj pad) :
    Finds (fun x => F.Chooses (fun i a => max F.lo (min F.clip (d x i a))) (pad x))
      (2 ^ 43 + 2 ^ 45 + patternCount F n * 2 ^ 27) := by
  have few : Fintype.card (Fin n × Symbol F.h) ≤ 20 * 2 ^ 16 := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul modest.1.2.2 (card_strings_le modest.1.1)
  exact (Finds.storeNumbers (fun q : Fin n × Symbol F.h => (distances q.1 q.2).map (b := 10)
    (fun v => max F.lo (min F.clip v)) fun _ => by omega) few fun X _ e input metrics =>
      finds_chosen field points modest (fun i a => metrics (i, a)) (pads.comp input)).mono (by omega)

/-- A message is the coefficients of its two polynomials, written in a row. -/
theorem exists_message (length : m = C.first.h * C.first.k + C.second.h * C.second.k) :
    ∃ message : _ × _ → Fin m → Bit, IsProj message ∧
      ∀ c, C.firstPolynomial (message c) = c.1 ∧ C.secondPolynomial (message c) = c.2 := by
  have inside {h k : ℕ} (j : Fin k) (p : Fin h) : h * j + p < h * k :=
    (Nat.add_lt_add_left p.2 _).trans_le (Nat.mul_le_mul_left h j.2)
  have entry {h k : ℕ} (c : Fin k → Symbol h) (j : Fin k) (p : Fin h) : flat c (h * j + p) = c j p := by
    simp [flat, Nat.mul_add_div p.pos, Nat.div_eq_of_lt p.2, Nat.mod_eq_of_lt p.2]
  refine ⟨fun c p => if p < C.first.h * C.first.k then flat c.1 p else flat c.2 (p - C.first.h * C.first.k),
    .pi fun _ => .ite _ (isProj_flat IsProj.id.fst _) (isProj_flat IsProj.id.snd _), fun c => ⟨?_, ?_⟩⟩ <;>
    funext j p <;> have := inside j p <;> refine (dite_eq_left (by omega)).trans ?_ <;> simp [this, entry]

/-- **The specified decoder** takes 2^27 gates for each test pattern, and 2^47 for everything else. -/
theorem finds_message (fields : C.Fit) (modest : ModestCode C)
    (length : m = C.first.h * C.first.k + C.second.h * C.second.k) (wired : OnWires W T y) :
    Finds (fun x (μ : Fin m → Bit) => C.DecodesTo (W x) (T x) (y x) μ)
      (2 ^ 47 + (patternCount C.first C.n + patternCount C.second C.n) * 2 ^ 27) := by
  obtain ⟨-, ⟨points₁, points₂⟩, field₁, field₂, -⟩ := fields
  obtain ⟨message, written, polynomials⟩ := exists_message length
  obtain ⟨D, circuit, distances⟩ := finds_distances wired modest
  refine (Finds.store (t := 3 * 2 ^ 45 + (patternCount C.first C.n + patternCount C.second C.n) * 2 ^ 27) circuit
    fun X _ e input stored => ?_).mono (by omega)
  have pad (i : Fin C.n) {p : ℕ} (early : p < 2 ^ 7) := (wired.blockStream modest i early).comp input
  obtain ⟨first, circuit₁, chosen₁⟩ := finds_polynomial field₁ points₁ modest.1
    (pad := fun x i p => C.blockStream (W (e x)) i (C.second.h + p))
    (fun i a => hasNumber_minimum modest.2.1.1.1 (isProj_at (isProj_at stored i) a))
    (.pi fun i => .pi fun p => pad i (by omega))
  -- The metrics for the second polynomial are the distances at the symbols of the first.
  have pair := IsProj.id (α := X × (Fin C.first.k → Symbol C.first.h))
  obtain ⟨second, circuit₂, chosen₂⟩ := finds_polynomial field₂ points₂ modest.2.1
    (pad := fun x : X × _ => fun i p => C.blockStream (W (e x.1)) i p)
    (fun i b => (hasNumber_lookup (fun a => .wires (isProj_at (isProj_at (isProj_at (stored.comp pair.fst) i) a) b))
      (hasCirc_codeword modest.1.1 pair.snd i) modest.2.2.1).weaken le_rfl (by decide) fun _ => rfl)
    (.pi fun i => .pi fun p => (pad i (by omega)).comp pair.fst)
  refine ⟨_, (circuit₁.share (written.comp_circ ((pair.snd.hasCirc (s := 0)).prodMk circuit₂))).mono (by omega),
    fun x => ?_⟩
  simp only [MessageCode.DecodesTo, polynomials]
  simp only [distances] at chosen₁ chosen₂
  exact ⟨chosen₁ x, chosen₂ (x, first x)⟩

end EitherKEM.Specified
