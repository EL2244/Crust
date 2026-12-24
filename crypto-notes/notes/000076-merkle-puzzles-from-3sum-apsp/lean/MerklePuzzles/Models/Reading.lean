import MerklePuzzles.Cost.Numbers
import MerklePuzzles.Models.Realized
import MerklePuzzles.Models.Writing

/-!
# From strings of bits to arrays of words, and back

The statements write inputs and outputs as strings of bits, and the reductions keep them in arrays of words. For all our
types, each of the two forms is a local function of the other.
-/

noncomputable section
namespace MerklePuzzles

/-- A value that is kept as the string of bits that the statements write for it. -/
structure Spelled (X : Type) where
  val : X

instance {X : Type} [Written X] : Stored (Spelled X) := ⟨fun x => word (wires x.val)⟩

/-! ## Binary numbers -/

/-- The digits of a number up to `m`, lowest first. -/
def binaryDigits {m : ℕ} (v : Fin (m + 1)) : BitString m.size := fun i => v.val.testBit i

theorem ofBits_binaryDigits {m : ℕ} (v : Fin (m + 1)) : Nat.ofBits (binaryDigits v) = v :=
  (Nat.ofBits_testBit ..).trans (Nat.mod_eq_of_lt (v.is_le.trans_lt m.lt_size_self))

theorem sum_eq_ofBits {w : ℕ} (s : BitString w) : ∑ i, (s i).toNat * 2 ^ i.val = Nat.ofBits s := by
  simpa [← Nat.toNat_testBit, Nat.mod_eq_of_lt (Nat.ofBits_lt_two_pow s)] using sum_digits 2 w (Nat.ofBits s)

theorem log_two_mul_eq_size (m : ℕ) : Nat.log 2 (2 * m) = m.size := by
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · simp
  have upper : 2 * m < 2 ^ (Nat.log 2 (2 * m) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have := m.lt_size_self
  exact le_antisymm (Nat.lt_add_one_iff.1 (Nat.log_lt_of_lt_pow (by omega) (by omega))) (Nat.size_le.2 (by omega))

variable [Scale] [Model] {X Y Z : ℕ → Type} {m k : ℕ → ℕ} {a b : ℝ}

instance Param.bitLength [Param m] : Param fun N => (m N).size :=
  have : Param fun N => Nat.log 2 (2 * m N) := Param.log (k := fun _ => 2) fun _ => le_rfl
  .of_eq (fun N => Nat.log 2 (2 * m N)) fun _ => log_two_mul_eq_size _

instance Small.bitLength [h : Param m] : Small fun N => (m N).size :=
  let ⟨_, _⟩ := h.poly
  .of_le (fun N => Nat.log 2 (2 * m N)) fun _ => (log_two_mul_eq_size _).ge

section
variable [∀ N, Stored (X N)] [h : Param m]

@[locality] protected theorem Local.bitAt {s : ∀ N, X N → BitString (m N)} {i : ∀ N, X N → ℕ} (hs : Local s)
    (hi : Local i) : Local fun N x => bitAt (s N x) (i N x) :=
  Local.dite (c := fun N x => i N x < m N) (f := fun N x h => s N x ⟨i N x, h⟩) (g := fun _ _ _ => false)
    (hi.lt (.param m)) ((hs.comp Local.id.subtype_val).app (hi.comp Local.id.subtype_val).fin_mk) .bool_false

@[locality] protected theorem Local.ofBits {s : ∀ N, X N → BitString (m N).size} (hs : Local s) :
    Local fun N x => Nat.ofBits (s N x) :=
  have power : Local fun N (p : X N × Fin (m N).size) => 2 ^ p.2.val :=
    .pow h.poly fun _ p => Nat.lt_size.1 p.2.2
  (Local.sum (u := fun N x (i : Fin (m N).size) => (s N x i).toNat * 2 ^ i.val)
    (.table (((hs.comp Local.id.fst).app Local.id.snd).bool_toNat.mul power))).of_eq fun _ _ => sum_eq_ofBits _

@[locality] protected theorem Local.binaryDigits {v : ∀ N, X N → Fin (m N + 1)} (hv : Local v) :
    Local fun N x => binaryDigits (v N x) := by
  obtain ⟨_, _⟩ := h.poly
  exact .formula (fun N x (i : Fin (m N).size) => decide ((v N x).val / 2 ^ i.val % 2 = 1))
    fun _ _ => funext fun _ => Nat.testBit_eq_decide_div_mod_eq.symm

end

/-! ## Lengths -/

namespace KnownLength

theorem infer [p : Param m] [g : Grows m a] (le : a ≤ b := by exponents) : KnownLength m b := ⟨p.runs, g.mono le⟩

theorem mono (h : KnownLength m a) (le : a ≤ b := by exponents) : KnownLength m b := ⟨h.runs, h.grows.mono le⟩

theorem param (h : KnownLength m a) : Param m := ⟨h.runs, h.grows.poly⟩

theorem add (h : KnownLength m a) (h' : KnownLength k b) : KnownLength (fun N => m N + k N) (max a b) :=
  ⟨h.runs.op .add h'.runs, Grows.add (hf := h.grows) (hg := h'.grows)⟩

theorem mul (h : KnownLength m a) (h' : KnownLength k b) : KnownLength (fun N => m N * k N) (a + b) :=
  ⟨h.runs.op .mul h'.runs, Grows.mul (hf := h.grows) (hg := h'.grows)⟩

theorem sized (h : KnownLength m a) : Sized (fun N => BitString (m N)) a :=
  have := h.param
  have := h.grows
  .infer

theorem spelled [∀ N, Written (X N)] (h : KnownLength (fun N => Written.length (X N)) a) :
    Sized (fun N => Spelled (X N)) a :=
  let ⟨m, w, zero⟩ := h.sized.width
  ⟨m, w, fun N x => zero N (wires x.val)⟩

end KnownLength

/-! ## Reading and writing -/

theorem Local.spelling [∀ N, Written (X N)] : Local fun N (x : Spelled (X N)) => wires x.val :=
  Local.id.recode fun _ _ => rfl

/-- An element of `X` is written with `n ^ (a + o(1))` bits, and writing and reading it are local. -/
class Readable (X : ℕ → Type) [∀ N, Stored (X N)] [∀ N, Written (X N)] (a : outParam ℝ) : Prop where
  known : KnownLength (fun N => Written.length (X N)) a
  write : Local fun N (x : X N) => wires x
  read : Local fun N (x : Spelled (X N)) => x.val

theorem KnownLength.written [∀ N, Stored (X N)] [∀ N, Written (X N)] [h : Readable X a] (le : a ≤ b := by exponents) :
    KnownLength (fun N => Written.length (X N)) b := h.known.mono le

namespace Readable
variable [∀ N, Stored (X N)] [∀ N, Written (X N)] [∀ N, Stored (Y N)] [∀ N, Written (Y N)] [∀ N, Stored (Z N)]

theorem infer [h : Readable X a] (le : a ≤ b := by exponents) : Readable X b := ⟨h.known.mono le, h.write, h.read⟩

/-- A value is local if its bits are. -/
theorem of_bits (h : Readable X a) {f : ∀ N, Z N → X N} (g : ∀ N, Z N → BitString (Written.length (X N)))
    (eq : ∀ N z i, g N z i = wires (f N z) i) (hg : Local g := by locality) : Local f :=
  h.read.comp (f := fun N z => ⟨f N z⟩) (hg.recode fun N z => congrArg word (funext (eq N z)))

/-- Writing is local if there is a local formula for each bit. -/
theorem write_of_bits [Param fun N => Written.length (X N)] {g : ∀ N, X N → ℕ → Bool}
    (eq : ∀ N (x : X N) i, bitAt (wires x) i = g N x i) (hg : Local fun N (p : X N × ℕ) => g N p.1 p.2 := by locality) :
    Local fun N (x : X N) => wires x :=
  .table ((hg.comp (Local.id.fst.pair Local.id.snd.fin_val)).of_eq fun N p => (eq N p.1 p.2).symm.trans (bitAt_fin ..))

instance : Readable (fun _ => Unit) 0 where
  known := .infer
  write := write_of_bits (g := fun _ _ _ => false) fun _ _ i => bitAt_of_le _ i.zero_le
  read := .unit

instance : Readable (fun _ => Bool) 0 where
  known := .infer
  write := .formula (fun _ b _ => b) fun _ _ => funext fun | ⟨0, _⟩ => rfl
  read := Local.spelling.bitAt (.param fun _ => 0)

/-- Each half of a pair is read from its own stretch of the string. -/
instance [hX : Readable X a] [hY : Readable Y b] : Readable (fun N => X N × Y N) (max a b) := by
  have known : KnownLength (fun N => Written.length (X N × Y N)) (max a b) := hX.known.add hY.known
  have := known.param
  have := hX.known.param
  have := hY.known.param
  have := hX.write
  have := hY.write
  have := Local.spelling (X := fun N => X N × Y N)
  have left : Local fun N (p : Spelled (X N × Y N)) => p.val.1 :=
    hX.of_bits (fun N p i => bitAt (wires p.val) i.val) (by simp [bitAt_prod])
  have right : Local fun N (p : Spelled (X N × Y N)) => p.val.2 :=
    hY.of_bits (fun N p i => bitAt (wires p.val) (Written.length (X N) + i.val)) (by simp [bitAt_prod])
  exact ⟨known, write_of_bits fun _ p i => bitAt_prod p i, left.pair right⟩

/-- So is each entry of an array. -/
instance [Param m] [Grows m b] [h : Readable X a] : Readable (fun N => Fin (m N) → X N) (b + a) := by
  have known : KnownLength (fun N => Written.length (Fin (m N) → X N)) (b + a) :=
    (KnownLength.infer (m := m) le_rfl).mul h.known
  have := known.param
  have := h.known.param
  have := h.write
  have := Local.spelling (X := fun N => Fin (m N) → X N)
  refine ⟨known, write_of_bits fun _ x i => bitAt_array x i, .table ?_⟩
  exact h.of_bits (fun N p i => bitAt (wires p.1.val) (Written.length (X N) * p.2.val + i.val))
    fun _ _ _ => bitAt_entry ..

/-- The first bit says whether there is a value, and the value is read from the others. -/
instance [h : Readable X a] : Readable (fun N => Option (X N)) a := by
  have := h.known.grows.nonneg
  have known : KnownLength (fun N => Written.length (Option (X N))) a :=
    ((KnownLength.infer (m := fun _ => 1) le_rfl).add h.known).mono
  have := known.param
  have := h.known.param
  have := h.write
  have := Local.spelling (X := fun N => Option (X N))
  refine ⟨known, ?_, ?_⟩
  · exact write_of_bits (g := fun N o i => o.elim false fun x => if i = 0 then true else bitAt (wires x) (i - 1))
      fun | _, none, i => bitAt_none i | _, some x, i => bitAt_some x i
  have present : Local fun N (o : Spelled (Option (X N))) => o.val.isSome = true :=
    .formula (fun N o => bitAt (wires o.val) 0 = true) fun _ ⟨o⟩ => by cases o <;> simp [bitAt_none, bitAt_some]
  have value : Local fun N (o : {o : Spelled (Option (X N)) // o.val.isSome = true}) => o.val.val.get o.2 := by
    refine h.of_bits (fun N o i => bitAt (wires o.val.val) (i.val + 1)) ?_
    rintro N ⟨⟨_ | x⟩, h⟩ i
    · cases h
    · simp [bitAt_some]
  exact (Local.dite (dec := inferInstance) (f := fun N o h => some (o.val.get h)) (g := fun _ _ _ => none) present
    value.some .none).of_eq fun _ ⟨o⟩ => by cases o <;> rfl

/-- An integer is shifted to a natural number, and that is written in binary. -/
instance [Param m] : Readable (fun N => Bounded (m N)) 0 := by
  have lt (N) (z : Bounded (m N)) : (z.val + m N).toNat < 2 * m N + 1 := by
    have := abs_le.1 z.2
    omega
  have same (N) (z : Bounded (m N)) : binaryDigits ⟨_, lt N z⟩ = wires z := funext fun i => (wires_bounded z i).symm
  refine ⟨KnownLength.infer (m := fun N => (2 * m N).size),
    (Local.binaryDigits (m := fun N => 2 * m N) (v := fun N z => ⟨_, lt N z⟩) (by locality)).of_eq same, ?_⟩
  refine ((Local.ofBits (m := fun N => 2 * m N) (Local.spelling (X := fun N => Bounded (m N)))).int_cast.int_sub
    (Local.param m).int_cast).recode fun N ⟨z⟩ => congrArg (word : ℤ → Words) ?_
  have := abs_le.1 z.2
  rw [← same, ofBits_binaryDigits]
  dsimp only
  omega

end Readable
end MerklePuzzles
