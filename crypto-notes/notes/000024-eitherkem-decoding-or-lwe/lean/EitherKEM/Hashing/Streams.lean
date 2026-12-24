import EitherKEM.Hashing.Regions
/-!
# The streams of a domain form a region

The input of the hash function has room for the domain, the string and the number of the block. So different streams
consist of different blocks.
-/
noncomputable section
namespace EitherKEM
open Classical Function Sum ShannonKEM.KEM
open Complexity (bin binDigit bin_injOn)
open ShannonKEM (Bit Bits)
open Params (useOf Agree bitAt_of_lt)
variable {P : Params} {k domain : ℕ}

theorem useOf_hashInput (small : domain < 256) (s : Bits (Fin k)) (block : ℕ) :
    useOf (hashInput (P := P) domain s block) = domain := by
  rw [useOf, Params.toNumber_eq_mod 8 domain]
  · omega
  · intro i early
    rw [bitAt_of_lt _ (by omega)]
    simp only [hashInput, slice, elim_inl, Nat.zero_add, ite_eq_left early, binDigit]

/-- A stream depends only on the hash values of its domain. -/
theorem stream_congr {H H' : P.Hash} (agree : Agree domain H H') (small : domain < 256 := by decide) :
    stream (k := k) H domain = stream H' domain := by
  funext s p
  rw [stream, stream, agree _ (useOf_hashInput small ..)]

/-- A hash input has room for `896 + P.m` bits. -/
theorem exists_position {p : ℕ} (inside : p < 896 + P.m) : ∃ i : P.HashInput, ∀ x : ℕ → Bit,
    (((slice x 0 ⧺ slice x 64) ⧺ slice x 384) ⧺ slice x 640 ⧺ slice x 896 : Bits P.HashInput) i = x p := by
  have from_ (start) (le : start ≤ p) (x : ℕ → Bit) : x (start + (p - start)) = x p := by rw [Nat.add_sub_cancel' le]
  by_cases p < 64
  · exact ⟨inl (inl (inl ⟨p - 0, by omega⟩)), from_ 0 (by omega)⟩
  by_cases p < 384
  · exact ⟨inl (inl (inr ⟨p - 64, by omega⟩)), from_ 64 (by omega)⟩
  by_cases p < 640
  · exact ⟨inl (inr ⟨p - 384, by omega⟩), from_ 384 (by omega)⟩
  by_cases p < 896
  · exact ⟨inr (inl ⟨p - 640, by omega⟩), from_ 640 (by omega)⟩
  · exact ⟨inr (inr ⟨p - 896, by omega⟩), from_ 896 (by omega)⟩

/-- Each bit of the string stands at a fixed position of the hash input. -/
theorem exists_string_position (room : 8 + k ≤ 896 + P.m) (i : Fin k) :
    ∃ position : P.HashInput, ∀ domain (s : Bits (Fin k)) block, hashInput domain s block position = s i :=
  (exists_position (P := P) (p := 8 + i) (by omega)).imp fun _ h _ _ _ =>
    (h _).trans (by simp [show ¬ 8 + i.val < 8 by omega])

/-- A hash input determines the string and the number of the block, if there is room for both. -/
theorem hashInput_injective {s s' : Bits (Fin k)} {block block' width : ℕ} (room : 8 + k + width ≤ 896 + P.m)
    (small : block < 2 ^ width) (small' : block' < 2 ^ width)
    (same : hashInput (P := P) domain s block = hashInput domain s' block') : s = s' ∧ block = block' := by
  refine ⟨funext fun i => ?_, bin_injOn small small' (funext fun ⟨i, low⟩ => ?_)⟩
  · obtain ⟨position, h⟩ := exists_string_position (P := P) (by omega) i
    rw [← h domain s block, same, h]
  · obtain ⟨position, h⟩ := exists_position (P := P) (p := 8 + k + i) (by omega)
    simpa [bin, show ¬ 8 + k + i < 8 by omega] using (h _).symm.trans ((congrFun same position).trans (h _))

/-- In this domain, the first `length` bits of the streams for inputs of `k` bits have distinct hash inputs. -/
def StreamsFit (P : Params) (domain k length : ℕ) : Prop :=
  domain < 256 ∧ ∃ width, 8 + k + width ≤ 896 + P.m ∧ length ≤ 1088 * 2 ^ width

/-- The first `length` bits of all the streams of a domain. -/
def streams {length : ℕ} (fit : StreamsFit P domain k length) : Region P (Bits (Fin k)) (Fin length) where
  query s p := hashInput domain s (p / 1088)
  position p := ⟨p % 1088, Nat.mod_lt _ (by decide)⟩
  domain := domain
  useOf_query _ _ := useOf_hashInput fit.1 ..
  same_input {_ _ p p'} same := by
    obtain ⟨-, width, room, few⟩ := fit
    exact (hashInput_injective room (by omega) (by omega) same).1
  same_bit {_ p p'} same position := by
    obtain ⟨-, width, room, few⟩ := fit
    have := (hashInput_injective room (by omega) (by omega) same).2
    have := Fin.mk.inj position
    omega

theorem read_streams {length : ℕ} (fit : StreamsFit P domain k length) (H : P.Hash) (s) (p : Fin length) :
    (streams fit).read H s p = stream H domain s p :=
  (bitAt_of_lt (H _) (Nat.mod_lt _ (by decide))).symm

/-- The bits at the positions `place i` of the streams for the strings `input a`. -/
def streamRegion {α κ : Type} (domain : ℕ) (input : α → Bits (Fin k)) (place : κ → ℕ) (width : ℕ)
    (inputs : Injective input) (places : Injective place) (fit : domain < 256 ∧ 8 + k + width ≤ 896 + P.m)
    (short : ∀ i, place i < 1088 * 2 ^ width) : Region P α κ :=
  ((streams ⟨fit.1, width, fit.2, le_rfl⟩).comap input inputs).restrict (fun i => ⟨place i, short i⟩)
    fun _ _ same => places (Fin.mk.inj same)

theorem read_streamRegion {α κ : Type} {input : α → Bits (Fin k)} {place : κ → ℕ} {width inputs places fit short}
    (H : P.Hash) (a : α) :
    (streamRegion domain input place width inputs places fit short).read H a = stream H domain (input a) ∘ place :=
  funext fun i => read_streams ⟨fit.1, width, fit.2, le_rfl⟩ H (input a) ⟨place i, short i⟩

theorem append_inj {a b : ℕ} {x x' : Bits (Fin a)} {y y' : Bits (Fin b)} : x ∥ y = x' ∥ y' ↔ x = x' ∧ y = y' :=
  ((Fin.appendEquiv a b).apply_eq_iff_eq (x := (x, y)) (y := (x', y'))).trans Prod.mk_inj

end EitherKEM
