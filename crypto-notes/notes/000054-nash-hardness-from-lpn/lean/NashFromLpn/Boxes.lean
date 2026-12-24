import NashFromLpn.Boxes.RootStaysShut
import NashFromLpn.Boxes.RunningTime
import PathHiding.Assembly.AnyProgram
import PathHiding.Encoding

/-!
# Boxes from a generator and a compressing obfuscator

The companion paper (note 000033) turns the obfuscator into a path-hiding encoding of our program (Lemma 6.4), and with any such encoding the
root stays shut (Proposition 9.1). The files in `Boxes/` are best read in this order.

* `Ideal`: what the boxes should do.
* `CoPaths`, `PuncturedKeys`, `Encodings`: the tools (Section 6).
* `Spare`, `ChangingALeaf`: a spare box lets us change the output at the end of a secret path (Section 7).
* `Lock`, `Weldable`: a lock that gives up early keeps each box on one path (Section 8.1).
* `Welding`, `Hybrid`, `RootStaysShut`: the boxes on one branch are welded shut unseen (Section 9.1).
* `RunningTime`: the boxes are made and tried in polynomial time.

Below, `I.bound k` is the paper's `B = (2 ^ l + R) ^ k`. `Encoding.Computed enc` says that encoding and reading take time
polynomial in the primitives and in `2 ^ l`, and `PBound enc` that a number is at most such a polynomial.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NashFromLpn
open Complexity Cryptography PathHiding

/-- The primitives `I` are a generator `I.G` with keys of `I.N` bits and an obfuscator `I.O`, both given as circuits. They are
strong if the obfuscator compresses, takes circuits as large as the `k`-th power of the generator's size, and never errs, and if
both are secure for the size `T ≤ 2 ^ I.N` and the advantage `1 / T`. -/
structure Strong (I : Primitives) (k T : ℕ) : Prop where
  suffice : I.Suffice k
  correct : I.O.Correct
  long_keys : T ≤ 2 ^ I.N
  generator : Pseudorandom (law I.G.run) T (1 / T)
  obfuscator : I.O.Hides T (1 / T)

/-- **Lemma 6.4,** for the program of the boxes. Its size depends on the generator alone, so it fits into the obfuscator. -/
theorem exists_boxEncoding : ∃ (E : ∀ I : Primitives, BoxEncoding I.N) (k : ℕ),
    (Encoding.Computed enc fun I => (E I).toEncoding) ∧ ∀ I : Primitives, I.Suffice k →
      let P := Spare.program I.G (boxProgram I.G) _
      let B := I.bound k
      (E I).HasSize B ∧ (I.O.Correct → (E I).Correct P) ∧
        ∀ S ε, Pseudorandom (law I.G.run) (S + B) ε → I.O.Hides (S + B) ε → (E I).Simulatable P S (B * ε) := by
  let code (I : Primitives) : Tree := enc (I.N, I.G)
  have hN : PTime code fun I => I.N := PTree.self.fst
  have hG : PTime code fun I => I.G := PTree.self.snd
  have short : PBound (fun I : Primitives => enc (I.l + I.N + I.G.1)) fun I => (code I).size :=
    PSize.pair (pbound_of_le fun _ => by omega).size_enc_nat
      (psize_generator (pbound_of_le fun _ => by omega) (pbound_of_le fun _ => by omega))
  have program := Spare.computed (D := fun I => 2 * (3 * I.N)) hN hG (boxProgram_computed hN hG) (by ptime) (by ptime)
  obtain ⟨E, ⟨coins, length, encode, read⟩, k, good⟩ := path_hiding_from_obfuscator.exists_encodings (I := fun I => I) (e := enc)
    (d := fun I => 2 * (3 * I.N)) (program.punctured (d := fun I => 2 * (3 * I.N)) (by ptime) (by ptime) (by ptime)) (by ptime)
    (by ptime) (by ptime) short ((Primitives.ptime_N .self).pair (Primitives.ptime_G .self)) .self
  refine ⟨fun I => .ofPunctured (E I), k, ⟨coins, length, ?_, read⟩, fun I suffice => ?_⟩
  · have := Primitives.ptime_N .self
    unfold SimEncoding.ofPunctured whole
    ptime
  · obtain ⟨size, correct, hides⟩ := good I suffice
    exact ⟨SimEncoding.ofPunctured_hasSize size, fun h => SimEncoding.ofPunctured_correct (correct h),
      fun S ε generator obfuscator => SimEncoding.ofPunctured_simulatable (hides S ε generator obfuscator)⟩

/-- Strong primitives give hard boxes. The loss `C` is polynomial. -/
theorem boxes_from_primitives : ∃ (E : ∀ I : Primitives, BoxEncoding I.N) (k : ℕ) (C : Primitives → ℕ),
    (Encoding.Computed enc fun I => (E I).toEncoding) ∧ PBound enc C ∧
      ∀ I S T, 0 < S → C I * S ≤ T → Strong I k T → HardBoxes I.G (E I) S (1 / S) := by
  obtain ⟨E, k, computed, encodes⟩ := exists_boxEncoding
  obtain ⟨e, shut⟩ := root_stays_shut
  let C (I : Primitives) := (I.N + I.G.1 + I.bound k + 2) ^ e
  have hB : PBound enc fun I : Primitives => I.bound k := ((Primitives.ptime_table .self).pbound.add
    (PTime.pbound (PTree.fst (CircuitObfuscator.ptime_evalCircuit (Primitives.ptime_O .self))))).pow k
  have hC : PBound enc C :=
    ((((Primitives.ptime_N .self).pbound.add (PTime.pbound (PTree.fst (Primitives.ptime_G .self)))).add hB).add (.const 2)).pow e
  refine ⟨E, k, fun I => (C I + 1) * (I.bound k + 1), computed, (hC.add (.const 1)).mul (hB.add (.const 1)), ?_⟩
  intro I S T pos (room : (C I + 1) * (I.bound k + 1) * S ≤ T) strong
  obtain ⟨size, correct, simulatable⟩ := encodes I strong.suffice
  have gates : S + C I + I.bound k ≤ T := by
    nlinarith only [room, pos, Nat.zero_le (C I * I.bound k * S), Nat.zero_le (C I), Nat.zero_le (I.bound k)]
  have positive : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have weaker : (1 / T : ℝ) ≤ I.bound k * (1 / T) :=
    le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (I.bound_mono k.zero_le))
  have tiny : (1 / 2 ^ I.N : ℝ) ≤ 1 / T := one_div_le_one_div_of_le positive (by exact_mod_cast strong.long_keys)
  replace simulatable := simulatable (S + C I) _ (Indist.mono strong.generator gates le_rfl)
    fun c c' same => (strong.obfuscator c c' same).mono gates le_rfl
  refine (shut (C := C I) size (correct strong.correct) le_rfl (tiny.trans weaker)
    (Indist.mono strong.generator (by omega) weaker) simulatable).mono le_rfl ?_
  rw [← mul_assoc, mul_one_div, div_le_div_iff₀ positive (Nat.cast_pos.2 pos), one_mul]
  exact_mod_cast le_trans (by gcongr <;> omega) room

end NashFromLpn
