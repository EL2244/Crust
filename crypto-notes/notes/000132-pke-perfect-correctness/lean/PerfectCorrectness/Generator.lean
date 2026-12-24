import PerfectCorrectness.Generator.MildHardness
import PerfectCorrectness.Generator.Xor

/-!
# A generator that stays secure when its seed is known (Lemma 8.4)

If `h` has `ℓ` input bits and no circuit of size `t ^ a`, then it gives a generator with `O(ℓ² / log t + log t)` bits of
seed, whose `t` output bits look random to circuits of size `t` that also see the seed.

The paper first makes `h` very hard on average, by a theorem of Sudan, Trevisan and Vadhan (Fact 8.3), and then applies the
generator of Nisan and Wigderson. That theorem needs list decoding. Here nothing is cited, and list decoding is avoided by
amplifying the hardness inside the generator:

1. the low-degree encoding of `h` is mildly hard on average (`mildly_hard`);
2. so it cannot be told from a *blur*, which is truly random on a small part of the domain (`exists_unnoticed_blur`);
3. nor can many calls of it, on the sets of a design, be told from calls of the blur (`IsDesign.indist_withOutput`);
4. and the XOR of enough calls of the blur, at pairwise independent inputs, is nearly uniform (`IsBlur.close_withOutput`).
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Generator WeakDesign

/-- No circuit of size `t` tells `(i, G i)` from `(i, r)` with advantage above 1/8. -/
def SeedExtending {d t : ℕ} (G : Str d → Str t) : Prop := (law fun i => (i, G i)) ≈[t, 1 / 8] unif (Str d × Str t)

/-! ## The construction -/

namespace Generator

/-- Each output bit is the XOR of this many calls. -/
def callsPerBit (ℓ t : ℕ) : ℕ := 48 * t * tolerance ℓ t

/-- The positions of the seed that each call reads. -/
def design (ℓ t : ℕ) (i : Fin t × Fin (callsPerBit ℓ t)) : Choice (encodedLength ℓ t) (encodedLength ℓ t / Nat.log 2 t) :=
  weakDesign (t * callsPerBit ℓ t) _ _ (finProdFinEquiv i)

theorem isDesign_design (ℓ : ℕ) {t : ℕ} (two : 2 ≤ t) : IsDesign (design ℓ t) (t * callsPerBit ℓ t * t ^ 2) :=
  fun _ _ ne => isDesign_weakDesign _ _ two _ _ (finProdFinEquiv.injective.ne ne)

/-- One string holds the seed of the design, row by row, and then the seed of the shifts. -/
def splitSeed {n b v : ℕ} (i : Str (n * (b + 1) + (n + v))) : Seeds n b v := (fun q => left i (finProdFinEquiv q), right i)

theorem seedExtending_splitSeed {n b v t : ℕ} {G : Seeds n b v → Str t} (h : (law fun s => (s, G s)) ≈[t, 1 / 8] unif _) :
    SeedExtending fun i => G (splitSeed i) := by
  let join : Seeds n b v ≃ Str (n * (b + 1) + (n + v)) :=
    ((finProdFinEquiv.arrowCongr (.refl F2)).prodCongr (.refl _)).trans (Fin.appendEquiv _ _)
  have join_eq (s) : join s = Fin.append (fun p => s.1 (finProdFinEquiv.symm p)) s.2 := rfl
  have split_join (s) : splitSeed (join s) = s := by
    simp only [splitSeed, join_eq, left_append, right_append, Equiv.symm_apply_apply]
  have rewired := h.map_proj (f := fun p => (join p.1, p.2)) (by simp only [join_eq]; fun_prop)
  rw [SeedExtending, ← law_equiv join, ← law_bijective (join.prodCongr (.refl (Str t))).bijective]
  simp only [split_join]
  exact rewired

end Generator

/-- The length of the seed. -/
def seedLength (ℓ t : ℕ) : ℕ :=
  encodedLength ℓ t * (encodedLength ℓ t / Nat.log 2 t + 1) + (encodedLength ℓ t + (Nat.log 2 (callsPerBit ℓ t) + 1))

/-- The paper's table `G`. Each of its bits is an XOR of values of the encoding of `h`. -/
def generator {ℓ : ℕ} (h : Str ℓ → F2) (t : ℕ) : Str (seedLength ℓ t) → Str t :=
  fun i => xorOfCalls (design ℓ t) (fun _ => encoding h t) (splitSeed i)

/-! ## It is secure -/

/-- **Lemma 8.4.** A test of size `t` against the generator would give a circuit of size `poly(t)` for `h`. -/
theorem seedExtending_generator :
    ∃ a, ∀ ℓ t (h : Str ℓ → F2), 2 ≤ t → ℓ ≤ t → ¬HasCirc h (t ^ a) → SeedExtending (generator h t) := by
  -- The number of calls, and the size of a test together with tables for all of them.
  let M (ℓ t : ℕ) := t * callsPerBit ℓ t
  let S (ℓ t : ℕ) := t + M ℓ t + tablesSize (M ℓ t) (M ℓ t * t ^ 2) (encodedLength ℓ t)
  obtain ⟨a, mild⟩ := mildly_hard (S := fun p => voteSize (S p.1 p.2) (16 * M p.1 p.2))
    (PTime.pbound (by simp only [voteSize, tablesSize, callsPerBit, M, S]; ptime))
  refine ⟨a, fun ℓ t h two short hard => ?_⟩
  have tolerance_pos : 0 < tolerance ℓ t := Nat.mul_pos (by positivity) (modulus_spec ℓ t).1.pos
  have t_pos : 0 < t := by omega
  have M_pos : 0 < M ℓ t := by simp only [M, callsPerBit]; positivity
  obtain ⟨w, μ, blur, dense, unnoticed⟩ := exists_unnoticed_blur (by positivity) (mild ℓ t h two short hard)
  have exchange := (isDesign_design ℓ two).indist_withOutput (v := Nat.log 2 (callsPerBit ℓ t) + 1) (S := t) unnoticed
  have uniform := blur.close_withOutput (design ℓ t) (Nat.lt_pow_succ_log_self one_lt_two _).le (m := 48 * t) (by positivity)
    ((mul_le_mul_of_nonneg_left dense (Nat.cast_nonneg _)).trans_eq' (by rw [callsPerBit]; push_cast; field_simp))
  have total : (M ℓ t * (1 / (16 * M ℓ t : ℕ)) + t * (3 / (48 * t)) : ℝ) = 1 / 8 := by
    rw [Nat.cast_mul 16]
    field_simp
    norm_num
  exact seedExtending_splitSeed (withOutput_pure .. ▸ (exchange.trans uniform.indist).mono le_rfl total.le)

/-! ## Its seed is short -/

/-- A polynomial in `ℓ` and `t` has `O(log t)` bits. -/
theorem Generator.le_two_pow_of_pbound {f : ℕ × ℕ → ℕ} (h : PBound enc f) :
    ∃ c, ∀ ℓ t, 2 ≤ t → ℓ ≤ t → f (ℓ, t) ≤ 2 ^ (c * Nat.log 2 t) := by
  obtain ⟨c, hc⟩ := le_pow_of_pbound h
  exact ⟨2 * c, fun ℓ t two short =>
    (hc ℓ t two short).trans ((Nat.pow_le_pow_left (le_pow_two_mul_log one_lt_two two) c).trans_eq (by ring))⟩

/-- The encoding has `O(log t)` bits for each dimension. -/
theorem Generator.encodedLength_le : ∃ c, ∀ ℓ t, 2 ≤ t → ℓ ≤ t → encodedLength ℓ t ≤ Nat.log 2 t * (c * dimension ℓ t) := by
  obtain ⟨c, hc⟩ := le_two_pow_of_pbound (f := fun p => modulus p.1 p.2) (PTime.pbound (by ptime))
  refine ⟨2 * c + 1, fun ℓ t two short => ?_⟩
  have bits := Nat.log_mono_right (b := 2) (Nat.pow_le_pow_left (hc ℓ t two short) (dimension ℓ t + 1))
  rw [← pow_mul, Nat.log_pow one_lt_two] at bits
  have one : 1 ≤ dimension ℓ t := Nat.succ_pos _
  rw [encodedLength]
  linarith [Nat.mul_le_mul_left (c * Nat.log 2 t) one, Nat.mul_pos (Nat.log_pos one_lt_two two) one]

/-- The seed has `O(ℓ² / log t + log t)` bits. -/
theorem seedLength_le : ∃ a, ∀ ℓ t, 2 ≤ t → ℓ ≤ t → seedLength ℓ t ≤ a * (ℓ ^ 2 / Nat.log 2 t + Nat.log 2 t) := by
  obtain ⟨c, hc⟩ := encodedLength_le
  obtain ⟨c', hc'⟩ := le_two_pow_of_pbound (f := fun p => callsPerBit p.1 p.2) (PTime.pbound (by unfold callsPerBit; ptime))
  refine ⟨(c ^ 2 + 2 * c + c' + 1) * 2, fun ℓ t two short => ?_⟩
  have input := hc ℓ t two short
  have number := (Nat.log_mono_right (b := 2) (hc' ℓ t two short)).trans_eq (Nat.log_pow one_lt_two _)
  have pos := Nat.log_pos one_lt_two two
  have square : Nat.log 2 t * dimension ℓ t ^ 2 ≤ 2 * (ℓ ^ 2 / Nat.log 2 t + Nat.log 2 t) := by
    rw [dimension]
    generalize Nat.log 2 t = u at pos
    have : (ℓ / u) ^ 2 * u ≤ ℓ ^ 2 / u :=
      (Nat.le_div_iff_mul_le pos).2 ((Nat.pow_le_pow_left (Nat.div_mul_le_self ℓ u) 2).trans_eq' (by ring))
    linarith [Nat.mul_le_mul_left u (two_mul_le_add_sq (ℓ / u) 1)]
  have one : 1 ≤ dimension ℓ t := Nat.succ_pos _
  rw [seedLength]
  generalize Nat.log 2 t = u, dimension ℓ t = m at *
  calc _ ≤ u * (c * m) * (c * m + 1) + (u * (c * m) * 1 + (c' * u * 1 ^ 2 + 1 * 1 ^ 2)) := by
        simp only [one_pow, mul_one]
        gcongr
        exact Nat.div_le_of_le_mul input
    _ ≤ u * (c * m) * (c * m + m) + (u * (c * m) * m + (c' * u * m ^ 2 + u * m ^ 2)) := by gcongr; exact pos
    _ = (c ^ 2 + 2 * c + c' + 1) * (u * m ^ 2) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ square).trans_eq (mul_assoc ..).symm

/-! ## It is fast -/

variable {α : Type} {e : α → Tree} {ℓ t : α → ℕ}

@[ptime] theorem Generator.ptime_callsPerBit (hℓ : PTime e ℓ) (ht : PTime e t) :
    PTime e fun a => callsPerBit (ℓ a) (t a) := by
  unfold callsPerBit
  ptime

@[ptime] theorem ptime_seedLength (hℓ : PTime e ℓ) (ht : PTime e t) : PTime e fun a => seedLength (ℓ a) (t a) := by
  unfold seedLength
  ptime

/-- Given the whole truth table of `h`, each entry of the generator is computed in polynomial time. -/
theorem ptime_generator {h : ∀ a, Str (ℓ a) → F2} {i : ∀ a, Str (seedLength (ℓ a) (t a))} (hℓ : PTime e ℓ) (ht : PTime e t)
    (hh : PTime e h) (hi : PTime e i) : PTime e fun a => generator (h a) (t a) (i a) := by
  refine ptime_xorOfCalls (by ptime) (by ptime) ht (by ptime) (by unfold design; ptime) (by ptime) ?_
  have first := PTime.left (z := i) (by ptime) hi
  have second := PTime.right (z := i) (by ptime) (by ptime) hi
  exact .pair (.lam (by ptime) (.app _ _ first.weaken (by ptime))) second

end PerfectCorrectness
