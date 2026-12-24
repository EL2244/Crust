import ShiftConjugacy.Winding
import ShiftConjugacy.ClosedWords
import ShiftConjugacy.Completeness.ResidueMaps
/-!
# The residues of a closed word

The late terms of a closed word are congruent to I modulo a high power of t, so they have residues (`Winding`). These
are eventually constant, and they form a `ResidueMap`.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Filter WordGroups
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {q k : ℕ}

theorem CongruentWord.one : CongruentWord q (1 : SeriesMatrix ι) := ⟨.one, by simp⟩

theorem winding_one : winding (1 : SeriesMatrix ι) k = 0 := by
  simpa using winding_mul (k := k) (CongruentWord.one (ι := ι)) .one le_rfl

/-- Letters that are divisible by t^q do not change the first residues. -/
theorem CongruentWord.letters_mul {L P : SeriesMatrix ι} (hP : CongruentWord q P)
    (hL : WordWith (fun a => a ∈ polys ∧ X ^ q ∣ a) L) :
    CongruentWord q (L * P) ∧ ∀ k, k + 2 ≤ q → winding (L * P) k = winding P k := by
  induction hL with
  | one => rw [one_mul]; exact ⟨hP, fun _ _ => rfl⟩
  | @step i j a L hij ha _ ih =>
    have letter {P : SeriesMatrix ι} (hP : CongruentWord q P) : CongruentWord q (𝐞 i j a * P) :=
      ⟨hP.word.step hij ha.1, fun k l => by
        rw [Matrix.sub_apply, letter_mul_apply, add_sub_right_comm]
        exact (hP.dvd k l).add (by split_ifs; exacts [ha.2.mul_right _, dvd_zero _])⟩
    rw [mul_assoc]
    refine ⟨letter ih.1, fun k hk => ?_⟩
    rw [winding_mul (by simpa using letter .one) ih.1.word hk, winding_letter hij ha.1, Pi.zero_apply, zero_add,
      ih.2 k hk]

variable [Radius] (e : ι ↪ κ) {P Q : Matrix ι ι 𝒮} {c c' : ZMod k}

theorem Closed.congruent (h : Closed P) (q : ℕ) : ∀ᶠ n in atTop, CongruentWord q (pad e (P.map (𝒮.term n))) := by
  have conv := convergesWithInverse_word h.word
  rw [h.lim] at conv
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (conv.val i j).dvd q] with n near
  exact ⟨(word_term h.word n).pad e, fun i j =>
    dvd_sub_comm.1 (one_sub_pad_all (p := (X ^ q ∣ ·)) (dvd_zero _) (fun i j => dvd_sub_comm.1 (near i j)) e i j)⟩

/-- With isolated vertices added by `e`, all late terms have the residue `c` modulo `k`. -/
def HasLateResidue (P : Matrix ι ι 𝒮) (k : ℕ) (c : ZMod k) : Prop :=
  ∀ᶠ n in atTop, winding (pad e (P.map (𝒮.term n))) k = c

/-- The residues of a closed word. -/
noncomputable def lateResidues (P : Matrix ι ι 𝒮) (k : ℕ) : ZMod k := @Classical.epsilon _ ⟨0⟩ (HasLateResidue e P k)

variable {e}

theorem HasLateResidue.eq (h : HasLateResidue e P k c) : lateResidues e P k = c := by
  obtain ⟨_, chosen, given⟩ := (Eventually.and (Classical.epsilon_spec (p := HasLateResidue e P k) ⟨c, h⟩) h).exists
  exact chosen.symm.trans given

theorem HasLateResidue.one : HasLateResidue e 1 k 0 := .of_forall fun n => by rw [map_one_matrix, pad_one, winding_one]

theorem HasLateResidue.mul (h : HasLateResidue e P k c) (h' : HasLateResidue e Q k c') (hP : Closed P) (hQ : Closed Q) :
    HasLateResidue e (P * Q) k (c + c') := by
  filter_upwards [h, h', hP.congruent e (k + 2)] with n h h' congruent
  rw [Matrix.map_mul, pad_mul, winding_mul congruent ((word_term hQ.word n).pad e) le_rfl, h, h']

theorem HasLateResidue.inv (h : HasLateResidue e P k c) (hP : Closed P) : HasLateResidue e P⁻¹ k (-c) := by
  filter_upwards [h, hP.congruent e (k + 2)] with n h congruent
  refine eq_neg_of_add_eq_zero_right ?_
  rw [← h, ← winding_mul congruent ((word_term hP.word.inv n).pad e) le_rfl, ← pad_mul, ← Matrix.map_mul,
    hP.word.mul_inv, map_one_matrix, pad_one, winding_one]

/-- The letters of a word of small weight are divisible by a high power of t. -/
theorem hasLateResidue_small (e : ι ↪ κ) (k : ℕ) : ∀ᶠ P in light, HasLateResidue e P k 0 := by
  have letters {P : Matrix ι ι 𝒮} {w : ℝ} (h : WeightLE P w) (hw : w < r ^ (k + 1)) :
      ∀ᶠ n in atTop, WordWith (fun a => a ∈ polys ∧ X ^ (k + 2) ∣ a) (P.map (𝒮.term n)) := by
    induction h with
    | one => exact .of_forall fun n => by rw [map_one_matrix]; exact .one
    | @step i j a P u v w hij ha hP sum ih =>
      filter_upwards [ih (by linarith [ha.nonneg]), a.conv.dvd (k + 2)] with n ih near
      rw [Matrix.map_mul, letter_map]
      exact ih.step hij ⟨a.term_mem n, by simpa using near.add (ha.dvd (n := k + 1) (by linarith [hP.nonneg]))⟩
  refine ⟨_, half_pos (r_pow_pos (k + 1)), fun P h => (letters h (half_lt_self (r_pow_pos _))).mono fun n hL => ?_⟩
  simpa only [mul_one, winding_one] using (CongruentWord.one.letters_mul (hL.pad e)).2 k le_rfl

omit [Radius] in
theorem pad_transfer (i j : ι) (a b v : Series) : pad e (transfer i j a b v) = transfer (e i) (e j) a b v := by
  simp only [transfer, pad_mul, pad_letter]

theorem 𝒮.term_star {d : ℕ} (hd : 1 ≤ d) (q : ℕ) : ∀ᶠ n in atTop, X ^ q ∣ (1 - X ^ d) * 𝒮.term n (𝒮.star d) - 1 :=
  ((𝒮.star d).conv.dvd q).mono fun n h => by
    have := h.mul_left (1 - X ^ d)
    rwa [mul_sub, 𝒮.mul_lim_star hd] at this

theorem hasLateResidue_rotation {i j : ι} {d : ℕ} (hij : i ≠ j) (hd : 2 ≤ d) :
    HasLateResidue e (rotation i j d) k (if k = d then 1 else 0) := by
  filter_upwards [𝒮.term_star (d := d) (by omega) (k + 2)] with n inverse
  have w : InEL (carry i j d) := inEL_transfer hij
  rw [rotation, Matrix.map_mul, pad_mul, map_inv_word _ w, ← pad_inv (word_term w n).unit]
  simp only [carry, map_transfer, pad_transfer, map_pow, map_one, 𝒮.term_t]
  exact winding_rotation (e.injective.ne hij) hd (𝒮.term_mem _ n) inverse le_rfl

theorem hasLateResidue_exchange {i j l : ι} {d : ℕ} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hd : 1 ≤ d) :
    HasLateResidue e (exchange i j l d) k (halfTurns d k) := by
  filter_upwards [𝒮.term_star hd (k + 2)] with n inverse
  simp only [exchange, Matrix.map_mul, pad_mul, carry, map_transfer, pad_transfer, map_pow, map_one, 𝒮.term_t]
  exact winding_exchange (e.injective.ne hij) (e.injective.ne hil) (e.injective.ne hjl) hd (𝒮.term_mem _ n)
    inverse le_rfl

variable [ThreeIndices ι] [Nonempty ι] (e)

/-- Every closed word has residues, because the small loops and the rotations do, and they generate. -/
theorem Closed.hasLateResidue (hP : Closed P) (k : ℕ) : HasLateResidue e P k (lateResidues e P k) := by
  have group : ContainsSmallLoops fun P => Closed P ∧ ∃ c, HasLateResidue e P k c :=
    { word := fun h => h.1.word
      one := ⟨.one, 0, .one⟩
      mul := fun ⟨hP, _, h⟩ ⟨hQ, _, h'⟩ => ⟨hP.mul hQ, _, h.mul h' hP hQ⟩
      inv := fun ⟨hP, _, h⟩ => ⟨hP.inv, _, h.inv hP⟩
      closed := And.left
      small := (hasLateResidue_small e k).mono fun _ h hP => ⟨hP, 0, h⟩ }
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨i, hij, -⟩ := third j j
  obtain ⟨-, c, h⟩ := group.all_closed
    (fun d hd => ⟨i, j, hij, closed_rotation hij (by omega), _, hasLateResidue_rotation hij hd⟩) hP
  rwa [h.eq]

/-- **The residues of the late terms have the properties that unwinding needs.** -/
theorem residueMap_lateResidues : ResidueMap (lateResidues e) where
  mul _ hP hQ := ((hP.hasLateResidue e _).mul (hQ.hasLateResidue e _) hP hQ).eq
  small _ := (hasLateResidue_small e _).mono fun _ h => h.eq
  rotation_self hij hd := by rw [(hasLateResidue_rotation hij hd).eq, ite_eq_left rfl]
  rotation_other hij hd _ ne := by rw [(hasLateResidue_rotation hij hd).eq, ite_eq_right ne]
  exchange hij hil hjl hd _ := (hasLateResidue_exchange hij hil hjl hd).eq

end ShiftConjugacy
