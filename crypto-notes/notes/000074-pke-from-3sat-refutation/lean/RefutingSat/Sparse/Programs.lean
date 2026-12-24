import RefutingSat.Forger.Tree
import PlainMinRank.Definitions.Primitives

/-!
# The branching-program generator (Section 11.7)

The first outputs of the tree generator are small formulas. We turn them into one product of matrices in the way of
Ben-Or and Cleve: each matrix adds a multiple of one register to another, and a commutator of two such steps multiplies.
-/

noncomputable section
namespace RefutingSat.Sparse
open Complexity Cryptography Matrix PlainMinRank

variable {X R : Type} [Bits X] [Fintype R] [DecidableEq R] {Q Q' : ℕ} {F F' : X → (R → F2) → R → F2}

/-- The linear map `F x` on the registers is a product of at most `Q` matrices, each selected by one bit of `x`. -/
def IsProduct (Q : ℕ) (F : X → (R → F2) → R → F2) : Prop :=
  ∃ steps : List (Idx X × (F2 → Matrix R R F2)), steps.length ≤ Q ∧
    ∀ x v, v ᵥ* (steps.map fun s => s.2 (bit s.1 x)).prod = F x v

theorem IsProduct.mono (h : IsProduct Q F) (longer : Q ≤ Q') (same : ∀ x v, F x v = F' x v) : IsProduct Q' F' :=
  Exists.imp (fun _ h => ⟨h.1.trans longer, fun x v => (h.2 x v).trans (same x v)⟩) h

theorem IsProduct.andThen (h : IsProduct Q F) (h' : IsProduct Q' F') : IsProduct (Q + Q') fun x v => F' x (F x v) := by
  obtain ⟨⟨l, short, runs⟩, l', short', runs'⟩ := And.intro h h'
  refine ⟨l ++ l', by rw [List.length_append]; omega, fun x v => ?_⟩
  rw [List.map_append, List.prod_append, ← vecMul_vecMul, runs, runs']

/-- Register `i`, multiplied by the value of a formula, can be added to register `j`. -/
theorem _root_.RefutingSat.HasFormula.isProduct [Nonempty (Idx X)] {f : X → F2} {s d : ℕ} (h : HasFormula f s d)
    (third : ∀ i j : R, ∃ k, k ≠ i ∧ k ≠ j) {i j : R} (ne : i ≠ j) :
    IsProduct (s * 2 ^ d) fun x v r => v r + if r = j then v i * f x else 0 := by
  induction h generalizing i j with
  | @input f mem =>
    obtain ⟨p, φ, reads⟩ : ∃ (p : Idx X) (φ : F2 → F2), ∀ x, f x = φ (bit p x) := by
      rcases mem with ⟨p, rfl⟩ | ⟨c, rfl⟩
      exacts [⟨p, id, fun _ => rfl⟩, ⟨Classical.arbitrary _, fun _ => c, fun _ => rfl⟩]
    refine ⟨[(p, fun b => transvection i j (φ b))], le_rfl, fun x v => funext fun r => ?_⟩
    suffices (v ᵥ* single i j (f x)) r = if r = j then v i * f x else 0 by simpa [transvection, vecMul_add, reads]
    simp [vecMul, dotProduct, single_apply, ite_and, eq_comm (a := j)]
  | add _ _ first second =>
    refine ((first ne).andThen (second ne)).mono (add_mul ..).ge fun x v => funext fun r => ?_
    by_cases h : r = j <;> simp [h, ne, mul_add, add_assoc]
  | @mul f g _ _ _ _ _ first second =>
    obtain ⟨k, ki, kj⟩ := third i j
    have once := (first ki.symm).andThen (second kj)
    refine (once.andThen once).mono (le_of_eq (by ring)) fun x v => funext fun r => ?_
    simp only [ite_eq_right ne, ite_eq_right ki.symm, ite_eq_right kj, ite_true]
    generalize v r = a, v i = b, v k = c, f x = y, g x = z
    split_ifs <;> revert a b c y z <;> decide
  | mono _ larger deeper ih =>
    exact (ih ne).mono (Nat.mul_le_mul larger (Nat.pow_le_pow_right two_pos deeper)) fun _ _ => rfl

/-- Many outputs are computed from one source register. -/
theorem isProduct_outputs {f : R → X → F2} {source : R} (T : Finset R) (apart : source ∉ T)
    (each : ∀ j ∈ T, IsProduct Q fun x v r => v r + if r = j then v source * f j x else 0) :
    IsProduct (T.card * Q) fun x v r => v r + if r ∈ T then v source * f r x else 0 := by
  induction T using Finset.induction with
  | empty => exact ⟨[], Nat.zero_le _, by simp⟩
  | insert j T new ih =>
    rw [Finset.mem_insert, not_or] at apart
    refine ((ih apart.2 fun j h => each j (Finset.mem_insert_of_mem h)).andThen
      (each j (Finset.mem_insert_self ..))).mono
      (by rw [Finset.card_insert_of_notMem new, Nat.succ_mul]) fun x v => funext fun r => ?_
    by_cases h : r = j <;> simp [h, new, apart.2]

/-- The first `2 ^ h` outputs of the tree generator form a branching-program generator. -/
theorem _root_.RefutingSat.HasGenerator.hasProgramGenerator {w N L S h d : ℕ}
    (generator : HasGenerator (2 ^ w) N w (L + 2))
    (size : S ≤ 2 ^ L) (few : 2 ^ h ≤ N) (room : h + 2 * ((h + 1) * w) + 2 ≤ d) :
    Circuits.classical.HasProgramGenerator h (w + 2) d S (1 / 2 ^ L) := by
  obtain ⟨ι, _, _, G, simple, looks⟩ := generator
  obtain ⟨seed, looks⟩ := looks _ few
  let some_bit : Idx (Str (2 ^ w) × (ι → F2)) := .inl ⟨0, ()⟩
  have := Nonempty.intro some_bit
  have : NeZero d := ⟨by omega⟩
  have fits : 2 ^ h < 2 ^ d := Nat.pow_lt_pow_right one_lt_two (by omega)
  have three : 2 ^ 1 < 2 ^ d := Nat.pow_lt_pow_right one_lt_two (by omega)
  -- The first matrix moves to the source register, and the others compute the outputs.
  let source : Fin (2 ^ d) := ⟨2 ^ h, fits⟩
  let outputs := Finset.univ.image (Fin.castLE fits.le)
  have low (j) (mem : j ∈ outputs) : j.val < 2 ^ h := by obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 mem; exact n.2
  obtain ⟨rest, short, runs⟩ := isProduct_outputs (f := fun j : Fin (2 ^ d) => G j) (source := source) outputs
    (fun mem => lt_irrefl _ (low _ mem)) fun j mem =>
      (simple h j (low j mem)).1.isProduct (Fin.exists_ne_and_ne_of_two_lt · · three) (Fin.ne_of_val_ne (low j mem).ne')
  let steps := ((some_bit, fun _ => Matrix.of fun _ => Pi.single source 1) :: rest).reverse
  let read (i : Fin steps.length) : Fin (2 ^ w) := Sum.elim (·.1) (fun _ => 0) steps[i.val].1
  let program (χ : ι → F2) (i : Fin steps.length) (symbol : Str d) : Mat (2 ^ d) (2 ^ d) :=
    steps[i.val].2 (bit steps[i.val].1 (fun _ => symbol 0, χ))
  have computes (x : Str (2 ^ w) × (ι → F2)) (n : Fin (2 ^ h)) :
      (List.ofFn fun i => program x.2 i fun _ => x.1 (read i)).reverse.prod 0 (Fin.castLE fits.le n) = G n x := by
    have selected (p : Idx (Str (2 ^ w) × (ι → F2))) :
        bit p ((fun _ => x.1 (Sum.elim (·.1) (fun _ => 0) p), x.2) : Str (2 ^ w) × (ι → F2)) = bit p x := by
      rcases p with _ | _ <;> rfl
    simp only [program, read, selected]
    rw [List.ofFn_getElem_eq_map steps fun s => s.2 (bit s.1 x), ← List.map_reverse, List.reverse_reverse,
      List.map_cons, List.prod_cons]
    refine (congrFun (runs x (Pi.single source 1)) _).trans ?_
    dsimp only
    rw [ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ n)), Pi.single_eq_of_ne (Fin.ne_of_val_ne n.2.ne)]
    simp
  refine ⟨fits.le, 2 ^ w, steps.length, read, seed.map fun x => (program x.2, fun p _ => x.1 p),
    Nat.pow_lt_pow_right one_lt_two (by omega), by simp [steps], ?_, ?_⟩
  · rw [List.length_reverse]
    calc rest.length ≤ 2 ^ h * (2 ^ ((h + 1) * w) * 2 ^ ((h + 1) * w)) :=
          short.trans (Nat.mul_le_mul_right _ (Finset.card_image_le.trans (by simp)))
      _ < _ := by rw [← pow_add, ← pow_add]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
  · have circ : LocalCirc (fun p : (ι → F2) × Str (2 ^ h) => (program p.1, p.2)) (2 ^ 0) :=
      .prodMk (.pi fun i => .pi fun _ => (IsShift.of_F2 steps[i.val].2).localCirc.comp_proj
        (((IsProj.const _).prodMk IsProj.id.fst).bit _)) IsProj.id.snd.localCirc
    have mapped := looks.map_level (L := L) circ le_rfl
    rw [← unif_prod_unif, ← Law.map_prod_map _ _ program fun y => y, Law.map_id] at mapped
    have := mapped.prod_map_fst.mono size ((two_mul _).ge.trans (mul_inv_two_pow_le (L := L) 2 (by norm_num) le_rfl))
    simpa only [Circuits.Indist, Law.map_map, computes] using this

end RefutingSat.Sparse
