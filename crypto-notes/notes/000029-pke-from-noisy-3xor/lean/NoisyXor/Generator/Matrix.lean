import NoisyXor.Generator.Feedback
import NoisyXor.Generator.SumOfCopies
import Shared.Probability.Part

/-! # From words to a noisy lookup matrix (the second half of Lemma 6.4)

Keep the first bit of every word. A row is the sum of `ν` independent copies of this string, which makes the advantage
tiny. All rows share the public strings. A function of `K` words becomes a sum of products, with one product for each
value of the words. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography

/-- A function of a few lookups is a sum of products of bits, each of which depends on one pointer. -/
theorem exists_sum_of_products {Slot Value : Type} (Pointer : Type) [Fintype Slot] [Nonempty Slot] [Fintype Value] {K R : ℕ}
    (few : Fintype.card Slot ≤ K) (values : Fintype.card Value ^ Fintype.card Slot ≤ R) :
    ∃ slot : Fin K → Slot, ∀ (Φ : (Slot → Value) → F2) (T : Slot → Pointer → Value), ∃ S : Fin R → Fin K → Pointer → F2,
      ∀ p : Slot → Pointer, ∑ ι, ∏ a, S ι a (p (slot a)) = Φ fun a => T a (p a) := by
  classical
  obtain ⟨e⟩ : Nonempty (Slot ↪ Fin K) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  obtain ⟨number⟩ : Nonempty ((Slot → Value) ↪ Fin R) := Function.Embedding.nonempty_of_card_le (by simpa using values)
  obtain ⟨slot, onto⟩ : ∃ slot : Fin K → Slot, Function.Surjective slot := ⟨_, Function.invFun_surjective e.injective⟩
  refine ⟨slot, fun Φ T =>
    ⟨fun ι a π => if ∃ v, number v = ι ∧ Φ v = 1 ∧ T (slot a) π = v (slot a) then 1 else 0, fun p => ?_⟩⟩
  have product (ι : Fin R) :
      (∏ a, if ∃ v, number v = ι ∧ Φ v = 1 ∧ T (slot a) (p (slot a)) = v (slot a) then 1 else 0 : F2) =
        if (number fun a => T a (p a)) = ι ∧ (Φ fun a => T a (p a)) = 1 then 1 else 0 := by
    refine (F2.prod_eq_ite _ _ ⟨fun h a _ => ite_eq_left ⟨_, h.1, h.2, rfl⟩, fun h => ?_⟩).symm
    have agrees (b : Slot) : ∃ v, number v = ι ∧ Φ v = 1 ∧ T b (p b) = v b := by
      obtain ⟨a, rfl⟩ := onto b
      by_contra no
      exact zero_ne_one ((ite_eq_right no).symm.trans (h a (Finset.mem_univ a)))
    obtain ⟨v, rfl, one, -⟩ := agrees (Classical.arbitrary Slot)
    obtain rfl : (fun a => T a (p a)) = v := funext fun b => by
      obtain ⟨v', same, -, eq⟩ := agrees b
      rw [eq, number.injective same]
    exact ⟨rfl, one⟩
  simp only [product, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact (F2.eq_ite _).symm

namespace WordGenerator
variable {G : GateSet} {I : Type} [Fintype I] {l h h' K K' M₀ H q γ ν N L : ℕ} [NeZero h']
  (g : WordGenerator G I l h h' K M₀ q (2 ^ γ) (2 ^ (γ + 30 * ν)) (1 / 4)) (address : Str N ↪ I)

/-- One row of the matrix. -/
def row (w : Fin ν → g.Public) (κ : Fin ν → g.Key) : Str N → F2 := ∑ m, fun α => g.word (w m) (κ m) (address α) 0

/-- By the XOR lemma, one row is pseudorandom with a tiny advantage. -/
theorem row_pseudorandom (hν : ν = 2 * L + N + 3) :
    LooksUniformGiven G (2 ^ (γ + 3 * ν)) (1 / 2 ^ (2 * L)) (g.pub.iid (Fin ν))
      fun w => (g.key.iid (Fin ν)).map (g.row address w) := by
  have uniform : (law fun (words : I → Str h') α => words (address α) 0) = unif (Str N → F2) := by
    refine (law_comp (law_restrict (Ω := Str h') address.injective) fun words α => words α 0).trans ?_
    rw [law_pi_eq_pi fun (_ : Str N) (word : Str h') => word 0, unif_pi]
    exact congrArg Law.pi (funext fun _ => law_apply 0)
  have copy := g.pseudorandom.map (by fun_prop) uniform
  refine (copy.sum_of_copies (N := N) (by simp) hν.ge (by omega)).congr fun w => ?_
  simp only [Law.map_map]
  rw [Law.pi_map (fun _ : Fin ν => g.key) fun m κ α => g.word (w m) κ (address α) 0]
  rfl

theorem row_circuit (κ : Fin ν → g.Key) : HasCirc (g.row address · κ) (ν * (2 ^ γ + 2 ^ N)) := by
  have bits : IsProj fun (words : I → Str h') α => words (address α) 0 := by fun_prop
  refine (HasCirc.sum Finset.univ fun m _ =>
    bits.comp_circ ((g.word_circuit (κ m)).comp_proj (IsProj.apply (δ := fun _ : Fin ν => g.Public) m))).mono ?_
  simp [len_fun]

include g address in
theorem exists_matrix (hν : ν = 2 * L + N + 3) (few : K ≤ K') (values : K * h ≤ H) :
    ∃ M : NoisyMatrix N l K' ν H, M.Secure G L ((ν * K' : ℕ) / 2 ^ q) := by
  obtain ⟨slot, expand⟩ := exists_sum_of_products (Slot := g.Slot) (Value := Str h) (Str l) (R := 2 ^ H)
      (g.few.trans few) <| by
    simpa [← pow_mul, mul_comm h] using two_pow_le ((Nat.mul_le_mul_right h g.few).trans values)
  choose S expand using fun κ => expand (g.combine (g.mask κ) · 0) (g.table κ)
  refine ⟨⟨Fin ν → g.Public, Fin ν → g.Key, g.pub.iid _, g.key.iid _, fun w α m a => g.pointer (w m) (address α) (slot a),
    fun κ m => S (κ m), g.row address⟩, fun Row _ rows => ?_, fun w α => ?_⟩
  · -- The rows are replaced one at a time, and then the pointers are computed from the public strings.
    have copies : ν ≤ 2 ^ ν := Nat.lt_two_pow_self.le
    have size : 2 ^ L + ν * 2 ^ γ + Fintype.card Row * (ν * (2 ^ γ + 2 ^ N)) ≤ 2 ^ (γ + 3 * ν) := by
      have h₁ := two_pow_le (show L ≤ γ + 2 * ν by omega)
      have h₂ := (mul_le_two_pow copies le_rfl).trans (two_pow_le (show ν + γ ≤ γ + 2 * ν by omega))
      have h₃ := (mul_le_two_pow rows (mul_le_two_pow copies (add_le_two_pow le_rfl le_rfl))).trans
        (two_pow_le (show L + (ν + (γ + N + 1)) ≤ γ + 2 * ν by omega))
      exact le_trans (by rw [pow_add 2 _ 2]; omega) (two_pow_le (show γ + 2 * ν + 2 ≤ γ + 3 * ν by omega))
    have all := ((g.row_pseudorandom address hν).mono size le_rfl).iid Row
      (.of_coins _ fun κ => (g.row_circuit address κ).with)
    replace all := all.congr fun w => (Law.pi_map (fun _ : Row => g.key.iid (Fin ν)) fun _ => g.row address w).symm
    have pointers : HasCirc (fun (w : Fin ν → g.Public) α m a => g.pointer (w m) (address α) (slot a)) (ν * 2 ^ γ) :=
      (IsProj.comp_circ (g := fun (p : Fin ν → I → g.Slot → Str l) α m a => p m (address α) (slot a)) (by fun_prop)
        (HasCirc.pi_const (f := fun (w : Fin ν → g.Public) m => g.pointer (w m)) fun m =>
          g.pointer_circuit.comp_proj (IsProj.apply (δ := fun _ : Fin ν => g.Public) m))).mono (by simp)
    refine (IndistWith.map (s' := 2 ^ L) all
      ((pointers.comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0))) le_rfl).mono le_rfl ?_
    calc _ ≤ (2 ^ L * (1 / 2 ^ (2 * L)) : ℝ) := by gcongr; exact_mod_cast rows
      _ = _ := by rw [two_mul, pow_add]; field_simp
  · -- An entry errs only if one of the copies does.
    have some := (g.key.iid (Fin ν)).pr_exists_le_card_mul_const fun m =>
      (Law.pr_pi_apply (fun _ : Fin ν => g.key) m _).trans_le (g.rare_error (w m) (address α))
    refine (Law.pr_mono _ fun κ errs => ?_).trans (some.trans ?_)
    · contrapose! errs
      simp only [NoisyMatrix.ideal, row, Finset.sum_apply, errs]
      exact Finset.sum_congr rfl fun m _ => (expand (κ m) _).symm
    · rw [Fintype.card_fin, ← mul_div_assoc, Nat.cast_mul]
      gcongr

end WordGenerator

end NoisyXor
