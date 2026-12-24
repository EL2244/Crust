import LpnToLwe.Definitions
import LpnToLwe.Circuits.Programming
import Shared.Probability.Basic

/-!
# A function that runs in small space is a program

A computation that never holds more than `S` bits can be given named registers, since a register is always free for the
next bit. The output of the resulting program consists of the bits of the function and of zeros, in fixed places. So the
program is as hard to invert as the function.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Finset

variable {ℓ R n S τ τ' : ℕ}

namespace Program
variable (p : Program R n) (s : Step R) (σ : Str ℓ)

theorem registers_snoc {t : ℕ} (ht : t ≤ n) : registers (Fin.snoc p s) σ t = p.registers σ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [registers, ih (by omega), Fin.snoc, show t < n from ht, show t < n + 1 by omega]

theorem registers_snoc_last : registers (Fin.snoc p s) σ (n + 1) = s.apply (p.registers σ n) := by
  simp [registers, registers_snoc, Fin.snoc]

theorem bitsOf_output_snoc : bitsOf (output (ℓ := ℓ) (Fin.snoc p s)) = insert
    (fun σ => if s.marked then s.op (p.registers σ n s.left) (p.registers σ n s.right) else 0) (bitsOf p.output) := by
  have earlier (σ : Str ℓ) (t : Fin n) := p.registers_snoc s σ (t := t + 1) t.2
  ext z
  simp [bitsOf, Fin.exists_fin_succ', output, registers_snoc_last, earlier, Step.apply, or_comm, eq_comm (a := z)]

end Program

/-- Some program with `R` registers and at most `τ` steps ends with the bits `held` in its registers. It outputs only
zeros and bits of `wanted`, among them all those in `done`. -/
def Realizes (wanted : Set (Str ℓ → F2)) (R τ : ℕ) (held done : Set (Str ℓ → F2)) : Prop :=
  ∃ n ≤ τ, ∃ p : Program R n,
    held ⊆ bitsOf (p.registers · n) ∧ bitsOf p.output ⊆ insert 0 wanted ∧ done ∩ wanted ⊆ bitsOf p.output

namespace Realizes
variable {B H H' D D' : Set (Str ℓ → F2)} {I Z : Finset (Str ℓ → F2)}

theorem mono (h : Realizes B R τ H D) (hτ : τ ≤ τ') (hH : H' ⊆ H) (hD : D' ⊆ D) : Realizes B R τ' H' D' :=
  let ⟨n, le, p, held, sound, done⟩ := h
  ⟨n, le.trans hτ, p, hH.trans held, sound, fun _ h => done ⟨hD h.1, h.2⟩⟩

/-- A new bit goes to a free register, and is marked if it is wanted. -/
theorem step (h : Realizes B R τ Z D) (room : #Z < R) (op : F2 → F2 → F2) {a b : Str ℓ → F2}
    (ha : a ∈ insert 0 (Z : Set (Str ℓ → F2))) (hb : b ∈ insert 0 (Z : Set (Str ℓ → F2))) :
    Realizes B R (τ + 1) (insert (fun σ => op (a σ) (b σ)) Z) (insert (fun σ => op (a σ) (b σ)) D) := by
  classical
  obtain ⟨n, le, p, held, sound, done⟩ := h
  choose home stored using fun z : Z => held z.2
  obtain ⟨free, unused⟩ : ∃ r, ∀ z, home z ≠ r := by
    by_contra! onto
    exact room.not_ge (by simpa using Fintype.card_le_of_surjective home onto)
  have operand {a} (ha : a ∈ insert 0 (Z : Set (Str ℓ → F2))) : ∃ r c, ∀ σ, c * p.registers σ n r = a σ :=
    ha.elim (fun h => ⟨free, 0, by simp [h]⟩) fun h =>
      ⟨home ⟨a, h⟩, 1, fun σ => (one_mul _).trans (congrFun (stored ⟨a, h⟩) σ)⟩
  obtain ⟨left, c, first⟩ := operand ha
  obtain ⟨right, d, second⟩ := operand hb
  refine ⟨n + 1, by omega,
    Fin.snoc p ⟨free, left, right, fun x y => op (c * x) (d * y), (fun σ => op (a σ) (b σ)) ∈ B⟩, ?_, ?_⟩
  · simp only [Program.registers_snoc_last, Step.apply, first, second]
    exact Set.insert_subset ⟨free, by simp⟩ fun z hz => ⟨home ⟨z, hz⟩, by simpa [unused] using stored ⟨z, hz⟩⟩
  · simp only [Program.bitsOf_output_snoc, first, second, decide_eq_true_eq]
    refine ⟨Set.insert_subset ?_ sound, ?_⟩
    · split_ifs with wanted
      exacts [.inr wanted, .inl rfl]
    · rintro z ⟨rfl | old, wanted⟩
      exacts [.inl (by simp only [wanted, ite_true]), .inr (done ⟨old, wanted⟩)]

theorem holds [DecidableEq (Str ℓ → F2)] (h : Realizes B R τ I D) (room : #I + S < R)
    (run : Holds (I : Set (Str ℓ → F2)) S τ' Z) : Realizes B R (τ + τ') ↑(I ∪ Z) D := by
  induction run with
  | start => exact h.mono (by omega) (by simp) subset_rfl
  | @step _ Z _ a b op run ha hb new _ ih =>
    have := run.card_le
    refine (ih.step ((card_union_le _ _).trans_lt (by omega)) op (a := a) (b := b) (by rwa [coe_union])
      (by rwa [coe_union])).mono le_rfl (fun z hz => ?_) (Set.subset_insert _ _)
    exact (mem_union.1 hz).elim (fun h => .inr (mem_union_left _ h)) fun h => (new z h).imp_right (mem_union_right _)

/-- Compute one more output bit, and keep only the input. -/
theorem computes {f : Str ℓ → F2} (h : Realizes B R τ I D) (room : #I + S < R)
    (hf : Computes (I : Set (Str ℓ → F2)) S τ' {f}) : Realizes B R (τ + (τ' + 1)) I (insert f D) := by
  obtain ⟨Z, run, result⟩ := hf
  have := run.card_le
  exact ((h.holds room run).step ((card_union_le _ _).trans_lt (by omega)) (fun x _ => x) (a := f)
    (.inr (coe_union I Z ▸ result rfl)) (.inl rfl)).mono le_rfl (fun z hz => .inr (mem_union_left _ hz)) subset_rfl

end Realizes

/-- A one-way function whose output bits each take `S` registers and `τ` steps makes its input length good. -/
theorem goodLength_of_oneWay {Y : Type} [Bits Y] [Faithful Y] {f : Str ℓ → Y} {h space time : ℝ}
    (computes : ∀ j, Computes (bitsOf id) S τ {fun σ => bit j (f σ)}) (hard : OneWay f ⌊(2 : ℝ) ^ h⌋₊ (1 / 2))
    (large : 200 ≤ h) (hspace : (ℓ + S + 1 : ℕ) ≤ space) (htime : (len Y * (τ + 1) : ℕ) ≤ time) :
    GoodLength ℓ h space time := by
  classical
  obtain ⟨I, few, input⟩ : ∃ I : Finset (Str ℓ → F2), #I ≤ ℓ ∧ ↑I = bitsOf (id : Str ℓ → Str ℓ) :=
    ⟨univ.image fun r σ => σ r, card_image_le.trans (by simp), by simp [bitsOf]⟩
  have compiled (T : Finset (Idx Y)) :
      Realizes (bitsOf fun σ => bits (f σ)) (ℓ + S + 1) (#T * (τ + 1)) I ((fun j σ => bit j (f σ)) '' T) := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨0, Nat.zero_le _, Fin.elim0, input ▸ bitsOf_subset.2 fun r => ⟨⟨r, by omega⟩, by simp [Program.registers]⟩,
        bitsOf_subset.2 fun t => t.elim0, by simp⟩
    | insert j T new ih =>
      rw [card_insert_of_notMem new, Nat.succ_mul, coe_insert, Set.image_insert_eq]
      exact ih.computes (S := S) (by omega) (input ▸ computes j)
  obtain ⟨n, steps, p, -, sound, complete⟩ := compiled univ
  have layout (t : Fin n) : ∃ w ∈ inputs Y, ∀ σ, w (f σ) = p.output σ t := by
    obtain zero | ⟨j, same⟩ := sound ⟨t, rfl⟩
    exacts [⟨_, const_mem_inputs 0, fun σ => (congrFun zero σ).symm⟩, ⟨_, bit_mem_inputs j, congrFun same⟩]
  choose w wire written using layout
  refine ⟨h, _, n, .pure p, le_rfl, by omega, hspace, htime.trans' (Nat.cast_le.2 (card_idx (α := Y) ▸ steps)),
    fun A hA => ?_⟩
  have half : (2 : ℝ) ^ (-h / 100) ≤ 2⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [large])).trans_eq (Real.rpow_neg_one 2)
  refine le_trans (le_trans (Law.pr_mono _ (E := fun σ => p.output (A (p, p.output σ)) = p.output σ) fun σ same => ?_)
    (hard (fun y => A (p, fun t => w t y)) (hA.comp_proj ((IsProj.const p).prodMk fun j => wire j.1))))
    (by linarith only [half])
  refine Faithful.inj (funext fun j => ?_)
  obtain ⟨t, place⟩ := complete ⟨⟨j, mem_univ j, rfl⟩, j, rfl⟩
  simp only [written]
  exact (congrFun place _).symm.trans ((congrFun same t).trans (congrFun place σ))

end LpnToLwe
