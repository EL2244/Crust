import Vrf.Vole.Gadget.Proof.General
import Vrf.Vole.Gadget.Words
/-! # Checks on words, for the kernel

A place is good, and moduli fit, if short computations on numbers return `true`. -/
namespace Vrf.Vole.Crt
open Polynomial Vrf.Math Finset

section
variable {S : ℕ → Prop} (add : ∀ a c, S a → S c → S (a ^^^ c))
include add
theorem reduce_iff {B : List ℕ} (hB : ∀ r ∈ B, S r) (w : ℕ) : S (reduce B w) ↔ S w := by
  induction B generalizing w with
  | nil => rfl
  | cons r B ih =>
    have hr := hB r (by simp)
    refine (ih (fun r h => hB r (by simp [h])) _).trans ?_
    dsimp only; split
    · exact ⟨fun h => by simpa using add _ _ h hr, fun h => add _ _ h hr⟩
    · rfl
theorem basis_mem {l : List ℕ} (hl : ∀ w ∈ l, S w) : ∀ r ∈ basis l, S r := by
  refine List.foldlRecOn (motive := fun B => ∀ r ∈ B, S r) l _ (by simp) fun B hB w hw => ?_
  split
  · exact hB
  · intro r hr
    rcases List.mem_append.1 hr with h | h
    · exact hB r h
    · rw [List.mem_singleton.1 h]; exact (reduce_iff add hB w).2 (hl w hw)
theorem mem_of_reduce (zero : S 0) {l : List ℕ} (hl : ∀ w ∈ l, S w) {w : ℕ} (h : reduce (basis l) w = 0) : S w :=
  (reduce_iff add (basis_mem add hl) w).1 (h ▸ zero)
end
theorem bit_ofBits {n : ℕ} (f : Fin n → Bool) (i : Fin n) : bit (Nat.ofBits f) i = if f i then 1 else 0 := by
  simp [bit]
theorem bit_mul (a i c j : ℕ) : bit a i * bit c j = if a.testBit i && c.testBit j then 1 else 0 := by
  unfold bit; cases a.testBit i <;> cases c.testBit j <;> rfl

namespace Place
variable (P : Place)
theorem bit_pack (f : ℕ → ℕ → Bool) (x : Fin P.deg × Fin P.deg) :
    bit (P.pack f) (finProdFinEquiv x) = if f x.1 x.2 then 1 else 0 := by
  have := x.2.2
  rw [pack, bit_ofBits]
  simp [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt this), Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
def column (x : Fin P.deg × Fin P.deg) : ℕ := Nat.ofBits fun e : P.Form => P.forms[e].testBit x.1 && P.forms[e].testBit x.2
def check : Bool := P.modulus != 0 && (!P.inf || P.modulus == 2 ^ P.deg) &&
  (List.finRange _).all (fun e : P.Form =>
    reduce (basis (((List.finRange _).product (List.finRange _)).map P.column)) (2 ^ e.val) == 0) &&
  (List.finRange _).all (fun t : Fin P.deg => reduce (basis (P.forms.map fun w => P.pack fun i j => w.testBit i && w.testBit j))
    (P.pack fun i j => (Faest.pmod (2 ^ (i + j)) P.modulus).testBit t) == 0) &&
  P.forms.all fun w => (List.finRange P.deg).any fun t => w.testBit t
theorem good_of_check (h : P.check = true) : P.Good := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, List.any_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, fun i => h2.resolve_left (by simp [i]), LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun y z => funext fun e => ?_),
    fun t => ?_, fun e z => ?_⟩
  · have := mem_of_reduce (S := fun w => ∑ e : P.Form, y e * bit w e = 0)
      (fun a c ha hc => by simp only [bit_xor, mul_add, sum_add_distrib, ha, hc, add_zero]) (by simp [bit])
      (fun w hw => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw
        have := congrFun z x
        rw [squares, Fintype.linearCombination_apply, Finset.sum_apply] at this
        simp only [column, bit_ofBits, ← bit_mul]; exact this) (h3 e (List.mem_finRange e))
    simpa [bit, Nat.testBit_two_pow, Fin.val_inj] using this
  · have := mem_of_reduce (S := fun w => (fun x => bit w (finProdFinEquiv x)) ∈ P.squares.range)
      (fun a c ha hc => by simp only [bit_xor]; exact P.squares.range.add_mem ha hc)
      (by simp only [bit, Nat.zero_testBit]; exact P.squares.range.zero_mem)
      (fun w hw => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
        obtain ⟨e, rfl⟩ := List.mem_iff_get.1 hv
        exact ⟨Pi.single e 1, funext fun x => by rw [bit_pack, ← bit_mul]; simp [squares]⟩) (h4 t (List.mem_finRange t))
    convert this using 2 with x
    rw [bit_pack, target, residue_apply, ← poly_two_pow, ← poly_pmod h1, coeff_poly, bit]
  · obtain ⟨t, -, ht⟩ := h5 P.forms[e] (List.getElem_mem _)
    have := LinearMap.congr_fun z (Pi.single t 1)
    simp [form, bit] at this
    exact Bool.false_ne_true (this.symm.trans ht)
end Place

theorem places_good (k : Fin 25) : (places k).Good := Place.good_of_check _ (by revert k; decide +kernel)
theorem fit_of_fits {τ : ℕ} {d w : Fin τ → ℕ} (h : fits d w) :
    Fit (∑ i, d i) (fun i => d i - 1) (fun _ => True) (fun i => poly (w i)) places := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e : ∀ i, d i - 1 + 1 = d i := fun i => Nat.sub_add_cancel (h1 i).2.2
  refine ⟨fun i => ?_, places_good, fun i j d => isCoprime_of_coprime (h2 i j d), fun i k _ => isCoprime_of_coprime (h3 i k),
    fun k l d hk hl => isCoprime_of_coprime (k := 40) ?_, by decide +kernel, by simp [e], fun k => le_trans ?_ h4, h5, ?_⟩
  · rw [e, ← (h1 i).2.1]; exact poly_isMonicOfDegree (h1 i).1
  · revert k l; decide +kernel
  · revert k; decide +kernel
  · rw [show ∑ k, (places k).deg = 127 by decide +kernel]; simp [e, add_comm]
end Vrf.Vole.Crt
