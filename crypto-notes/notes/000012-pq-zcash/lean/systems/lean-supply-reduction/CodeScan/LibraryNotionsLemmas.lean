import Validator.AddOns
import Validator.Serial
/-! What the instances that the scan does not read, and the library notions under the statement, mean. -/
open ByteValidator
namespace LibraryMeanings
theorem ty : ByteValidator.Supply ByteValidator.theV ∧ ByteValidator.Level ByteValidator.theV := ByteValidator.supply
theorem tyX : ByteValidator.Reals ByteValidator.theV ∧ ByteValidator.Given ByteValidator.theV ∧ ByteValidator.Calls ByteValidator.theV := ByteValidator.extra
theorem tyS : ByteValidator.Serial ByteValidator.theV := ByteValidator.serial
theorem mulInst : ByteValidator.F.instMul = ⟨ByteValidator.F.mul⟩ := rfl
theorem fieldOps (a b : F) : ByteValidator.F.field.add a b = ByteValidator.F.instAdd.add a b ∧ ByteValidator.F.field.mul a b = ByteValidator.F.mul a b ∧ ByteValidator.F.field.zero = ByteValidator.F.instZero.zero ∧
    ByteValidator.F.field.one = ByteValidator.F.instOne.one := ⟨rfl, rfl, rfl, rfl⟩
/-- add and mul fix the ring and the inverse; a Fintype is unique. -/
theorem fieldUnique (f : Field F) (h : ∀ a b, f.add a b = ByteValidator.F.instAdd.add a b) (k : ∀ a b, f.mul a b = ByteValidator.F.mul a b) : f.toCommRing = ByteValidator.F.field.toCommRing :=
  CommRing.ext (funext fun a => funext fun b => h a b) (funext fun a => funext fun b => k a b)
theorem invUnique (a b : F) (h : ByteValidator.F.mul a b = 1) : ByteValidator.F.field.inv a = b ∧ ByteValidator.F.field.inv 0 = 0 := ⟨inv_eq_of_mul_eq_one_right (G := F) h, inv_zero (G₀ := F)⟩
theorem finUnique (α : Type) (a b : Fintype α) : a = b := Subsingleton.elim a b
theorem cardF : Fintype.card F = 2 ^ 128 := ByteValidator.F.card
theorem cardW : Fintype.card (Wd 64) = 256 ^ 64 := (card_vector (α := Byte) 64).trans (by simp)
theorem prOne {Ω : Type} [Fintype Ω] [Nonempty Ω] : Pr (fun _ : Ω => True) = 1 := by simp [Pr, mean]
theorem prCount {Ω : Type} [Fintype Ω] (E : Ω → Prop) : Pr E = (Nat.card {ω // E ω} : ℝ) / Nat.card Ω := by
  classical simp [Pr, mean, Fintype.card_subtype]
theorem prHalf : Pr (fun b : Bool => b = true) = 1 / 2 := by simp [Pr, mean]
theorem chanceOne (V c f A T N) : chance V c f A T N (fun _ _ _ => True) = 1 :=
  have : Nonempty (Wd 64) := ⟨⟨ByteValidator.zero 64, by simp [ByteValidator.zero]⟩⟩; prOne
theorem readsLe {V} (Γ : Game V) {T N} (ω : Tape T) (τ : Fin N → Tape T) (j) : Γ.reads ω τ j ≤ N ∧
    (Γ.want ω j ⊆ Γ.cover ω τ j (Γ.reads ω τ j) ∨ Γ.reads ω τ j = N) ∧ ∀ n < Γ.reads ω τ j, ¬ Γ.want ω j ⊆ Γ.cover ω τ j n :=
  ⟨Nat.sInf_le (Or.inr rfl), Nat.sInf_mem (s := {n | Γ.want ω j ⊆ Γ.cover ω τ j n ∨ n = N}) ⟨N, Or.inr rfl⟩, fun _ h e => Nat.notMem_of_lt_sInf h (Or.inl e)⟩
theorem enc {α} (s : Set α) (h : s.encard ≤ 2 ^ 44) : ∃ l : List α, l.length ≤ 2 ^ 44 ∧ ∀ a ∈ s, a ∈ l := by
  have f : s.Finite := Set.finite_of_encard_le_coe (k := 2 ^ 44) (by exact_mod_cast h)
  refine ⟨f.toFinset.toList, ?_, by simp⟩
  rw [f.encard_eq_coe_toFinset_card] at h; rw [Finset.length_toList]; exact_mod_cast h
theorem sci : (0.7071 : ℝ) = 7071 / 10000 := by norm_num
theorem realOrd (a b c d : ℕ) (h : 0 < b) (k : 0 < d) : (a : ℝ) / b ≤ c / d ↔ a * d ≤ c * b := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast Iff.rfl
theorem polyDiv (P D : Polynomial F) (h : D ≠ 0) : D * (P / D) + P % D = P ∧ (P % D).degree < D.degree :=
  ⟨EuclideanDomain.div_add_mod P D, EuclideanDomain.mod_lt P h⟩
theorem clog (n k : ℕ) : Nat.clog 2 n ≤ k ↔ n ≤ 2 ^ k := Nat.clog_le_iff_le_pow (by decide)
theorem rot0 (x : UInt64) : Fast.rot x 0 = x := by simp [Fast.rot, ← UInt64.toNat_inj]
theorem hEmpty : (H []).take 8 = [0x36, 0x7A, 0x32, 0x9D, 0xAF, 0xEA, 0x87, 0x1C] := by rw [Fast.H_fast]; decide +kernel
end LibraryMeanings
#print axioms LibraryMeanings.ty
#print axioms LibraryMeanings.tyX
#print axioms LibraryMeanings.fieldUnique
#print axioms LibraryMeanings.chanceOne
#print axioms LibraryMeanings.hEmpty
