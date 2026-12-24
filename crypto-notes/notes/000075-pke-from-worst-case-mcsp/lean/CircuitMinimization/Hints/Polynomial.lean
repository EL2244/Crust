import BlockCiphers.SchemeSecurity.Background.Translation.SumsOfArithmeticCircuits
import CircuitMinimization.Identity.Formula
import Foundations.Bits.Renaming
import Foundations.Prob.Isolation

/-! # Consistency is a polynomial of low degree

This is the second use of the identity. A circuit may have a huge degree, but as a sum of products of K lookups at pointers of g bits it has
degree at most K (g + 1) in its description and the entries of the tables. -/

noncomputable section
namespace CircuitMinimization
open Pke Finset

/-- If sums of small arithmetic circuits are easy, then this holds whatever the parameters are called. -/
theorem sum_is_easy {α : Type} [AddCommGroup α] [Bits α] [LinearBits α] {v D B T S : ℕ} (easy : Notions.SumsEasy v D (· ≤ B) S)
    {P : α × V v → F2} (small : HasArith P T D) (room : len α + T + 1 ≤ B) : HasCirc (fun ξ => ∑ d, P (ξ, d)) S := by
  obtain ⟨e, numbered⟩ := exists_isRenaming α
  have := (Kdm.hasCirc_sum_of_sumsEasy easy (small.comp_proj ((numbered.proj_symm.comp IsProj.id.fst).prodMk IsProj.id.snd))
    fun _ le => le.trans room).comp_proj numbered.proj
  simpa only [Equiv.symm_apply_apply] using this

namespace LookupFormula
variable {n v ν K g q : ℕ} (F : LookupFormula n v ν K g)

/-- For each of q examples, the tables of its point and its label. -/
abbrev Data (q ν K g : ℕ) : Type := Fin q → (Fin ν → Fin K → V g → F2) × F2

def data (examples : Fin q → V n × F2) : Data q ν K g := fun r => (fun i k p => F.entry i k p (examples r).1, (examples r).2)

/-- The polynomial of equation (11.1), without the equations that isolate a solution. -/
def consistent (ξ : Data q ν K g) (d : V v) : F2 := ∏ r, ((∑ i, ∏ k, (ξ r).1 i k (F.pointer i k d)) + (ξ r).2 + 1)

theorem consistent_data (examples : Fin q → V n × F2) (d : V v) :
    F.consistent (F.data examples) d = if ∀ r, F.value d (examples r).1 = (examples r).2 then 1 else 0 := by
  have agree : ∀ a b : F2, a + b + 1 = 1 ↔ a = b := by decide
  exact (F2.prod_eq_ite _ _ (by simp only [agree, mem_univ, forall_const, true_implies]; rfl)).symm

theorem consistent_arith {y : ℕ} (big : 24 ≤ y) (few : ν ≤ y) (factors : K ≤ y) (pointers : 2 ^ g ≤ y) (examples : q ≤ y ^ 3) :
    HasArith (fun p : Data q ν K g × V v => F.consistent p.1 p.2) (y ^ 8) (q * (1 + K * (1 + g))) := by
  have lookup (r i k) : HasArith (fun p : Data q ν K g × V v => (p.1 r).1 i k (F.pointer i k p.2)) _ (1 + g) :=
    (HasArith.sum univ fun (a : V g) _ => (IsProj.hasArith (f := fun p : Data q ν K g × V v => (p.1 r).1 i k a) (by fun_prop)).mul
      (((hasArith_eq_const a).mono le_rfl (by simp : _ ≤ g)).comp_proj (f := fun p : Data q ν K g × V v => F.pointer i k p.2)
        (.pi fun j => .elim _ (.const 0) IsProj.id.snd))).congr fun p => by simp
  have g_le := Nat.lt_two_pow_self.le.trans pointers
  have value (r) := HasArith.sum univ fun i _ => HasArith.prod univ fun k _ => lookup r i k
  refine (HasArith.prod (d := 1 + K * (1 + g)) univ fun r _ => (((value r).mono le_rfl (by simp)).add
    ((IsProj.hasArith (f := fun p : Data q ν K g × V v => (p.1 r).2) (by fun_prop)).mono le_rfl (by omega))).add
    (HasArith.const (s := 0) 1)).mono ?_ (by simp)
  simp only [card_univ, Fintype.card_fin, Fintype.card_fun, ZMod.card, len_fun, len_F2]
  monomial_bound big

end LookupFormula

/-- The indicator of a system of affine equations has one factor of degree 1 for each equation. -/
theorem zeroSet_arith {v : ℕ} {ι : Type} [Fintype ι] (h : ι → Option (Idx (V v)) → F2) :
    HasArith (zeroSet h) (Fintype.card ι * (v + 2)) (Fintype.card ι) :=
  (HasArith.prod univ fun i _ =>
    ((IsAffine.const 1).add (IsAffine.affForm (h i) (IsProj.bits IsProj.id).isAffine)).hasArith).mono (by simp) (by simp)

end CircuitMinimization
