import VrfRefine.AsconVrf.Statement.Games
import Vrf.Core.Proof.Tables
import Vrf.Math.Tables
/-! # A chance in the world of the model is the mean of the chances at fixed tables -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Vrf Vrf.Core Vrf.Core.Proof Vrf.Vole Vrf.Symmetric.Coded MeasureTheory
open Common hiding beside right
open Cipher (Blk Dg)
open scoped BigOperators
variable {Q Q' Ω Ω' α : Type} {R : Q → Type} {R' : Q' → Type}

theorem law_tables (ω : PMF Ω) (g : Ω → (x : Q) → R x) (ω' : PMF Ω') (g' : Ω' → (x : Q') → R' x) (p : Prog _ (Two R R') α) :
    (beside (table ω g) (table ω' g')).law p = ω.bind fun a => ω'.bind fun b => fixed (Math.join (g a) (g' b)) p :=
  ext_mean fun φ => by
    rw [mean_beside, mean_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [mean_bind]
    refine congrArg _ (funext fun b => ?_)
    rw [lawWith_fixedAt (g := Math.join (g a) (g' b)) (fun | .inl _ | .inr _ => PMF.pure_map ..), mean_map]
theorem toReal_unif [Fintype Ω] [Nonempty Ω] (f : Ω → PMF Prop) : ((unif Ω).bind f True).toReal = 𝔼 a, (f a True).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    Finset.expect_eq_sum_div_card, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [unif, div_eq_inv_mul]
theorem pr_ciphers {K K' X : Type} [Fintype K] [Fintype K'] [Fintype X] [i : Fintype (K → Equiv.Perm X)] [j : Fintype (K' → Equiv.Perm X)]
    (ν : (x : Q) → PMF (R x)) (p : Prog _ (Two R _) Prop) : (beside (.random ν) (beside (idealCipher K X) (idealCipher K' X))).Pr p =
    𝔼 a : K → Equiv.Perm X, 𝔼 b : K' → Equiv.Perm X, (Env.random ν).Pr
      ((p.via swap).via (Math.fill (Math.join (fun c => both (a c.1) c.2) fun c => both (b c.1) c.2))) := by
  cases Subsingleton.elim i Pi.instFintype
  cases Subsingleton.elim j Pi.instFintype
  rw [Env.Pr, law_swap, Math.law_beside, idealCipher, idealCipher, law_tables, toReal_unif]
  refine Finset.expect_congr rfl fun a _ => ?_
  rw [toReal_unif]
  exact Finset.expect_congr rfl fun b _ => by rw [Math.fixed_aside]; rfl
variable {s : Size}
instance (z) : DiscreteMeasurableSpace (Hashes s z) := ⟨fun _ => trivial⟩
instance : ∀ z, Countable (Hashes s z) | .inl _ | .inr _ => inferInstanceAs (Countable (Bits _))
/-- The program on the hashes alone, at fixed ciphers. -/
def under (a : Blk → Equiv.Perm Blk) (b : Dg → Equiv.Perm Blk) (p : Prog Raw (Ans s) α) : Prog _ (Hashes s) α :=
  (p.via swap).via (Math.fill (Math.join (fun c => both (a c.1) c.2) fun c => both (b c.1) c.2))
theorem fixed_under (g a b) (p : Prog Raw (Ans s) α) : fixed g (under a b p) = fixed (tables g a b) p := by
  rw [under, via_via]
  exact Math.fixed_via g _ _ (fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl) p
theorem mean_at (a b) (p : Prog Raw (Ans s) Prop) : let m := Measure.infinitePi fun z => (Hashes.law s z).toMeasure
    Integrable (fun g => (Env.fixed (tables g a b)).Pr p) m ∧
      (Env.random (Hashes.law s)).Pr (under a b p) = ∫ g, (Env.fixed (tables g a b)).Pr p ∂m := by
  simpa only [Math.fixed_pr, fixed_under] using (means _ _).2 (Hashes.law s) (under a b p)
theorem avg_pr (p : Prog Raw (Ans s) Prop) : avg (fun H => (Env.fixed H).Pr p) = (world s).Pr p :=
  (Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ => (mean_at a b p).2.symm).trans (pr_ciphers _ p).symm
theorem avg_means : Means := fun _ q => ⟨avg_pr q, fun a b => (mean_at a b q).1⟩
theorem avg_sub (p q : Prog Raw (Ans s) Prop) :
    avg (fun H => (Env.fixed H).Pr p - (Env.fixed H).Pr q) = (world s).Pr p - (world s).Pr q := by
  rw [← avg_pr, ← avg_pr, avg, avg, avg, ← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun a _ => ?_
  rw [← Finset.expect_sub_distrib]
  exact Finset.expect_congr rfl fun b _ => integral_sub (mean_at a b p).1 (mean_at a b q).1
theorem avg_of {f : Tables s → ℝ} {p} (h : ∀ H, (Env.fixed H).Pr p = f H) : avg f = (world s).Pr p := (funext h : _ = f) ▸ avg_pr p
theorem avg_of₂ {f : Tables s → ℝ} {p q} (h : ∀ H, (Env.fixed H).Pr p - (Env.fixed H).Pr q = f H) :
    avg f = (world s).Pr p - (world s).Pr q := (funext h : _ = f) ▸ avg_sub p q
end VrfRefine.AsconVrf
