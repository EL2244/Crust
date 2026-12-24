import Shared.Cryptography.Spaces
import Shared.Cryptography.Ideal.Feistel
import Shared.Cryptography.Pseudorandom.Functions

/-!
# Pseudorandom permutations (Luby and Rackoff)

The round functions are one pseudorandom function whose input includes the number of the round. Replacing it by a random
function leaves the ideal Feistel network, for which the number of queries alone bounds the advantage.
-/

noncomputable section
namespace Cryptography
open Complexity Filter Function

section OneLength
variable {G K X Y ι : Type} [AddCommGroup G] [Bits G] [LinearBits G] {r S S' : ℕ} {ε : ℝ}

private theorem sub_eq_add (x y : G) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right (LinearBits.add_self y)]

/-- A Feistel network and its inverse, with an oracle for the round functions. -/
theorem hasOracleCirc_feistel [Bits ι] (name : Fin r → ι) :
    HasOracleCirc (fun O : ι × G → G => ⇑(feistel fun i y => O (name i, y))) (r * (2 * len G)) ∧
      HasOracleCirc (fun O : ι × G → G => ⇑(feistel fun i y => O (name i, y)).symm) (r * (2 * len G)) := by
  induction r with
  | zero => exact ⟨IsProj.id.hasCirc.hasOracleCirc, IsProj.id.hasCirc.hasOracleCirc⟩
  | succ r ih =>
    have mix : HasCirc (fun p : (G × G) × G => (p.1.2, p.1.1 + p.2)) (0 + (0 + 0 + len G)) :=
      IsProj.id.fst.snd.hasCirc.prodMk (IsProj.id.fst.fst.hasCirc.add IsProj.id.snd.hasCirc)
    have round := ((HasOracleCirc.query (Q := ι × G) (R := G)).comp_proj
      (f := fun x : G × G => (name 0, x.2)) (by fun_prop)).share mix.hasOracleCirc
    have swap : IsProj fun x : G × G => (x.2, x.1) := by fun_prop
    obtain ⟨forward, backward⟩ := ih fun i => name i.succ
    refine ⟨(forward.comp round).mono (by rw [add_one_mul r]; omega),
      ((((round.comp_proj swap).proj swap).comp backward).congr fun O x => ?_).mono (by rw [add_one_mul r]; omega)⟩
    exact Prod.ext (sub_eq_add _ _) rfl

variable [Finite K] [Nonempty K]

/-- Renaming the positions of the block. -/
theorem StrongPRP.rename [Bits X] [Finite X] [Bits Y] [Finite Y] {E : K → Equiv.Perm X} (h : StrongPRP E S ε) {φ : X ≃ Y}
    (hφ : IsRenaming φ) : StrongPRP (fun k => φ.permCongr (E k)) S ε := fun D hD => by
  have same (π : Equiv.Perm X) : bothWays (φ.permCongr π) = fun q => φ (bothWays π (q.1, φ.symm q.2)) := by
    funext ⟨b, y⟩
    cases b <;> rfl
  rw [idealPermutation, ← law_equiv φ.permCongr]
  simp only [same]
  refine h (fun O => D fun q => φ (O (q.1, φ.symm q.2))) <| ((hD.subst_local (Γ := Unit)
    (sim := fun (O : Bool × X → X) _ q => φ (O (q.1, φ.symm q.2))) (fun j => ?_) one_pos).comp_proj
      (IsProj.const ((), ()))).mono (Nat.mul_one S).le
  rcases hφ.proj j with ⟨i, e⟩ | ⟨b, e⟩
  · exact ((HasOracleCirc.queryBit i).comp_proj (IsProj.id.snd.fst.prodMk (hφ.proj_symm.comp IsProj.id.snd.snd))).congr
      fun _ _ => (congrFun e _).symm
  · exact (IsProj.const b).hasCirc.hasOracleCirc.congr fun _ _ => (congrFun e _).symm

variable [Fintype G]

/-- **Three rounds give a pseudorandom permutation.** -/
theorem PRF.feistel_three {F : K → Fin 3 × G → G} (h : PRF F S ε) (hS : S' * (6 * len G + 1) ≤ S) :
    PRP (fun k => feistel (curry (F k))) S' (ε + 2 * S' ^ 2 / Fintype.card G) := by
  have ideal := (queryIndist_feistel_three (G := G) S').oracleIndist
  rw [← law_equiv (Equiv.curry (Fin 3) G G)] at ideal
  exact (OracleIndist.map h ((hasOracleCirc_feistel id).1.mono (by omega)) hS).trans ideal

/-- **Four rounds give a strong pseudorandom permutation.** -/
theorem PRF.feistel_four {F : K → Fin 4 × G → G} (h : PRF F S ε) (hS : S' * (22 * len G + 1) ≤ S) :
    StrongPRP (fun k => feistel (curry (F k))) S' (ε + 2 * S' ^ 2 / Fintype.card G) := by
  have ideal := (queryIndist_feistel_four (G := G) S').oracleIndist
  rw [← law_equiv (Equiv.curry (Fin 4) G G)] at ideal
  obtain ⟨forward, backward⟩ := hasOracleCirc_feistel (G := G) (id : Fin 4 → Fin 4)
  have select := HasCirc.ite (α := (Bool × G × G) × (G × G) × G × G) ((IsProj.id.fst.fst.bit ()).hasCirc (s := 0))
    (IsProj.id.snd.fst.hasCirc (s := 0)) (IsProj.id.snd.snd.hasCirc (s := 0))
  have both : HasOracleCirc (fun O : Fin 4 × G → G => bothWays (feistel (curry O))) (22 * len G) := by
    refine ((((forward.prodMk backward).comp_proj IsProj.id.snd).share select.hasOracleCirc).congr ?_).mono
      (by rw [len_prod]; omega)
    rintro O ⟨_ | _, x⟩ <;> rfl
  exact (OracleIndist.map h both hS).trans ideal

end OneLength

variable {L : Level} [L.IsStandard] {l : ℕ → ℕ}

theorem efficient_feistel {r : ℕ} {f : ∀ n, Str n → Fin r → Str (l n) → Str (l n)} (hl : PTime enc l)
    (eff : ∀ i, Efficient fun n => uncurry fun k => f n k i) :
    Efficient (fun n => uncurry fun k => ⇑(feistel (f n k))) ∧
      Efficient fun n => uncurry fun k => ⇑(feistel (f n k)).symm := by
  induction r with
  | zero => exact ⟨efficient_iff.2 PTime.var.snd, efficient_iff.2 PTime.var.snd⟩
  | succ r ih =>
    obtain ⟨forward, backward⟩ := ih (f := fun n k i => f n k i.succ) fun i => eff i.succ
    have round {g : ∀ n, Str n → Str (l n) → Str (l n)} (hg : Efficient fun n => uncurry (g n)) :
        Efficient (fun n => uncurry fun k (x : Str (l n) × Str (l n)) => (x.2, x.1 + g n k x.2)) ∧
          Efficient fun n => uncurry fun k (y : Str (l n) × Str (l n)) => (y.2 - g n k y.1, y.1) := by
      simp only [sub_eq_add]
      constructor <;> efficient [hg.call₂]
    obtain ⟨go, undo⟩ := round (eff 0)
    exact ⟨efficient_iff.2 (forward.call₂ PTime.self.weaken PTime.var.fst (efficient_iff.1 go)),
      efficient_iff.2 (undo.call₂ PTime.self.weaken PTime.var.fst (efficient_iff.1 backward))⟩

/-- **A generator gives a strong pseudorandom permutation** of the strings of any even length `n ^ Θ(1)`, with keys of `n`
bits. -/
theorem GeneratorExists.strongPRP (h : GeneratorExists L) (hl : PolyTime l) {c : ℕ} (long : ∀ᶠ n in atTop, n ≤ l n ^ c) :
    ∃ E : ∀ n, Str n → Equiv.Perm (Str (2 * l n)), Efficient (fun n => uncurry fun k => ⇑(E n k)) ∧
      Efficient (fun n => uncurry fun k => ⇑(E n k).symm) ∧ L fun n => StrongPRP (E n) := by
  rw [polyTime_iff_ptime] at hl
  obtain ⟨F, eff, secure⟩ := h.prf_on (fun n => Fin 4 × Str (l n)) fun n => Str (l n)
  obtain ⟨forward, backward⟩ := efficient_feistel (f := fun n k => curry (F n k)) hl fun i =>
    efficient_iff.2 (eff.call₂ PTime.self.weaken PTime.var.fst ((PTime.const i).pair PTime.var.snd))
  obtain ⟨φ, hφ⟩ := PSpace.exists_uRenaming (e := enc) (Y := fun n => Str (l n) × Str (l n)) (n := fun n => 2 * l n)
    (by ptime) fun n => by simp [two_mul]
  have small := Level.IsStandard.comp (Level.of_le_inv_two_pow (L := L) (δ := fun n => 1 / 2 ^ n)
    (.of_forall fun _ => le_rfl)) (by monotonic) long
  have renamed {g : ∀ n, Str n → Str (l n) × Str (l n) → Str (l n) × Str (l n)} (hg : Efficient fun n => uncurry (g n)) :
      Efficient fun n => uncurry fun k (x : Str (2 * l n)) => φ n (g n k ((φ n).symm x)) := by
    have input : PTime (ext enc fun n => Str n × Str (2 * l n)) fun p => (φ p.1).symm p.2.2 :=
      hφ.symm.ptime (ι := fun n => Str n × Str (2 * l n)) (x := fun p => p.2.2) (by ptime)
    have output : PTime (ext enc fun n => Str n × Str (2 * l n)) fun p => g p.1 p.2.1 ((φ p.1).symm p.2.2) :=
      hg.call₂ (by ptime) (by ptime) input
    exact efficient_iff.2 (hφ.ptime output)
  refine ⟨fun n k => (φ n).permCongr (feistel (curry (F n k))), renamed forward, renamed backward,
    Level.IsStandard.of_reduces (Level.IsStandard.and secure small (by monotonic) (by monotonic))
      (.of_polynomial_loss (fun n S => S * (22 * l n + 1)) (fun _ S => 1 + 2 * S ^ 2) (.of_forall fun n S ε _ h => ?_)
        (by ptime))⟩
  refine ((PRF.feistel_four (S' := S) h.1 (by simp)).rename (hφ.isRenaming n)).mono le_rfl ?_
  have card : (Fintype.card (Str (l n)) : ℝ) = 2 ^ l n := by simp
  rw [card, div_eq_mul_one_div]
  push_cast
  nlinarith [h.2, sq_nonneg (S : ℝ)]

end Cryptography
