import BlockCiphers.LargeSBoxes.Notions
import BlockCiphers.SumsOfProducts.NormalForm.SplitAndExchange
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding

/-! Lemmas on lengthening the strings of an instance with a generator whose seed has an arbitrary distribution. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Finset Pke.Keys Classical

theorem str_close {v l N T s' Z : ℕ} {ε : ℝ} {W Ω R : Type} [Bits W] [Finite W] [Nonempty W] [Finite Ω] [Nonempty Ω] [Bits R]
    (κ : Ω → V l) {X : W × V l → V N} (x : HasCirc X T) (hZ : Z + v * T ≤ s')
    (sh : Pseudorandom s' ε fun ω : W × (Fin v → F2 → Ω) => (ω.1, fun a b => X (ω.1, κ (ω.2 a b)))) (ρ : R) (c : V v) (φ : Fin v → V l) :
    (law fun p : (W × (Fin v → F2 → Ω)) × (Fin v → F2 → V l) =>
      (((p.1.1, ρ), plant₂ φ c p.2 + fun a b => κ (p.1.2 a b)), fun a b => X (p.1.1, κ (p.1.2 a b)))) ≈[Z, ε]
    law fun p : (((Fin v → Ω) × (Fin v → F2 → V l)) × W) × (Fin v → F2 → V N) =>
      (((p.1.2, ρ), plant₂ (fun a => φ a + κ (p.1.1.1 a)) c p.1.1.2), plant₂ (fun a => X (p.1.2, κ (p.1.1.1 a))) c p.2) := by
  let F (q : (Fin v → Ω) × (Fin v → F2 → V l)) (z : W × (Fin v → F2 → V N)) : ((W × R) × (Fin v → F2 → V l)) × (Fin v → F2 → V N) :=
    (((z.1, ρ), plant₂ (fun a => φ a + κ (q.1 a)) c q.2), plant₂ (fun a => X (z.1, κ (q.1 a))) c z.2)
  have cF (q) : HasCirc (F q) (v * T) := by
    have h₂ := HasCirc.pi_const (δ := fun _ : Fin v => V N) (f := fun (z : W × (Fin v → F2 → V N)) a => X (z.1, κ (q.1 a)))
      fun a => x.comp_proj (by fun_prop)
    rw [Fintype.card_fin] at h₂
    have top : IsProj fun z : (W × (Fin v → F2 → V N)) × (Fin v → V N) =>
        ((((z.1.1, ρ), plant₂ (fun a => φ a + κ (q.1 a)) c q.2), plant₂ z.2 c z.1.2) : ((W × R) × (Fin v → F2 → V l)) × (Fin v → F2 → V N)) :=
      IsProj.prodMk (IsProj.prodMk (by fun_prop) (IsProj.const _)) (by fun_prop)
    exact (h₂.share (top.hasCirc (s := 0))).mono (by omega)
  have main : (law fun p : ((Fin v → Ω) × (Fin v → F2 → V l)) × (W × (Fin v → F2 → Ω)) => F p.1 (p.2.1, fun a b => X (p.2.1, κ (p.2.2 a b)))) ≈[Z, ε]
      law fun p : ((Fin v → Ω) × (Fin v → F2 → V l)) × (W × (Fin v → F2 → V N)) => F p.1 p.2 :=
    Indist.law_prod fun q => sh.coins_circ (cF q) hZ
  have un : (law fun p : (W × (Fin v → F2 → Ω) × (Fin v → Ω)) × (Fin v → F2 → V l) =>
      ((p.1.1, plant₂ p.1.2.2 c p.1.2.1), p.2 + fun a b => κ (p.1.2.1 a b))) = unif ((W × (Fin v → F2 → Ω)) × (Fin v → F2 → V l)) :=
    law_pair_unif (X := fun q : W × (Fin v → F2 → Ω) × (Fin v → Ω) => (q.1, plant₂ q.2.2 c q.2.1))
      (Y := fun q (z : Fin v → F2 → V l) => z + fun a b => κ (q.2.1 a b))
      (law_pair_unif (X := fun a : W => a) (Y := fun _ (q : (Fin v → F2 → Ω) × (Fin v → Ω)) => plant₂ q.2 c q.1) law_id fun _ => law_plant₂ c)
      fun _ => law_add_right _
  let e₁ : (W × (Fin v → F2 → Ω) × (Fin v → Ω)) × (Fin v → F2 → V l) ≃ ((Fin v → Ω) × (Fin v → F2 → V l)) × (W × (Fin v → F2 → Ω)) :=
    ⟨fun p => ((p.1.2.2, p.2), p.1.1, p.1.2.1), fun p => ((p.2.1, p.2.2, p.1.1), p.1.2), fun _ => rfl, fun _ => rfl⟩
  let e₂ : (((Fin v → Ω) × (Fin v → F2 → V l)) × W) × (Fin v → F2 → V N) ≃ ((Fin v → Ω) × (Fin v → F2 → V l)) × (W × (Fin v → F2 → V N)) :=
    ⟨fun p => (p.1.1, p.1.2, p.2), fun p => ((p.1, p.2.1), p.2.2), fun _ => rfl, fun _ => rfl⟩
  rw [← law_equiv e₁, ← law_equiv e₂ (fun p => F p.1 p.2)] at main
  refine Eq.mpr (congrArg (fun μ => μ ≈[Z, ε] _) ?_) main
  refine (law_comp un _).symm.trans (law_congr fun p => Prod.ext (Prod.ext rfl (funext₂ fun a b => ?_)) (funext₂ fun a b => ?_))
  · show (if b = c a then φ a else p.2 a b + κ (p.1.2.1 a b)) + κ (if b = c a then p.1.2.2 a else p.1.2.1 a b) =
      if b = c a then φ a + κ (p.1.2.2 a) else p.2 a b
    by_cases h : b = c a
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_assoc, ZModModule.add_self, add_zero]
  · exact apply_plant₂ (fun t => X (p.1.1, κ t)) ..

theorem str_circ {r v l N S T : ℕ} {W : Type} [Bits W] {X : W × V l → V N} (x : HasCirc X T) {f : V r × V v → Fin v → V l} (hf : HasCirc f S) :
    HasCirc (fun (p : ((W × V r) × (Fin v → F2 → V l)) × (Fin v → F2)) (a : Fin v) => X (p.1.1.1, p.1.2 a (p.2 a) + f (p.1.1.2, p.2) a))
      (S + v * (T + (5 * l + 2))) := by
    have h₁ : HasCirc (fun p : ((W × V r) × (Fin v → F2 → V l)) × (Fin v → F2) => f (p.1.1.2, p.2)) S := hf.comp_proj (by fun_prop)
    have h₀ : HasCirc (fun z : W × (F2 → V l) × F2 × V l => X (z.1, z.2.1 z.2.2.1 + z.2.2.2)) (T + (5 * l + 2)) := by
      have a := HasCirc.lookup (IsProj.hasCirc (s := 0) (f := fun z : W × (F2 → V l) × F2 × V l => z.2.1) (by fun_prop))
        (IsProj.hasCirc (s := 0) (f := fun z : W × (F2 → V l) × F2 × V l => z.2.2.1) (by fun_prop))
      have b := a.add (IsProj.hasCirc (s := 0) (f := fun z : W × (F2 → V l) × F2 × V l => z.2.2.2) (by fun_prop))
      have lV : len (V l) = l := by simp
      rw [lV, len_F2, ZMod.card] at b
      exact (x.comp ((IsProj.hasCirc (s := 0) (f := fun z : W × (F2 → V l) × F2 × V l => z.1) (by fun_prop)).prodMk b)).mono (by omega)
    have h₂ := HasCirc.pi_const (δ := fun _ : Fin v => V N)
      (f := fun (z : (((W × V r) × (Fin v → F2 → V l)) × (Fin v → F2)) × (Fin v → V l)) a => X (z.1.1.1.1, z.1.1.2 a (z.1.2 a) + z.2 a)) fun a =>
      h₀.comp_proj (f := fun z : (((W × V r) × (Fin v → F2 → V l)) × (Fin v → F2)) × (Fin v → V l) => (z.1.1.1.1, z.1.1.2 a, z.1.2 a, z.2 a)) (by fun_prop)
    rw [Fintype.card_fin] at h₂
    exact h₁.share h₂

theorem str_shared {v l N T s s' : ℕ} {ε : ℝ} {W Ω : Type} [Bits W] [Finite W] [Nonempty W] [Finite Ω] [Nonempty Ω]
    (κ : Ω → V l) {X : W × V l → V N} (x : HasCirc X T) (hs : s' + (2 * s' + 1) * T ≤ s)
    (prf : Pseudorandom s ε fun ω : W × Ω => (ω.1, X (ω.1, κ ω.2))) :
    Pseudorandom s' ((v * 2 : ℕ) * ε) fun ω : W × (Fin v → F2 → Ω) => (ω.1, fun a b => X (ω.1, κ (ω.2 a b))) := by
  have sh := Pseudorandom.shared (ι := Fin v × F2) (s' := s') (P := fun (y : W) (a : Ω) => X (y, κ a)) prf
    (fun a => (x.comp_proj (f := fun y : W => (y, κ a)) (by fun_prop)).localCirc) hs
  have c2 : Fintype.card (Fin v × F2) = v * 2 := by simp
  rw [c2] at sh
  have u₁ : (law fun z : W × (Fin v × F2 → V N) => (z.1, fun a b => z.2 (a, b))) = unif (W × (Fin v → F2 → V N)) :=
    law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun z => (z.1, fun q => z.2 q.1 q.2), fun _ => rfl, fun _ => rfl⟩)
  have u₂ : (law fun z : W × (Fin v → F2 → Ω) => (z.1, fun q : Fin v × F2 => z.2 q.1 q.2)) = unif (W × (Fin v × F2 → Ω)) :=
    law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun z => (z.1, fun a b => z.2 (a, b)), fun _ => rfl, fun _ => rfl⟩)
  have pr : IsProj fun z : W × (Fin v × F2 → V N) => (z.1, fun (a : Fin v) (b : F2) => z.2 (a, b)) := by fun_prop
  have h₁ := Pseudorandom.map_proj sh pr u₁
  have h₂ := Pseudorandom.comp_key h₁ u₂
  exact h₂

theorem str_red {r v l N : ℕ} {W : Type} [Bits W] (w : W) (k : Fin v → F2 → V l) (u : Fin v → F2 → V N) :
    HasCirc (fun p : V r × (Fin v → F2 → V l) => (((w, p.1), p.2 + k), u)) (v * (2 * l)) := by
  have lH : len (Fin v → F2 → V l) = v * (2 * l) := by simp
  have b := (IsProj.hasCirc (s := 0) (f := fun p : V r × (Fin v → F2 → V l) => p.2) (by fun_prop)).add ((IsProj.const k).hasCirc (s := 0))
  rw [lH] at b
  exact (((IsProj.hasCirc (s := 0) (f := fun p : V r × (Fin v → F2 → V l) => (w, p.1)) (by fun_prop)).prodMk b).prodMk
    ((IsProj.const u).hasCirc (s := 0))).mono (by omega)

end BlockCiphers.LargeSBoxes
