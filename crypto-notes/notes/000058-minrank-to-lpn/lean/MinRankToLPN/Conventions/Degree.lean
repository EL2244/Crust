import MinRankToLPN.Conventions.Robust

/-! # Hybrid steps of constant degree -/

noncomputable section
namespace MinRankToLPN.Conditioning
open Complexity Cryptography PlainMinRank

theorem degLE_pair {α V W : Type} [Bits α] [AddCommGroup V] [Module F2 V] [AddCommGroup W] [Module F2 W] {f : α → V} {g : α → W}
    {d : ℕ} (hf : DegLE f d) (hg : DegLE g d) : DegLE (fun x => (f x, g x)) d :=
  ((hf.linearMap (.inl F2 V W)).add (hg.linearMap (.inr F2 V W))).congr fun _ => by simp

/-- The rule (Post-processing), for a polynomial map. -/
theorem near_map_of_degLE {V W : Type} [AddCommGroup V] [Bits V] [LinearBits V] [AddCommGroup W] [Module F2 W] {𝒟 : Tests}
    {ε : ℝ} {d : ℕ} {μ ν : Law V} (h : (afterDegree d 𝒟).Near ε μ ν) {f : V → W} (hf : DegLE f d) :
    𝒟.Near ε (μ.map f) (ν.map f) := by
  rintro D hD a ⟨ℓ, c, ha⟩
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (Idx V)
  let read (z : Str k) : V := (bitsEquiv V).symm fun i => z (e i)
  let write (v : V) (n : ℕ) : F2 := if h : n < k then bit (e.symm ⟨n, h⟩) v else 0
  have read_write (v : V) : (read fun i => write v i) = v :=
    Faithful.inj (funext fun i => (bit_bitsEquiv_symm i _).trans (by simp [write, bits]))
  have outer : DegLE (fun v => a (f v)) d := ((hf.linearMap (F2.linearMap ℓ)).add (.const c)).congr fun _ => ha _
  have degree : DegLE (fun z => a (f (read z))) (d * 1) :=
    outer.comp fun i => (DegLE.apply (e i)).congr fun _ => bit_bitsEquiv_symm i _
  have linear : Affine write := (AffineIn.refl _).additive write fun x y => funext fun n => by
    by_cases h : n < k <;> simp [write, h, LinearBits.bit_add]
  simpa only [read_write, Law.ex_map] using h _ ⟨D, hD, k, _, degree.mono (mul_one d).le, rfl⟩ write linear

end MinRankToLPN.Conditioning
