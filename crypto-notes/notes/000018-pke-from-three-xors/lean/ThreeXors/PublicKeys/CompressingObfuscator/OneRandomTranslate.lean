import ThreeXors.PublicKeys.CompressingObfuscator.HybridOverRows

/-! # One sample of the obfuscator

A sample of Section 14.3, here called a copy (`SeededTexts.copy`), consists of the compressed slices of a random
translate of the truth table. Only some points can be decoded, and the translation gives every input the same chance.

A sample is usable at a given input with probability at least 1/D² (`Correct.usable`), and is rarely usable but wrong
(`Correct.value`). Descriptions of the same function give indistinguishable samples (`Secure.copy`). Descriptions lie in
`C`, and an input consists of a slice in `Z`, a row in `W` and a column in `I`. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

variable {W I Ω K K' A R T C Z Y : Type} [Bits W] [AddCommGroup W] [Bits I] [AddCommGroup I] [Bits C] [Bits Z] {r e : ℕ}

/-- The coins of a sample: the translation, the public seeds and, for each slice, the seeds of its rows and the coins of
its compressed encodings. -/
abbrev CopyCoins (W I Ω K K' R Z : Type) (r e : ℕ) : Type :=
  (W × I) × (K × K') × (Z → (W → Fin r → Ω) × (Fin e → R))

/-- What a sample publishes: the translation, the public seeds and the `e` compressed encodings of each slice. -/
abbrev SampleString (W I K K' T Z : Type) (e : ℕ) : Type := (W × I) × (K × K') × (Z → Fin e → T)

/-- The map that is encoded locally, g((c, u, z, w), i) = f(c, z, (w, i) + u). The data of a row are the description c,
the translation u, the slice z and the row w. -/
def shifted (f : C × Z × W × I → Y) (p : (C × (W × I) × Z × W) × I) : Y :=
  f (p.1.1, p.1.2.2.1, (p.1.2.2.2, p.2) + p.1.2.1)

/-- The translation costs one gate for each bit of a point. -/
theorem hasCirc_shifted [LinearBits W] [LinearBits I] [Bits Y] {f : C × Z × W × I → Y} {s : ℕ} (h : HasCirc f s) :
    HasCirc (shifted f) (s + len (W × I)) :=
  (h.comp ((IsProj.hasCirc (s := 0) (by fun_prop)).prodMk ((IsProj.hasCirc (s := 0) (by fun_prop)).prodMk
    ((IsProj.hasCirc (s := 0) (by fun_prop)).add (IsProj.hasCirc (s := 0) (by fun_prop)))))).mono (by omega)

namespace SeededTexts
variable [Zero Ω] (X : SeededTexts W I Ω K K' A R T) (w : Wires ((C × (W × I) × Z × W) × I) r e)

/-- The sample for the description `d` with the coins `q`. -/
def copy (d : C) (q : CopyCoins W I Ω K K' R Z r e) : SampleString W I K K' T Z e :=
  (q.1, q.2.1, fun z => X.sheet w (fun x => (d, q.1, z, x)) (X.seeds q.2.1).2 (q.2.2 z))

/-- A sample is usable at an input if the translated point is good and its column is selected. -/
def usable (p : SampleString W I K K' T Z e × Z × W × I) : F2 :=
  X.good (p.1.2.1.1, p.2.2 + p.1.1) * X.columns p.1.2.1.2 (p.2.2 + p.1.1).2

/-- The value of a sample at an input: read the bits of the local encoding at the translated point, and decode them. -/
def value (dec : V e → Y) (p : SampleString W I K K' T Z e × Z × W × I) : Y :=
  dec fun j => X.read ((p.1.2.1.1, p.1.2.2 p.2.1 j), p.2.2 + p.1.1)

variable {X w} [Fintype W] [Fintype I] [Fintype Z] [Finite Ω] [Finite K] [Nonempty K] [Finite K'] [Nonempty K']
  [Finite R] [Nonempty R] {D S S' Z₀ Z₁ Z₂ s : ℕ} {ε δ ν : ℝ} {f : C × Z × W × I → Y} {dec : V e → Y}

/-! ## Correctness -/

/-- A sample is usable at a given input with probability at least 1/D². The translated point is uniform, so it is good
with probability 1/D, and its column is selected by an independent seed. -/
theorem Correct.usable (h : X.Correct D ν) (d : C) (x : Z × W × I) :
    1 / (D ^ 2 : ℕ) ≤ (unif _).pr fun q => X.usable (X.copy w d q, x) = 1 := by
  -- The seeds and the translated point are uniform and independent.
  let φ : CopyCoins W I Ω K K' R Z r e ≃ ((K × W × I) × K') × _ :=
    ⟨fun q => (((q.2.1.1, x.2 + q.1), q.2.1.2), q.2.2), fun p => (p.1.1.2 - x.2, (p.1.1.1, p.1.2), p.2),
      fun _ => by simp, fun _ => by simp⟩
  refine le_trans ?_ (congrArg (·.pr fun p : (K × W × I) × K' => X.good p.1 * X.columns p.2 p.1.2.2 = 1)
    (law_fst_of_bijective φ.bijective)).ge
  calc (1 / (D ^ 2 : ℕ) : ℝ) = 1 / D * (1 / D) := by rw [Nat.cast_pow, sq, one_div_mul_one_div]
    _ ≤ 1 / D * (unif _).pr fun p => X.good p = 1 := mul_le_mul_of_nonneg_left h.good (by positivity)
    _ ≤ _ := by
      rw [Law.pr_eq, ← Law.ex_const_mul, pr_unif_prod]
      refine Law.ex_mono _ fun p => ?_
      split_ifs with good
      · simpa [good] using h.columns p.2.2
      · simpa using Law.pr_nonneg ..

/-- A sample is usable at a given input and yet gives the wrong value with probability at most `e * ν`. -/
theorem Correct.value [LinearBits W] [LinearBits I] (h : X.Correct D ν) (pos : 0 < D)
    (right : ∀ x ρ, dec (w.enc x ρ) = shifted f x) (d : C) (x : Z × W × I) :
    ((unif _).pr fun q => X.usable (X.copy w d q, x) = 1 ∧ X.value dec (X.copy w d q, x) ≠ f (d, x)) ≤ e * ν := by
  refine (pr_unif_prod _).trans_le (Law.ex_le_const _ fun u => ?_)
  refine (pr_unif_prod _).trans_le (Law.ex_le_const _ fun k => ?_)
  by_cases ok : X.good (k.1, x.2 + u) * X.columns k.2 (x.2 + u).2 = 1
  · have := h.sheet (a := fun y => (d, u, x.1, y)) (k := k) right (F2.mul_eq_one_iff.1 ok).1 (F2.mul_eq_one_iff.1 ok).2
    rw [← law_apply (K := fun _ : Z => _) x.1, shifted] at this
    simp only [Prod.mk.eta, LinearBits.add_add_cancel_right] at this
    exact (Law.pr_mono _ fun _ bad => bad.2).trans this
  · simpa [Law.pr, SeededTexts.usable, copy, -Prod.snd_add, ok] using mul_nonneg e.cast_nonneg (h.nonneg pos)

variable [Bits Ω] [Bits K] [Bits K'] [Bits A] [Bits R] [Bits T]

/-! ## Hiding -/

/-- Descriptions of the same function have indistinguishable samples. The slices are changed one at a time. -/
theorem Secure.copy (secure : X.Secure S ε) (sized : X.Sized Z₀ Z₁ Z₂) (zero : ∀ k', X.coin k' 0 = 0)
    (hidden : ∀ x x', shifted f x = shifted f x' →
      law (w.enc x) ≈[S' + Fintype.card Z * (e * Z₁) + e * Z₁ + Z₀, δ] law (w.enc x'))
    (le : S' + Fintype.card Z * (e * Z₁) + e * Z₁ + Z₀ + e * (Fintype.card I * 5) + r * (Fintype.card I + Z₀) + Z₀ ≤ S)
    {d d' : C} (same : ∀ x, f (d, x) = f (d', x)) :
    law (X.copy w d) ≈[S', Fintype.card Z * (Fintype.card W * (2 * (e + r) * ε + Fintype.card I * δ))]
      law (X.copy w d') := by
  refine .law_prod fun u => ?_
  have circ (d z ξ) : HasCirc (fun p : (K × K') × A × (I → F2) => X.sheet w (fun x => (d, u, z, x)) p.2 ξ) (e * Z₁) :=
    hasCirc_sheet sized.make (by fun_prop) (by fun_prop) (by fun_prop)
  have := Indist.sharedKey_circ (key := X.seeds) (X := fun z p => X.sheet w (fun x => (d, u, z, x)) p.2)
    (Y := fun z p => X.sheet w (fun x => (d', u, z, x)) p.2)
    (fun z => indist_sheet secure sized zero (fun x i => hidden _ _ (same _)) le) (circ d) (circ d') le_rfl
  exact this.map_proj (f := fun y => (u, y.1.1, y.2)) (by fun_prop)

/-! ## Sizes -/

namespace Sized
variable (h : X.Sized Z₀ Z₁ Z₂)
include h
omit [Finite Ω] [Finite K] [Nonempty K] [Finite K'] [Nonempty K'] [Finite R] [Nonempty R]

omit [AddCommGroup W] [AddCommGroup I] in
/-- The size of the circuit for a sample. The work `Z₀` on the seeds is done once for all slices. -/
theorem copy : HasCirc (fun p : C × _ => X.copy w p.1 p.2) (Z₀ + Z₀ + Fintype.card Z * (e * Z₁)) := by
  have once : HasCirc (fun p : C × CopyCoins W I Ω K K' R Z r e => (X.seeds p.2.2.1).2) (Z₀ + Z₀) :=
    (h.aux.comp_proj (by fun_prop)).prodMk (h.columns.comp_proj (by fun_prop))
  have texts := HasCirc.pi_const fun z => hasCirc_sheet (w := w) h.make
    (a := fun (p : (C × CopyCoins W I Ω K K' R Z r e) × A × (I → F2)) x => (p.1.1, p.1.2.1, z, x)) (p := (·.2))
    (ξ := (·.1.2.2.2 z)) (by fun_prop) (by fun_prop) (by fun_prop)
  exact ((IsProj.hasCirc (s := 0) (by fun_prop)).prodMk
    ((IsProj.hasCirc (s := 0) (by fun_prop)).prodMk (once.share texts))).mono (by omega)

variable [LinearBits W] [LinearBits I]
omit [Zero Ω]

omit h [Fintype W] [Fintype I] [Bits Ω] [Bits A] [Bits R] in
/-- Translating the input takes one gate for each bit of a point. -/
private theorem point : HasCirc (fun p : SampleString W I K K' T Z e × Z × W × I => p.2.2 + p.1.1) (len (W × I)) :=
  ((IsProj.hasCirc (s := 0) (by fun_prop)).add (IsProj.hasCirc (s := 0) (by fun_prop))).mono (by omega)

/-- The size of the circuit that tests whether a sample is usable. -/
theorem usable : HasCirc (X.usable (Z := Z) (e := e))
    (Z₂ + Z₀ + 2 * len (W × I) + Fintype.card I * (len I + 2) + 1) := by
  have good := h.good.comp ((IsProj.hasCirc (s := 0)
    (f := fun p : SampleString W I K K' T Z e × Z × W × I => p.1.2.1.1) (by fun_prop)).prodMk point)
  have named := (h.columns.comp_proj (f := fun p : SampleString W I K K' T Z e × Z × W × I => p.1.2.1.2)
    (by fun_prop)).lookup (IsProj.id.snd.comp_circ point)
  exact (good.mul named).mono (by rw [len_F2, mul_one]; omega)

/-- The size of the circuit that selects the slice of an input, reads its `e` bits and decodes them. -/
theorem value [Faithful Z] [Bits Y] (hdec : HasCirc dec s) : HasCirc (X.value (Z := Z) dec)
    (s + e * Z₂ + Fintype.card Z * (len Z + 2 * (e * len T)) + len (W × I)) := by
  have texts : HasCirc (fun p : SampleString W I K K' T Z e × Z × W × I => p.1.2.2 p.2.1) _ :=
    (IsProj.hasCirc (s := 0) (by fun_prop)).lookup (IsProj.hasCirc (s := 0) (by fun_prop))
  have reads := HasCirc.pi_const fun j => h.read.comp_proj
    (f := fun p : (SampleString W I K K' T Z e × Z × W × I) × (Fin e → T) × W × I => ((p.1.1.2.1.1, p.2.1 j), p.2.2))
    (by fun_prop)
  exact (hdec.comp ((texts.prodMk point).share reads)).mono (by simp only [len_fun, Fintype.card_fin]; omega)

end Sized

end SeededTexts

end Pke.Keys
