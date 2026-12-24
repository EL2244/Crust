import ThreeXors.Background.RandomizedEncodings.EntriesOfTriangularEncoding
import ThreeXors.Background.RandomizedEncodings.TriangularEncoding
import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.Circuit.Degree
import Foundations.Math.Sizes
import Foundations.Prob.Indist

/-! # Perfect randomized encodings

Definition 12.33 and Lemmas 12.34 and 12.36. An encoding reveals the value of a map and nothing else. Encodings can be
built bit by bit, they compose, and they preserve indistinguishability. A map with branching programs has an encoding of
polynomial size that is γ-local: each output bit is v₁v₂v₃ + v₄ + v₅ for five input bits, coins or constants
(`HasProgs.exists_cubicLocal`). This is the only operation that a cell program can perform. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke

variable {α β γ δ Ω Ω' : Type} [Bits β] [Bits γ] [Bits δ] [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {s t : ℕ}

/-- E is a perfect randomized encoding of f with the decoder `dec` (Definition 12.33). Decoding always gives the value,
and the encoding is distributed as a random 1-local map (`IsShift`) of the value. -/
structure PerfectEncBy (f : α → β) (E : α → Ω → γ) (dec : γ → β) : Prop where
  correct : ∀ x ρ, dec (E x ρ) = f x
  simulated : ∃ sim : Ω → β → γ, (∀ ρ, IsShift (sim ρ)) ∧ ∀ x, law (E x) = law fun ρ => sim ρ (f x)

namespace PerfectEncBy
variable {f : α → β} {E : α → Ω → γ} {dec : γ → β}

/-- A body that permutes the coins, with one more bit from which the value can be decoded, is a perfect encoding. The
body is uniform, and together with the value it determines that bit. -/
theorem of_bijective [Bits Ω] {f : α → F2} {body : α → Ω → Ω} {corner : α → Ω → F2} {dec : Ω → F2}
    (bij : ∀ x, Function.Bijective (body x)) (value : ∀ x ρ, dec (body x ρ) + corner x ρ = f x) :
    PerfectEncBy f (fun x ρ => (body x ρ, corner x ρ)) fun y => dec y.1 + y.2 := by
  refine ⟨value, fun ρ v => (ρ, dec ρ + v), fun _ => .of_F2 _, fun x => ?_⟩
  rw [← law_comp (law_bijective (bij x)) fun ρ => (ρ, dec ρ + f x)]
  exact law_congr fun ρ => by rw [← value x ρ, add_add_cancel_left]

/-- Lemma 12.34(b): encodings of the output bits, with independent coins, form an encoding of the map. -/
theorem of_bits [AddCommGroup β] [LinearBits β] {E : Idx β → α → Ω → γ} {dec : Idx β → γ → F2}
    (h : ∀ j, PerfectEncBy (fun x => bit j (f x)) (E j) (dec j)) :
    PerfectEncBy f (fun x (ρ : Idx β → Ω) j => E j x (ρ j)) fun y => ofBits β id fun j => dec j (y j) := by
  choose sim shift same using fun j => (h j).simulated
  exact ⟨fun x ρ => Faithful.inj (funext fun j => (bit_ofBits ..).trans ((h j).correct x _)),
    fun ρ v j => sim j (ρ j) (bit j v), fun ρ => .pi fun j => (shift j _).comp (IsProj.id.bit j).isShift,
    fun x => law_pi_congr fun j => same j x⟩

/-- Lemma 12.34(c): an encoding of an encoding of f is an encoding of f. -/
theorem trans {E' : α × Ω → Ω' → δ} {dec' : δ → γ} (h : PerfectEncBy f E dec)
    (h' : PerfectEncBy (fun p : α × Ω => E p.1 p.2) E' dec') :
    PerfectEncBy f (fun x (ρ : Ω × Ω') => E' (x, ρ.1) ρ.2) fun y => dec (dec' y) := by
  obtain ⟨value, sim, shift, same⟩ := h
  obtain ⟨value', sim', shift', same'⟩ := h'
  refine ⟨fun x ρ => (congrArg dec (value' ..)).trans (value ..), fun ρ v => sim' ρ.2 (sim ρ.1 v),
    fun ρ => (shift' _).comp (shift _), fun x => ?_⟩
  calc _ = law fun ρ : Ω × Ω' => sim' ρ.2 (E x ρ.1) := law_prod_congr fun ω => same' (x, ω)
    _ = _ := by
      rw [law_prod', law_prod']
      exact Law.bind_congr _ fun ω => law_comp_congr (same x) (sim' ω)

/-- A perfect encoding stays one after renaming its coins and its outputs. -/
theorem rename (h : PerfectEncBy f E dec) (φ : Ω' ≃ Ω) {ψ : γ ≃ δ} (hψ : IsRenaming ψ) :
    PerfectEncBy f (fun x ρ => ψ (E x (φ ρ))) fun y => dec (ψ.symm y) := by
  obtain ⟨value, sim, shift, same⟩ := h
  refine ⟨fun x ρ => by simp [value], fun ρ v => ψ (sim (φ ρ) v), fun ρ => hψ.proj.isShift.comp (shift _),
    fun x => law_comp_congr ?_ ψ⟩
  rw [law_equiv φ (E x), law_equiv φ fun ρ => sim ρ (f x), same]

/-- Lemma 12.34(d): inputs whose values under f are indistinguishable have indistinguishable encodings. Nothing is lost,
since the simulator is 1-local. -/
theorem indist (h : PerfectEncBy f E dec) {Ξ : Type} [Finite Ξ] [Nonempty Ξ] {X X' : Ξ → α} {ε : ℝ}
    (H : (law fun ξ => f (X ξ)) ≈[s, ε] law fun ξ => f (X' ξ)) :
    (law fun p : Ξ × Ω => E (X p.1) p.2) ≈[s, ε] law fun p : Ξ × Ω => E (X' p.1) p.2 := by
  obtain ⟨-, sim, shift, same⟩ := h
  have simulate (X : Ξ → α) : (law fun p : Ξ × Ω => E (X p.1) p.2) = law fun p : Ξ × Ω => sim p.2 (f (X p.1)) :=
    law_prod_congr fun ξ => same (X ξ)
  rw [simulate, simulate]
  exact Indist.law_prod' fun ρ => H.map_shift (shift ρ)

/-- If a randomized map E₀ hides the difference between two inputs, then so does an encoding of it. One string holds the
coins of both. -/
theorem indist_append {r₀ r : ℕ} {E₀ : α → V r₀ → β} {E : α × V r₀ → V r → γ}
    (h : PerfectEncBy (fun p : α × V r₀ => E₀ p.1 p.2) E dec) {x x' : α} {ε : ℝ} (H : law (E₀ x) ≈[s, ε] law (E₀ x')) :
    (law fun ρ : V (r₀ + r) => E (x, left ρ) (right ρ)) ≈[s, ε] law fun ρ : V (r₀ + r) => E (x', left ρ) (right ρ) := by
  have coins (x) : (law fun ρ : V (r₀ + r) => E (x, left ρ) (right ρ)) = law fun p : V r₀ × V r => E (x, p.1) p.2 := by
    rw [← law_equiv (Fin.appendEquiv r₀ r)]
    exact law_congr fun p => by simp [Fin.appendEquiv]
  rw [coins, coins]
  exact h.indist (X := (x, ·)) (X' := (x', ·)) H

end PerfectEncBy

/-- `E` perfectly encodes `f`, with a decoder computed by a circuit of size `t`. -/
def PerfectEnc (f : α → β) (E : α → Ω → γ) (t : ℕ) : Prop := ∃ dec : γ → β, HasCirc dec t ∧ PerfectEncBy f E dec

namespace PerfectEnc
variable {f : α → β} {E : α → Ω → γ}

theorem mono (h : PerfectEnc f E s) (le : s ≤ t) : PerfectEnc f E t :=
  let ⟨dec, circ, h⟩ := h
  ⟨dec, circ.mono le, h⟩

/-- The encoding by a body and one more bit, with the size of its decoder. -/
theorem of_bijective [Bits Ω] {f : α → F2} {body : α → Ω → Ω} {corner : α → Ω → F2} {dec : Ω → F2}
    (circ : HasCirc dec t) (bij : ∀ x, Function.Bijective (body x))
    (value : ∀ x ρ, dec (body x ρ) + corner x ρ = f x) :
    PerfectEnc f (fun x ρ => (body x ρ, corner x ρ)) (t + 1) :=
  ⟨_, ((circ.comp_proj IsProj.id.fst).add (IsProj.id.snd.hasCirc (s := 0))).mono (by simp), .of_bijective bij value⟩

/-- When the output bits are encoded separately, the sizes of the decoders add. -/
theorem of_bits [AddCommGroup β] [LinearBits β] {E : Idx β → α → Ω → γ}
    (h : ∀ j, PerfectEnc (fun x => bit j (f x)) (E j) t) :
    PerfectEnc f (fun x (ρ : Idx β → Ω) j => E j x (ρ j)) (len β * t) := by
  choose dec circ h using h
  refine ⟨_, ?_, .of_bits h⟩
  exact (isProj_ofBits id).comp_circ (card_idx (α := β) ▸ .pi_const fun j => (circ j).comp_proj (.apply j))

/-- Under composition, the sizes of the decoders add. -/
theorem trans {E' : α × Ω → Ω' → δ} (h : PerfectEnc f E s) (h' : PerfectEnc (fun p : α × Ω => E p.1 p.2) E' t) :
    PerfectEnc f (fun x (ρ : Ω × Ω') => E' (x, ρ.1) ρ.2) (s + t) :=
  let ⟨_, circ, h⟩ := h
  let ⟨_, circ', h'⟩ := h'
  ⟨_, circ.comp circ', h.trans h'⟩

/-- Renaming the coins and the output bits does not change the size of the decoder. -/
theorem rename (h : PerfectEnc f E t) (φ : Ω' ≃ Ω) {ψ : γ ≃ δ} (hψ : IsRenaming ψ) :
    PerfectEnc f (fun x ρ => ψ (E x (φ ρ))) t :=
  let ⟨_, circ, h⟩ := h
  ⟨_, circ.comp_proj hψ.proj_symm, h.rename φ hψ⟩

end PerfectEnc

/-- The triangular encoding is a perfect encoding of a path sum. It consists of the entries other than the
corner, together with the corner. -/
theorem TriEnc.Spec.perfectEncBy {S : ℕ} {T : TriEnc S} (h : T.Spec) (L : α → Pair S → F2) :
    PerfectEncBy (fun x => pathSum fun u v => L x (u, v))
      (fun x g => (fun p => T.entry (L x) g 0 (some p), T.entry (L x) g 0 none)) fun y => triBody y.1 + y.2 :=
  .of_bijective (fun x => h.bijective_entry (L x) 0) fun x g => by rw [add_comm, ← triDec, h.dec_entry, add_zero]

/-- The encoding of a sum t₁ + … + t_q by the bits t₁ + r₁, r₁ + t₂ + r₂, …, r_q, for coins r. Each bit involves at most
one summand, and all of them add up to the sum. -/
def maskedSummands {q : ℕ} (t r : V q) : V q × F2 :=
  (r + fun j => t j + (Fin.cons 0 r : V (q + 1)) j.castSucc, (Fin.cons 0 r : V (q + 1)) (.last q))

/-- This is a perfect encoding of the sum, because the first q bits are a triangular, and so bijective, function of the
coins. -/
theorem perfectEncBy_maskedSummands {q : ℕ} (T : α → V q) :
    PerfectEncBy (fun x => ∑ j, T x j) (fun x => maskedSummands (T x)) fun y => ∑ j, y.1 j + y.2 := by
  refine .of_bijective (dec := fun y : V q => ∑ j, y j) (fun x => ?_) fun x r => ?_
  · refine bijective_triangular_add (K := fun _ => F2) Fin.val fun j r r' same => congrArg _ ?_
    have earlier (l : Fin (q + 1)) (le : l.val ≤ j) : (Fin.cons 0 r : V (q + 1)) l = (Fin.cons 0 r' : V (q + 1)) l := by
      induction l using Fin.cases with
      | zero => rfl
      | succ l => exact same l le
    exact earlier _ le_rfl
  · simp only [Pi.add_apply, Finset.sum_add_distrib, add_assoc, ← Fin.sum_univ_castSucc, Fin.sum_cons, zero_add]
    rw [← add_assoc, add_add_cancel_middle]

/-- Its decoder has size q + 1. -/
theorem perfectEnc_sum {q : ℕ} (T : α → V q) :
    PerfectEnc (fun x => ∑ j, T x j) (fun x => maskedSummands (T x)) (q + 1) :=
  ⟨_, ((HasCirc.sum _ fun j _ => ((IsProj.apply j).comp IsProj.id.fst).hasCirc (s := 0)).add
    (IsProj.id.snd.hasCirc (s := 0))).mono (by simp), perfectEncBy_maskedSummands T⟩

/-- If the summands are cubic monomials, then each masked summand has the form v₁v₂v₃ + v₄ + v₅. -/
theorem maskedSummands_monVal {q : ℕ} {ι : Type} (c : V q) (m : Fin q → Fin 3 → Option ι) (z : ι → F2) (r : V q)
    (j : Fin q) : (maskedSummands (fun j => c j * monVal (m j) z) r).1 j =
      c j * (m j 0).elim 1 z * (m j 1).elim 1 z * (m j 2).elim 1 z + r j + (Fin.cons 0 r : V (q + 1)) j.castSucc := by
  simp only [maskedSummands, Pi.add_apply, monVal, Fin.prod_univ_three]
  ring

variable [Bits α]

/-- The map is γ-local (Section 12.6): each output bit is v₁v₂v₃ + v₄ + v₅ for five fixed input bits or constants. -/
def IsCubicLocal (f : α → β) : Prop :=
  ∀ j, ∃ v : α → Fin 5 → F2, IsProj v ∧ ∀ x, bit j (f x) = v x 0 * v x 1 * v x 2 + v x 3 + v x 4

/-- A projection on the input side keeps a map γ-local. -/
theorem IsCubicLocal.comp_proj {g : β → γ} {f : α → β} (hg : IsCubicLocal g) (hf : IsProj f) :
    IsCubicLocal fun x => g (f x) := fun j =>
  let ⟨v, hv, e⟩ := hg j
  ⟨fun x => v (f x), hv.comp hf, fun x => e (f x)⟩

/-- The polynomial γ of five input bits or constants is γ-local. -/
theorem isCubicLocal_F2 {a b c d e : α → F2} (ha : IsProj a) (hb : IsProj b) (hc : IsProj c) (hd : IsProj d)
    (he : IsProj e) : IsCubicLocal fun x => a x * b x * c x + d x + e x := fun _ =>
  ⟨fun x => ![a x, b x, c x, d x, e x], ha.cons (hb.cons (hc.cons (hd.cons (he.cons (.const _))))), fun _ => rfl⟩

/-- A projection is γ-local. -/
theorem IsProj.isCubicLocal {f : α → β} (h : IsProj f) : IsCubicLocal f := fun j => by
  simpa using isCubicLocal_F2 (.const 0) (.const 0) (.const 0) (.const 0) (h.bit j) ()

/-- A projection on the output side keeps a map γ-local. -/
theorem IsProj.comp_cubicLocal {g : β → γ} {f : α → β} (hg : IsProj g) (hf : IsCubicLocal f) :
    IsCubicLocal fun x => g (f x) := fun j =>
  comp_mem_of_mem_inputs (S := {w | IsCubicLocal w}) (fun j _ => hf j) (fun c => (IsProj.const c).isCubicLocal)
    (hg j) ()

/-- A bit of degree at most 3 has a γ-local perfect encoding: write it as a sum of monomials, and mask the summands. -/
theorem DegLE.exists_cubicLocal {f : α → F2} (h : DegLE f 3) :
    ∃ E : α → V ((len α + 1) ^ 3) → V ((len α + 1) ^ 3) × F2, PerfectEnc f E ((len α + 1) ^ 3 + 1) ∧
      IsCubicLocal fun p : α × _ => E p.1 p.2 := by
  classical
  -- Write f as a sum with one summand for each triple of input bits or ones.
  obtain ⟨F, hF, eF⟩ := h.exists_comp_bits
  obtain ⟨c, ec⟩ := hF.exists_tuple
  let e : Fin ((len α + 1) ^ 3) ≃ (Fin 3 → Option (Idx α)) := (Fintype.equivFinOfCardEq (by simp [card_idx])).symm
  have sum : f = fun x => ∑ j, c (e j) * monVal (e j) (bits x) :=
    funext fun x => (eF x).trans ((ec _).trans (e.sum_comp _).symm)
  refine ⟨_, sum ▸ perfectEnc_sum _, ?_⟩
  -- The five arguments of a masked summand are three factors and two coins, and the last bit is a coin.
  have chain (l) : IsProj fun p : α × V ((len α + 1) ^ 3) => (Fin.cons 0 p.2 : V (_ + 1)) l := by fun_prop
  have letter (o : Option (Idx α)) : IsProj fun p : α × V ((len α + 1) ^ 3) => o.elim 1 (bits p.1) := by fun_prop
  rintro (⟨j, _⟩ | _)
  · obtain ⟨v, hv, value⟩ := isCubicLocal_F2 ((letter (e j 0)).const_mul (c (e j))) (letter (e j 1)) (letter (e j 2))
      ((IsProj.apply j).comp IsProj.id.snd) (chain j.castSucc) ()
    exact ⟨v, hv, fun p => (maskedSummands_monVal (fun j => c (e j)) (fun j => e j) (bits p.1) p.2 j).trans (value p)⟩
  · exact (chain (.last _)).isCubicLocal ()

variable [AddCommGroup β] [LinearBits β]

/-- Lemma 12.36, with the exponent 40 in place of 11: a map with branching programs has a γ-local perfect encoding of
polynomial size. Each output bit is first encoded in degree 3, and each bit of that encoding is then split into masked
monomials. -/
theorem HasProgs.exists_cubicLocal {f : α → β} {S M : ℕ} (h : HasProgs f S) (two : 2 ≤ M) (hα : len α ≤ M)
    (hβ : len β ≤ M) (hS : S ≤ M) :
    ∃ (r e : ℕ) (E : α → V r → V e), r + e ≤ M ^ 40 ∧ PerfectEnc f E (M ^ 40) ∧
      IsCubicLocal fun p : α × V r => E p.1 p.2 := by
  -- Encode each output bit in degree 3, by Lemma 12.35.
  choose body corner dec hbody hcorner hdec bij value using fun j => (h j).exists_encoding Alg.triStatement
  have first := PerfectEnc.of_bits fun j => .of_bijective (hdec j).hasCirc (bij j) (value j)
  let E₁ (p : α × (Idx β → Pair S → F2)) (j) := (body j p.1 (p.2 j), corner j p.1 (p.2 j))
  have degree (i) : DegLE (fun p => bit i (E₁ p)) 3 := by
    obtain ⟨j, ⟨u, _⟩ | _⟩ := i
    · exact (hbody j u).comp_affine (f := fun p : α × (Idx β → Pair S → F2) => (p.1, p.2 j)) (by fun_prop)
    · exact (hcorner j).comp_affine (f := fun p : α × (Idx β → Pair S → F2) => (p.1, p.2 j)) (by fun_prop)
  -- Encode each bit of the result by masked monomials, and compose the two encodings.
  choose E₂ second cubic using fun i => (degree i).exists_cubicLocal
  have both := first.trans (PerfectEnc.of_bits second)
  -- Number the coins and the output bits, and count them and the gates of the decoder.
  let q := (len (α × (Idx β → Pair S → F2)) + 1) ^ 3
  obtain ⟨φ, hφ⟩ := exists_isRenaming ((Idx β → Pair S → F2) × (Idx (Idx β → (Pair S → F2) × F2) → V q))
  obtain ⟨ψ, hψ⟩ := exists_isRenaming (Idx (Idx β → (Pair S → F2) × F2) → V q × F2)
  refine ⟨_, _, _, ?_, (both.rename φ.symm hψ).mono ?_, hψ.proj.comp_cubicLocal fun i => ?_⟩
  · simp only [q, len_prod, len_fun, len_F2, card_idx, Fintype.card_prod, Fintype.card_fin]
    monomial_bound two
  · simp only [len_prod, len_fun, len_F2, card_idx, Fintype.card_prod, Fintype.card_fin]
    monomial_bound two
  · have := hφ.proj_symm
    exact (cubic i.1).comp_proj (f := fun p : α × V _ => ((p.1, (φ.symm p.2).1), (φ.symm p.2).2 i.1)) (by fun_prop) i.2

end Pke
