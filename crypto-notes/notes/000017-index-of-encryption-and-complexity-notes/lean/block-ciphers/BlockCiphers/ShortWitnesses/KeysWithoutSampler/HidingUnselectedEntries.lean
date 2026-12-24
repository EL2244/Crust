import BlockCiphers.ShortWitnesses.KeysWithoutSampler.PadsWithHeaders
import BlockCiphers.ShortWitnesses.Summation.NodeOfStage

/-! Shares and sealed entries can be simulated so that the pads of all unselected entries are uniform (`nodeH`). A
table stored at shifted positions under pseudorandom pads reveals only the opened entry, at a uniform position
(`masked_tableH`). The labels of masked inputs to a garbled circuit can also be simulated (`sim_labels`). -/

open scoped Classical

section
noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Kdm

open Finset

namespace Deal

variable {lam s : ℕ} {ε δ₀ δ₁ : ℝ} {D : Type} [Fintype D] (B : Deal lam D s δ₀ δ₁)

/-- The keys decoded from the shares n for the word z. -/
def opened (z : B.Lt → F2) (n : (B.Θ × B.Fs → B.Sh) × B.Pb) : B.Lt → Key lam × Key lam :=
  B.dec (z, fun θ => n.1 (θ, B.restr z θ), n.2)

/-- A common form for the two guesses: the keys are uniform, except for those of the word under the wrong
guess. -/
theorem guess (β : D → F2) (d : F2) : ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (z : Ξ → B.Lt → F2)
    (n : Ξ → (B.Θ × B.Fs → B.Sh) × B.Pb),
    (law fun ω => ((fun c => B.N ω d c (β (B.pt ω c)), B.pub ω d), B.V ω)) ≈[s, if d = ∑ j, β j then δ₀ else δ₁]
      law fun p : Ξ × (B.Lt × F2 → Key lam × Key lam) => (n p.1, fun q =>
        if d = 1 + ∑ j, β j ∧ q.2 = z p.1 q.1 then B.opened (z p.1) (n p.1) q.1 else p.2 q) := by
  by_cases h : d = ∑ j, β j
  · obtain ⟨Ξ, _, _, n, hn⟩ := B.right β
    refine ⟨Ξ, inferInstance, inferInstance, 0, n, ?_⟩
    convert hn using 1
    · rw [ite_eq_left h]
    · rw [h]
    · simp [h]
  · obtain ⟨Ξ, _, _, z, n, hn⟩ := B.wrong β
    obtain rfl : d = 1 + ∑ j, β j := by rw [add_comm, F2.add_one_eq_of_ne h]
    refine ⟨Ξ, inferInstance, inferInstance, z, n, ?_⟩
    simpa [h, opened] using hn

/-- The shares are replaced; the entries other than those at the true sum and the word are hidden, and the
pads of these entries turn uniform. -/
theorem node {P : Str} {pad : Key lam → P} (hpad : Pseudorandom s ε pad) (β : D → F2) :
    ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (x : Ξ → B.Wd → F2) (n : Ξ → B.Shares) (G : Ξ → B.Wd → Key lam)
      (E : Ξ → B.Sealed), (∀ ξ, x ξ none = ∑ j, β j) ∧
      (∀ ξ, B.unsealEntries (E ξ, x ξ, B.dec (B.word (x ξ), fun θ => (n ξ).at θ (B.cell (x ξ) θ),
        (n ξ (1 + x ξ none)).2)) = G ξ) ∧
      ∀ {γ : Type} [Bits γ] (Φ : B.Sealed → B.Shares → (B.Wd → F2 → P) → γ),
        (∀ T, IsShift fun p : B.Sealed × B.Shares => Φ p.1 p.2 T) →
        (∀ E n, EntryShift (Φ E n)) →
        (law fun p : (F2 → B.Ω) × (B.Wd → F2 → Key lam) =>
            Φ (B.sealEntries p.1 p.2) (B.shares β p.1) fun a b => pad (p.2 a b))
          ≈[s, Fintype.card B.Wd * ε + (δ₀ + δ₁)] law fun p : Ξ × (B.Wd → F2 → P) =>
            Φ (E p.1) (n p.1) (plant₂ (fun a => pad (G p.1 a)) (x p.1) p.2) := by
  choose Ξ _ _ z n hn using B.guess β
  let w : F2 := 1 + ∑ j, β j
  let x (ξ : ∀ d, Ξ d) : B.Wd → F2 := fun o => o.elim (∑ j, β j) (z w (ξ w))
  -- in the ideal world the sealed entries consist of G under the decoded keys and of uniform strings
  let E (ξ : ∀ d, Ξ d) (G : B.Wd → Key lam) (U : B.Sealed) : B.Sealed := fun p =>
    if p.1 = w ∧ p.2.2 = z p.1 (ξ p.1) p.2.1 then
      (G none, G (some p.2.1)) + B.opened (z p.1 (ξ p.1)) (n p.1 (ξ p.1)) p.2.1 else U p
  refine ⟨(∀ d, Ξ d) × (B.Wd → Key lam) × B.Sealed, inferInstance, inferInstance, fun ξ => x ξ.1,
    fun ξ d => n d (ξ.1 d), fun ξ => ξ.2.1, fun ξ => E ξ.1 ξ.2.1 ξ.2.2, fun _ => rfl, fun ξ => ?_,
    fun {γ} _ Φ hΦ hΦ' => ?_⟩
  · have entry (l : B.Lt) : E ξ.1 ξ.2.1 ξ.2.2 (w, l, z w (ξ.1 w) l) +
        B.opened (z w (ξ.1 w)) (n w (ξ.1 w)) l = (ξ.2.1 none, ξ.2.1 (some l)) := by
      simp only [E, and_self, ite_true, add_assoc, LinearBits.add_self, add_zero]
    funext o
    cases o with
    | none => exact congrArg Prod.fst (entry _)
    | some l => exact congrArg Prod.snd (entry l)
  let Y := B.Wd → F2 → Key lam
  let entries (y : Y) : B.Sealed := fun p => (y none (1 + p.1), y (some p.2.1) p.2.2)
  -- treat the matrix as advice and replace the shares and the keys
  have first := (Indist.pi hn).shift_advice (Ξ := Y)
    (Φ := fun y v => Φ (fun p => entries y p + (v p.1).2 p.2) (fun d => (v d).1) fun a b => pad (y a b))
    fun y => (hΦ _).comp (f := fun v : F2 → ((B.Θ × B.Fs → B.Sh) × B.Pb) × (B.Lt × F2 → Key lam × Key lam) =>
      (fun p => entries y p + (v p.1).2 p.2, fun d => (v d).1)) (by fun_prop)
  -- replace the idle keys
  have last := Indist.law_prod (Ξ := (∀ d, Ξ d) × (B.Wd → Key lam) × B.Sealed)
    (X := fun p : _ × Y => Φ (E p.1.1 p.1.2.1 p.1.2.2) (fun d => n d (p.1.1 d))
      fun a b => pad (plant₂ p.1.2.1 (x p.1.1) p.2 a b))
    (Y := fun p : _ × (B.Wd → F2 → P) => Φ (E p.1.1 p.1.2.1 p.1.2.2) (fun d => n d (p.1.1 d))
      (plant₂ (fun a => pad (p.1.2.1 a)) (x p.1.1) p.2))
    fun ξ => (hΦ' (E ξ.1 ξ.2.1 ξ.2.2) fun d => n d (ξ.1 d)).idle hpad ξ.2.1 (x ξ.1)
  rw [← law_equiv (Equiv.prodComm _ _)]
  refine ((first.trans (Indist.of_eq ?_)).trans last).mono le_rfl (le_of_eq ?_)
  · -- between these two steps, the idle entries are hidden by the one-time pads
    let e₁ : (∀ d, Ξ d) × Y × B.Sealed ≃ Y × ∀ d, Ξ d × (B.Lt × F2 → Key lam × Key lam) :=
      ⟨fun p => (p.2.1, fun d => (p.1 d, fun q => p.2.2 (d, q))),
        fun p => (fun d => (p.2 d).1, p.1, fun q => (p.2 q.1).2 q.2), fun _ => rfl, fun _ => rfl⟩
    let e₂ : (∀ d, Ξ d) × (Y × (B.Wd → Key lam)) × B.Sealed ≃ ((∀ d, Ξ d) × (B.Wd → Key lam) × B.Sealed) × Y :=
      ⟨fun p => ((p.1, p.2.1.2, p.2.2), p.2.1.1), fun p => (p.1.1, (p.2, p.1.2.1), p.1.2.2), fun _ => rfl, fun _ => rfl⟩
    rw [← law_equiv e₁, ← law_equiv e₂]
    refine law_prod_congr fun ξ => ?_
    rw [← law_comp (law_pair_unif (law_plant₂ (x ξ)) fun p => law_add_left (entries (plant₂ p.2 (x ξ) p.1)))]
    refine law_congr fun ⟨⟨Z, G⟩, U⟩ => congrArg (Φ · _ _) (funext fun ⟨d, l, b⟩ => ?_)
    by_cases h : d = w ∧ b = z d (ξ d) l
    · refine (congrArg _ (ite_eq_left h)).trans ((congrArg (· + _) ?_).trans (ite_eq_left h).symm)
      obtain ⟨rfl, rfl⟩ := h
      exact Prod.ext (ite_eq_left (CharTwo.add_cancel_left ..)) (ite_eq_left rfl)
    · refine (congrArg _ (ite_eq_right h)).trans (.trans ?_ (ite_eq_right h).symm)
      change entries (plant₂ G (x ξ) Z) _ + (entries (plant₂ G (x ξ) Z) _ + U _) = U _
      rw [LinearBits.add_add_cancel_left]
  · rcases F2.eq_zero_or_one (∑ j, β j) with h | h <;> simp [h, F2.sum_univ] <;> ring

end Deal

end Pke.Kdm
end
end

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.Kdm
open Finset
namespace Deal
variable {lam s : ℕ} {ε δ₀ δ₁ : ℝ} {D : Type} [Fintype D] (B : Deal lam D s δ₀ δ₁)
/-- The shares are replaced; the entries other than those at the true sum and the word are hidden, and the
pads of these entries turn uniform. -/
theorem nodeH {P : Str} {Ωk : Type} [Finite Ωk] [Nonempty Ωk] {dk : Ωk → Key lam} {pad : Key lam → P}
    (hpad : Pseudorandom s ε fun ω => pad (dk ω)) (β : D → F2) :
    ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (x : Ξ → B.Wd → F2) (n : Ξ → B.Shares) (G : Ξ → B.Wd → Key lam)
      (E : Ξ → B.Sealed), (∀ ξ, x ξ none = ∑ j, β j) ∧
      (∀ ξ, B.unsealEntries (E ξ, x ξ, B.dec (B.word (x ξ), fun θ => (n ξ).at θ (B.cell (x ξ) θ),
        (n ξ (1 + x ξ none)).2)) = G ξ) ∧
      ∀ {γ : Type} [Bits γ] (Φ : B.Sealed → B.Shares → (B.Wd → F2 → P) → γ),
        (∀ T, IsShift fun p : B.Sealed × B.Shares => Φ p.1 p.2 T) →
        (∀ E n, EntryShift (Φ E n)) →
        (law fun p : (F2 → B.Ω) × (B.Wd → F2 → Ωk) =>
            Φ (B.sealEntries p.1 fun a b => dk (p.2 a b)) (B.shares β p.1) fun a b => pad (dk (p.2 a b)))
          ≈[s, Fintype.card B.Wd * ε + (δ₀ + δ₁)] law fun p : Ξ × (B.Wd → F2 → P) =>
            Φ (E p.1) (n p.1) (plant₂ (fun a => pad (G p.1 a)) (x p.1) p.2) := by
  choose Ξ _ _ z n hn using B.guess β
  let w : F2 := 1 + ∑ j, β j
  let x (ξ : ∀ d, Ξ d) : B.Wd → F2 := fun o => o.elim (∑ j, β j) (z w (ξ w))
  -- in the ideal world the sealed entries consist of G under the decoded keys and of uniform strings
  let E (ξ : ∀ d, Ξ d) (G : B.Wd → Ωk) (U : B.Sealed) : B.Sealed := fun p =>
    if p.1 = w ∧ p.2.2 = z p.1 (ξ p.1) p.2.1 then
      (dk (G none), dk (G (some p.2.1))) + B.opened (z p.1 (ξ p.1)) (n p.1 (ξ p.1)) p.2.1 else U p
  refine ⟨(∀ d, Ξ d) × (B.Wd → Ωk) × B.Sealed, inferInstance, inferInstance, fun ξ => x ξ.1,
    fun ξ d => n d (ξ.1 d), fun ξ o => dk (ξ.2.1 o), fun ξ => E ξ.1 ξ.2.1 ξ.2.2, fun _ => rfl, fun ξ => ?_,
    fun {γ} _ Φ hΦ hΦ' => ?_⟩
  · have entry (l : B.Lt) : E ξ.1 ξ.2.1 ξ.2.2 (w, l, z w (ξ.1 w) l) +
        B.opened (z w (ξ.1 w)) (n w (ξ.1 w)) l = (dk (ξ.2.1 none), dk (ξ.2.1 (some l))) := by
      simp only [E, and_self, ite_true, add_assoc, LinearBits.add_self, add_zero]
    funext o
    cases o with
    | none => exact congrArg Prod.fst (entry _)
    | some l => exact congrArg Prod.snd (entry l)
  let Y := B.Wd → F2 → Ωk
  let entries (y : Y) : B.Sealed := fun p => (dk (y none (1 + p.1)), dk (y (some p.2.1) p.2.2))
  -- treat the matrix as advice and replace the shares and the keys
  have first := (Indist.pi hn).shift_advice (Ξ := Y)
    (Φ := fun y v => Φ (fun p => entries y p + (v p.1).2 p.2) (fun d => (v d).1) fun a b => pad (dk (y a b)))
    fun y => (hΦ _).comp (f := fun v : F2 → ((B.Θ × B.Fs → B.Sh) × B.Pb) × (B.Lt × F2 → Key lam × Key lam) =>
      (fun p => entries y p + (v p.1).2 p.2, fun d => (v d).1)) (by fun_prop)
  -- replace the idle keys
  have last := Indist.law_prod (Ξ := (∀ d, Ξ d) × (B.Wd → Ωk) × B.Sealed)
    (X := fun p : _ × Y => Φ (E p.1.1 p.1.2.1 p.1.2.2) (fun d => n d (p.1.1 d))
      fun a b => pad (dk (plant₂ p.1.2.1 (x p.1.1) p.2 a b)))
    (Y := fun p : _ × (B.Wd → F2 → P) => Φ (E p.1.1 p.1.2.1 p.1.2.2) (fun d => n d (p.1.1 d))
      (plant₂ (fun a => pad (dk (p.1.2.1 a))) (x p.1.1) p.2))
    fun ξ => (hΦ' (E ξ.1 ξ.2.1 ξ.2.2) fun d => n d (ξ.1 d)).idle (pad := fun ω => pad (dk ω)) hpad ξ.2.1 (x ξ.1)
  rw [← law_equiv (Equiv.prodComm _ _)]
  refine ((first.trans (Indist.of_eq ?_)).trans last).mono le_rfl (le_of_eq ?_)
  · -- between these two steps, the idle entries are hidden by the one-time pads
    let e₁ : (∀ d, Ξ d) × Y × B.Sealed ≃ Y × ∀ d, Ξ d × (B.Lt × F2 → Key lam × Key lam) :=
      ⟨fun p => (p.2.1, fun d => (p.1 d, fun q => p.2.2 (d, q))),
        fun p => (fun d => (p.2 d).1, p.1, fun q => (p.2 q.1).2 q.2), fun _ => rfl, fun _ => rfl⟩
    let e₂ : (∀ d, Ξ d) × (Y × (B.Wd → Ωk)) × B.Sealed ≃ ((∀ d, Ξ d) × (B.Wd → Ωk) × B.Sealed) × Y :=
      ⟨fun p => ((p.1, p.2.1.2, p.2.2), p.2.1.1), fun p => (p.1.1, (p.2, p.1.2.1), p.1.2.2), fun _ => rfl, fun _ => rfl⟩
    rw [← law_equiv e₁, ← law_equiv e₂]
    refine law_prod_congr fun ξ => ?_
    rw [← law_comp (law_pair_unif (law_plant₂ (x ξ)) fun p => law_add_left (entries (plant₂ p.2 (x ξ) p.1)))]
    refine law_congr fun ⟨⟨Z, G⟩, U⟩ => congrArg (Φ · _ _) (funext fun ⟨d, l, b⟩ => ?_)
    by_cases h : d = w ∧ b = z d (ξ d) l
    · refine (congrArg _ (ite_eq_left h)).trans ((congrArg (· + _) ?_).trans (ite_eq_left h).symm)
      obtain ⟨rfl, rfl⟩ := h
      exact Prod.ext (congrArg dk (ite_eq_left (CharTwo.add_cancel_left ..))) (congrArg dk (ite_eq_left rfl))
    · refine (congrArg _ (ite_eq_right h)).trans (.trans ?_ (ite_eq_right h).symm)
      change entries (plant₂ G (x ξ) Z) _ + (entries (plant₂ G (x ξ) Z) _ + U _) = U _
      rw [LinearBits.add_add_cancel_left]
  · rcases F2.eq_zero_or_one (∑ j, β j) with h | h <;> simp [h, F2.sum_univ] <;> ring

end Deal
section
variable {s : ℕ} {ε δ : ℝ}
/-- For the index c, the entry S c h is stored at the place h = c + ψ under the key belonging to h. One place
is revealed together with its key: this place is uniform, and the remaining entries stay hidden. -/
theorem masked_tableH {C K K' : Type} {T : Str} [AddCommGroup C] [Bits C] [LinearBits C] [Fintype C] [DecidableEq C]
    [Bits K'] [Finite K] [Nonempty K] (dk : K → K') {pad : K → T} (h : Pseudorandom s ε pad) (c : C) (S : C → C → T) :
    (law fun p : C × (C → K) => ((c + p.1, dk (p.2 (c + p.1))), fun a => S (a + p.1) a + pad (p.2 a)))
      ≈[s, Fintype.card C * ε]
      law fun p : (C × K) × (C → T) => ((p.1.1, dk p.1.2), Function.update p.2 p.1.1 (S c p.1.1 + pad p.1.2)) := by
  have coins := law_pair_unif (law_add_left c) fun a => law_update (K := fun _ : C => K) a
  let e : (C × K) × (C → K) ≃ C × (C → K) × K :=
    ⟨fun p => (p.1.1, p.2, p.1.2), fun p => ((p.1, p.2.2), p.2.1), fun _ => rfl, fun _ => rfl⟩
  rw [← law_comp coins, ← law_equiv e]
  refine Indist.law_prod fun q => ?_
  have := Indist.map_shift (Pseudorandom.pi fun a => h.const_add (S (a + (c + q.1)) a))
    (f := fun V => ((q.1, dk q.2), Function.update V q.1 (S c q.1 + pad q.2))) (IsProj.isShift (by fun_prop))
  rw [law_map, unif_map] at this
  convert this using 2 with k
  funext k
  refine Prod.ext (by simp [e, LinearBits.add_add_cancel_left]) (funext fun a => ?_)
  by_cases ha : a = q.1
  · subst ha
    simp [e, add_left_comm _ c, LinearBits.add_self]
  · simp [e, ha]

namespace GarblingH

variable {C I J K : Type} {O : Str} [Bits C] [Finite I] [Fintype J] [Finite K] [Nonempty K]
  {f : C × (I ⊕ J → F2) → O} {W : ℕ} (G : GarblingH f s δ W) {pad : K → G.Pd}

/-- For the inputs in J, the pads are derived from keys. -/
theorem sim_keys (h : Pseudorandom s ε pad) (c : C) (x : I → F2) (act : I → G.Pd) (y : J → F2) (k : J → K) :
    (law fun p : (G.Ω × (I → F2 → G.Pd)) × (J → F2 → K) =>
      G.gb p.1.1 (c, Sum.elim (plant₂ act x p.1.2) fun j b => pad (plant₂ k y p.2 j b)))
      ≈[s, Fintype.card J * ε + δ]
      law fun ξ : G.Sm => (G.rows ξ (Sum.elim x y) (Sum.elim act fun j => pad (k j)), G.ev (Sum.elim x y, Sum.elim act fun j => pad (k j),
        G.rows ξ (Sum.elim x y) (Sum.elim act fun j => pad (k j))) + f (c, Sum.elim x y)) := by
  refine Indist.trans (Indist.law_prod (Y := fun p : (G.Ω × (I → F2 → G.Pd)) × (J → F2 → G.Pd) =>
    G.gb p.1.1 (c, Sum.elim (plant₂ act x p.1.2) (plant₂ (fun j => pad (k j)) y p.2))) fun q => ?_) ?_
  · exact ((G.shift q.1 c).sumElim_right (plant₂ act x q.2)).idle h k y
  let e : (G.Ω × (I → F2 → G.Pd)) × (J → F2 → G.Pd) ≃ G.Ω × (I ⊕ J → F2 → G.Pd) :=
    (Equiv.prodAssoc ..).trans (.prodCongr (.refl _) (Equiv.sumArrowEquivProdArrow ..).symm)
  have := G.sim c (Sum.elim x y) (Sum.elim act fun j => pad (k j))
  rw [← law_equiv e] at this
  convert this using 2
  exact funext fun p => congrArg (fun T => G.gb p.1.1 (c, T)) (plant₂_sumElim act _ x y p.1.2 p.2).symm

/-- The inputs n in J are masked by secret bits π and revealed as labels, and the value v is the same for
every π. The labels then look uniform. -/
theorem sim_labels {K' : Type} [Bits K'] (dk : K → K') (h : Pseudorandom s ε pad) (c : (J → F2) → C) (x : I → F2) (act : I → G.Pd) (n : J → F2)
    {v : O} (hv : ∀ π, f (c π, Sum.elim x (n + π)) = v) :
    (law fun p : ((J → F2) × (J → F2 → K)) × G.Ω × (I → F2 → G.Pd) =>
      (G.gb p.2.1 (c p.1.1, Sum.elim (plant₂ act x p.2.2) fun j b => pad (p.1.2 j b)),
        fun j => (n j + p.1.1 j, dk (p.1.2 j (n j + p.1.1 j)))))
      ≈[s, Fintype.card J * ε + δ]
      law fun p : (J → F2 × K) × G.Sm =>
        ((G.rows p.2 (Sum.elim x fun j => (p.1 j).1) (Sum.elim act fun j => pad (p.1 j).2), G.ev (Sum.elim x fun j => (p.1 j).1,
        Sum.elim act fun j => pad (p.1 j).2,
        G.rows p.2 (Sum.elim x fun j => (p.1 j).1) (Sum.elim act fun j => pad (p.1 j).2)) + v), fun j => ((p.1 j).1, dk (p.1 j).2)) := by
  have cancel (y : J → F2) : n + (n + y) = y := add_add_cancel_left n y
  have coins := law_pair_unif (law_pair_unif (law_add_left n) fun y => law_plant₂ (P := K) y)
    fun _ => law_id (Ω := G.Ω × (I → F2 → G.Pd))
  let e : (J → F2 × K) × (G.Ω × (I → F2 → G.Pd)) × (J → F2 → K) ≃
      ((J → F2) × (J → F2 → K) × (J → K)) × G.Ω × (I → F2 → G.Pd) :=
    ⟨fun p => ((fun j => (p.1 j).1, p.2.2, fun j => (p.1 j).2), p.2.1),
      fun p => (fun j => (p.1.1 j, p.1.2.2 j), p.2, p.1.2.1), fun _ => rfl, fun _ => rfl⟩
  rw [← law_comp coins, ← law_equiv e]
  refine Indist.law_prod fun L => ?_
  have := (G.sim_keys h (c (n + fun j => (L j).1)) x act (fun j => (L j).1) fun j => (L j).2).map_shift
    (f := fun T => (T, fun j => ((L j).1, dk (L j).2))) (by fun_prop)
  rw [law_map, law_map, ← hv (n + fun j => (L j).1), cancel] at *
  convert this using 2
  refine funext fun p => Prod.ext rfl (funext fun j => ?_)
  have := congrFun (cancel fun j => (L j).1) j
  simp only [Pi.add_apply] at this
  simp [e, this, plant₂]

end GarblingH

end
end Pke.Kdm
