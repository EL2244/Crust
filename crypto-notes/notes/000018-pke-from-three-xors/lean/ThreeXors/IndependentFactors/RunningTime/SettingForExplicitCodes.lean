import ThreeXors.Compression.NoiseSystem.SettingFromCodes
import ThreeXors.Compression.RunningTime.BaseDataOfNoise
import ThreeXors.IndependentFactors.RunningTime.ComputingShiftSettings
import ThreeXors.IndependentFactors.RunningTime.SignatureForAllCodes

/-! # Computing the associated setting

The codes of Construction 27.16 complete two noise designs to a setting of the reduction, as in Section 27.7. This
setting is computable in polynomial time if its ingredients are (`uSetting_setting`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors.Time

open Pke.Keys Unif Noise Shift Quad Sig

instance {b k h : ℕ} [NeZero k] {Nd X J V Jx : Type} [Fintype X] [DecidableEq X] [Fintype J] [Fintype V] [Fintype Jx]
    [Coded J] [Coded V] [Coded Jx] {σ : System Nd (codes b k h) X} (Φ : Quad.Frame Nd J V Jx (codes b k h) b) (lam : ℕ)
    (Λ : Levels σ) (x : Holder b) : (fallAt Φ lam Λ x).IsCoded where
  index := ‹Coded J›
  hidden := ‹Coded V›
  gate := ‹Coded Jx›

noncomputable instance {b k h nK nI : ℕ} [NeZero k] {Nd X J V Jx : Type} [Fintype Nd] [Fintype X] [DecidableEq X]
    [Fintype J] [Fintype V] [Fintype Jx] [Coded Nd] [Coded X] [Coded J] [Coded V] [Coded Jx] {i : Bool}
    {ids : Fin nI → (codes b k h).Label} {σ : System Nd (codes b k h) X} (Φ : Quad.Frame Nd J V Jx (codes b k h) b)
    (lam : ℕ) (Λ : Levels σ) (top : Λ.B = b + 1) (A B : Sys (world nK i ids σ))
    (T : ((sources i A.me).cutLaw Φ lam Λ top).Terms) (Sec Pb W₀ W₁ : Type) [Fintype Sec] [DecidableEq Sec] [Fintype Pb]
    [Fintype W₀] [Fintype W₁] [Coded Sec] [Coded W₀] [Coded W₁] [Nonempty J] (κ π E : ℕ) (v₀ : Sec) (m : ℕ → ℕ)
    (inp : Sec → ℕ) : (setting Φ lam Λ top A B T Sec Pb W₀ W₁ κ π E v₀ m inp).IsCoded := {}

variable {α : Type} {e : α → Unif.Tree} {b k : ℕ} [NeZero k] {h : α → ℕ} {Nd X J V Jx : α → Type} {i c : α → Bool}
  [∀ a, Coded (Nd a)] [∀ a, Coded (X a)] [∀ a, Coded (J a)] [∀ a, Coded (V a)] [∀ a, Coded (Jx a)]
  [∀ a, Fintype (Nd a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Fintype (J a)] [∀ a, Fintype (V a)]
  [∀ a, Fintype (Jx a)] {σ : ∀ a, System (Nd a) (codes b k (h a)) (X a)}

/-- The further codes that the noise system takes from the signature are computable: two neutral bipartitions, and the
codes of the coins. -/
theorem uExtras_sig {nK : ℕ} {nI : α → ℕ} {ids : ∀ a, Fin (nI a) → (codes b k (h a)).Label}
    (hh : PTime e fun a => 2 ^ h a) (hσ : USystem e σ) (hids : PTime e ids) :
    UExtras e fun a => extras nK (ids a) (σ a) :=
  ⟨(uWorld_sig hh hσ (.const false) hids).ground, (PTime.pair (.const _) .none).pair (.const (β := Fin (b + 1)) 0),
    (PTime.pair (.const _) .none).pair (.const (β := Fin (b + 1)) 0),
    .of_finite (fun x : Holder b => ∃ c o, x = .inl (true, c, o)) (ptime_holder .var)⟩

variable {Φ : ∀ a, Quad.Frame (Nd a) (J a) (V a) (Jx a) (codes b k (h a)) b} {Λ : ∀ a, Levels (σ a)} {lam : α → ℕ}
  (hΦ : UFrame e Φ) (hσ : USystem e σ) (hΛ : ULevels e Λ)
include hΦ hσ hΛ

/-- The descent data made from the stage set of a holder are computable. -/
theorem uFall_fallAt {x : α → Holder b} (hx : PTime e x) : UFall e fun a => fallAt (Φ a) (lam a) (Λ a) (x a) :=
  have level : PTime (ext e fun _ => ℕ) fun p => Fin.ofNat (b + 1) p.2 := .finOfNat (.const _) .var
  ⟨hσ, hΛ, hΦ.J, hΦ.V, hΦ.Jx, .lam (.const _) ((hx.weaken.weaken.pair .none).pair (level.weaken.pair .var).inr),
    (hx.weaken.pair .none).pair level, hΦ.area, hΦ.tag, hΦ.wordLit.comap (.litNode .var), hΦ.wordJ, hΦ.wordV,
    hΦ.wordJx⟩

/-- The staircase data of pass `n` are computable. -/
theorem uStair_stair {n : α → ℕ} (hi : PTime e i) (hc : PTime e c) (hn : PTime e n) :
    UStair e fun a => stair (Φ a) (lam a) (Λ a) (i a) (c a) (n a) :=
  have holder := (hi.pair (hc.pair (ptime_coloredOrNone (g := .stair) (fun _ _ => Owner.stair.inj) hn))).inl
  ⟨uFall_fallAt hΦ hσ hΛ holder, ptime_mainPart holder, ptime_stepCell .var,
    .of_finite (fun x : Sig.Cell b => ∃ n, x = stepCell n) .var⟩

variable {nK : ℕ} {nI : α → ℕ} {ids : ∀ a, Fin (nI a) → (codes b k (h a)).Label} {top : ∀ a, (Λ a).B = b + 1}
  {A B : ∀ a, Sys (world nK (i a) (ids a) (σ a))} {Sec Pb W₀ W₁ : α → Type} [∀ a, Coded (Sec a)] [∀ a, Coded (W₀ a)]
  [∀ a, Coded (W₁ a)] [∀ a, Fintype (Sec a)] [∀ a, DecidableEq (Sec a)] [∀ a, Fintype (Pb a)] [∀ a, Fintype (W₀ a)]
  [∀ a, Fintype (W₁ a)] [∀ a, Nonempty (J a)] {κ π E : α → ℕ} {v₀ : ∀ a, Sec a} {m : α → ℕ → ℕ}
  {inp : ∀ a, Sec a → ℕ}
  {T : ∀ a, ((sources (i a) (A a).me).cutLaw (Φ a) (lam a) (Λ a) (top a)).Terms}

/-- The associated setting is computable. Of the circuits it needs only the wires, the depth and the positions `Sec` of
the hidden bits. The hypothesis `law` is supplied by `USources.exists_terms` and `uSources_sig`. -/
theorem uSetting_setting (hh : PTime e fun a => 2 ^ h a) (hi : PTime e i) (hA : USys e A) (hB : USys e B)
    (law : UCutLaw e fun a => ((sources (i a) (A a).me).cutLaw (Φ a) (lam a) (Λ a) (top a)).withTerms (T a))
    (bounded : ∃ c, ∀ a, ∃ k', (setting (Φ a) (lam a) (Λ a) (top a) (A a) (B a) (T a) (Sec a) (Pb a) (W₀ a) (W₁ a)
      (κ a) (π a) (E a) (v₀ a) (m a) (inp a)).Bounded k' c)
    (words : PTime (ext e fun _ => ℕ) fun q => 2 ^ m q.1 q.2)
    (order : PTime (ext e fun a => Finset (Sec a)) fun q => BiasedNoise.Shift.listing q.2) (h₀ : Unif.Listed e W₀)
    (h₁ : Unif.Listed e W₁) (hE : PTime e E) (hv : PTime e v₀) (hinp : PTime e inp) :
    USetting e fun a => setting (Φ a) (lam a) (Λ a) (top a) (A a) (B a) (T a) (Sec a) (Pb a) (W₀ a) (W₁ a) (κ a) (π a)
      (E a) (v₀ a) (m a) (inp a) :=
  have code {I : Type} [Coded I] {g : I → Owner R (Ty b)} (inj : g.Injective) :
      PTime (ext e fun _ => I) fun q => mainCode (k := k) (h := h q.1) (.chain (i q.1) (A q.1).me (g q.2)) :=
    ptime_mainCode (hi.weaken.pair (hA.me.weaken.pair (ptime_coloredOrNone inj .var))).inl
  { A := hA
    B := hB
    law := law
    srcs := ptime_coloredOrNone (g := .cls) (fun _ _ => Owner.cls.inj) .var
    codes := code (g := .cls) fun _ _ => Owner.cls.inj
    renCodes := code (g := fun y : Fam R × ℕ × ℕ × Bool => .ren y.1 y.2.1 y.2.2.1 y.2.2.2) fun _ _ => by
      simp +contextual [Prod.ext_iff]
    shCodes := code (g := .sh) fun _ _ => Owner.sh.inj
    stairs := uStair_stair (hΦ.pull _ ptree_ext) (hσ.pull _ ptree_ext) (hΛ.pull _ ptree_ext) hi.weaken hA.me.weaken .var
    height := ⟨b, fun _ => rfl⟩
    bounds := ⟨fun p => (sN, wB, fun f => if eq : p.R = R then wD (eq ▸ f) else 0), fun _ => by simp⟩
    bounded := bounded
    chunks := listed_names_sig hh
    words := words
    order := order
    wires₀ := h₀
    wires₁ := h₁
    J := hΦ.J
    E := hE
    v₀ := hv
    inp := hinp }

end Pke.IndependentFactors.Time
