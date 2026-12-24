import MaskedHiding.LeafTopQueryBounds
import MaskedHiding.InverseQueryTrueCoins
import MaskedHiding.EarlyTopPremises
/-! Long coins, and a top instance for the quantum theorems. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open MaskedHiding Reproofs Law

section long
variable {B Val Nn Sn St Wd Rc X P0 : Type} [LinearOrder Nn] [Fintype B]
  {W Ω Msg J A V Z : X → Type} [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)]
  [∀ x, Finite (A x)] [∀ x, Finite (Z x)] (R : ∀ x, W x → Prop)
  (I : (P0 → Val) → ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn] [Finite Val] [Nonempty Val]
  {m : X → ℝ} {e δ p : ℝ} {d T C T' C' N : ℕ}

/-- inverse queries on true coins -/
theorem sim_formats_long_sharp [LinearOrder (Pts P0 St Wd Sn Nn)] (hH : ∀ H0 x, (under R I H0 x).Hyp (m x))
    (e0 : 0 ≤ e) (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ δ)
    (hM : ∀ H0 x, Mass (under R I H0 x) (K H0 x) (I H0 x).s δ) (ps : Val → Prop)
    (hps : ∀ H0 x, (I H0 x).ps = ps) (hd : 0 < d)
    (𝒜 : QAdv B (Pts P0 St Wd Sn Nn ⊕ Val) (Val ⊕ Option (Pts P0 St Wd Sn Nn)) (Σ x, {w // R x w}) Rc Bool)
    (hN : 𝒜.Total d T' C' N) (hE : 𝒜.Early T C 0 0) {ψ : Vec B} (hψ : ‖ψ‖ = 1) (Ws : Wd → Prop)
    (hW : ∀ H0 x T d ms o, ms.length = (I H0 x).s + 1 → Ws ((K H0 x).ab T d ms o)) :
    let ξ : ℝ := Nat.card {x : St × Wd × Sn // Ws x.2.1} * (Nat.card Nn * (Nat.card Val : ℝ)⁻¹)
    let μ : ℝ := (Nat.card {y // ps y} : ℝ)⁻¹
    let ζ : ℝ := Nat.card (Pts P0 St Wd Sn Nn) * (Nat.card Val : ℝ)⁻¹
    |((unif _).E fun H => 𝒜.win (fun _ => ext H) (realO (under R I fun p => H (.inl p)) K H) () ψ)
      - (unif _).E fun H => 𝒜.win (rdI H) (simH R I K H) (fun _ => none) ψ| ≤ √(2 * (N * e))
      + 2 * (√(N * δ * (8 * d * (1 + ξ) * T + 4 * ξ * C)) + N * ((C + N) * δ))
      + (2 * √(d * (T' * (N * μ))) + C' * (N * μ) + N * (ζ + 2 * N * Nat.card Nn * μ)) := by
  have := fun x => Fintype.ofFinite (A x)
  have := Fintype.ofFinite Nn
  have := Fintype.ofFinite (St × Wd × Sn)
  have := Fintype.ofFinite (Pts P0 St Wd Sn Nn)
  simp only [Nat.card_eq_fintype_card (α := Nn),
    Nat.card_eq_fintype_card (α := Pts P0 St Wd Sn Nn)]
  exact zki_avg _ _ ps rfl fun H0 =>
    zki_fix (under R I H0) K 𝒜 (hH H0) e0 hn h0 H0 (hM H0) ps (hps H0) hd hN hE hψ Ws (hW H0) le_rfl rfl

end long

section
open Top
variable {s : Shape} {E K In : Type} [Field E] [Field K] [Algebra (ZMod 2) E] [Algebra E K]
  [Algebra (ZMod 2) K] [IsScalarTower (ZMod 2) E K] [Finite E] [Finite K] (P : Prog s E K In)
  {J V Z : Type} [AddCommGroup V] [Fintype J]
  (c : Top.Coins s E K In) (h1 : T1a P c) (h2 : Top.T2 c) (h3 : Top.T3 c)
    (h4 : Top.T4 c (Empty.elim : Empty → Pl s → E)) (e : Fin 4 ↪ s.Jn) (evJ : J → Pl s → E) (p0 : s.Lo)
    (X0 : ∀ j, evJ j (.inl p0) = 1) (pts : K → J → Prop) (u0 : In) (z1 : K) (hz : z1 ≠ 0 ∧ z1 ≠ 1)
    (τ : Law (V →+ (Ro s → E) × K)) (ϖ : Law V) (h : J → ((Ro s → E) × K) × V → Z)
include h4 X0 hz in
/-- the instance of top_fits with a tag on the step's call meets Hyp, MassTop and Sep together -/
theorem top_fits_sep (hR : P.Rd) {m : ℝ} (hk : Universal τ) (hs : ∀ s, ϖ.w s ≤ m) :
    let I := tailI P c e evJ pts h1 h2 h3 u0 z1 τ ϖ
    let H : Hsh _ K Unit K (Option (Fin 4 → K)) J _ V Z _ := ⟨h, (0 : K), fun _ _ ms _ => if ms.length = 3 then none else some fun i => ms.head?.elim 0 fun m => m.1.2 (e i), id⟩
    I.Hyp m ∧ MassTop I H ((Nat.card K : ℝ) ^ 4)⁻¹ (Nat.card K : ℝ)⁻¹ ∧ Sep I H (· = none) := by
  intro I H
  obtain ⟨⟨F⟩, wd, pk, a, b⟩ := top_fits P c h1 h2 h3 h4 e evJ p0 X0 pts u0 z1 hz τ ϖ h
  have k := (top_premises (p := (Nat.card K : ℝ)⁻¹) (Wd := Option (Fin 4 → K)) (Z := Z) (Rc := Rcd (TM s E K J) K Unit J ((Ro s → E) × K) V Z) P F hR hk hs).2 (show 2 < 4 by omega)
    (fun i (hi : i < 4) j (hj : j < 4) q => by
      have := congrArg Fin.val q
      simp only [tailI, Fin.ofNat] at this; omega) (fun _ _ => rfl)
  refine ⟨k.1, k.2 H 1 e rfl ⟨fun m => some (wd m), pk.trans ⟨some, Option.some_injective _⟩, fun T d m ms o l => ?_, fun cs p l => ?_⟩ (fun _ _ _ => trivial) fun st => ?_, fun T d ms o => ⟨fun l => if_pos l, fun l => by simp [H, show ms.length = 2 from l]⟩⟩
  · simp only [H, List.length_cons, l]; exact congrArg some (a T d m ms o l)
  · obtain ⟨x, g, y⟩ := b cs p l
    exact ⟨x, g, fun u x => ⟨congrArg some (y u x).1, (y u x).2⟩⟩
  · have := w_map (unif K) (fun d => d) st
    rw [map_id', w_unif] at this
    simpa [I, tailI] using this.ge
end
end MaskedHiding.HidingStatements
