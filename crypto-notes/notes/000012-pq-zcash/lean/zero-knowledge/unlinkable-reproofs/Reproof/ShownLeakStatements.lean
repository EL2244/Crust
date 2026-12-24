import Reproof.InstanceTightness
/-! Leakage lower bounds.  J lists the shown leaves of all Q statements (|J| = Q N').
The hashes are part of what the adversary sees, so SD is the best advantage on average over h. -/
open Finset Classical
noncomputable section
namespace Reproofs.ReproofResults
open Reproofs Reproofs.Law Reproofs.ShownLeak
variable {O J A V : Type} (Z : Type) [AddCommGroup A] [AddCommGroup V] [Fintype J] [Finite A] [Fintype V]
  [Finite Z] [Nonempty Z] (S : ShownLeak.Shown O J A V) (μ : Bool → Law (O × (J → V)))

theorem shown_leak_hashes (h16 : 16 ≤ Nat.card Z) (hN : Fintype.card J * Nat.card Z ≤ Fintype.card V) :
    √(Fintype.card J * (Nat.card Z / Fintype.card V)) / 4
      ≤ SD (S.world Z (μ false) false) (S.world Z (μ true) true) := S.shown_leak_hashed μ h16 hN

theorem shown_leak_collision : 1 - (1 - (1 - (Nat.card Z : ℝ)⁻¹) ^ Fintype.card V) ^ Fintype.card J
      ≤ SD (S.world Z (μ false) false) (S.world Z (μ true) true) := S.shown_leak_cover μ

/-- draws that are a function of ℓ₁ bits have a support of at most 2^ℓ₁ points -/
theorem shown_leak_support_form : 1 - (μ true).w.support.card * (Nat.card Z : ℝ)⁻¹ ^ Fintype.card J
      ≤ SD (S.world Z (μ false) false) (S.world Z (μ true) true) := S.shown_leak_support μ

/-- subtrees of height below i₁ -/
theorem shown_leak_subtrees {D R Y : Type} [Finite Y] (P : Paths D O J R Y Z) (ν : Law R)
    (μ : Bool → Law D) {i₁ : ℕ} (hi : ∀ j, P.ht j < i₁) :
    1 - (μ true).w.support.card * (i₁ * (Nat.card Z : ℝ)⁻¹) ^ Fintype.card J
      ≤ SD (P.world ν (μ false) false) (P.world ν (μ true) true) := P.shown_leak_paths ν μ hi

/-- the first two bounds for the compiler: Q = |ι| distinct statements, N' = |J'| leaves p q j each,
constant H, every view good; hashes and records are shown; any law σ of the salts -/
theorem shown_leak_compiled {X W Ω Msg C P ι J' : Type} [Fintype ι] [Fintype J'] [Finite X]
    (I : IOP X W Ω Msg C J A) (K : Compiler X Msg C J A V Z P) (c₀ : ℕ → C)
    (hH : ∀ x T k m d so, K.H x T k m d so = c₀ m.length) (hG : ∀ x v, K.Good x v)
    (x : ι → X) (hx : Function.Injective x) (w : ι → Bool → W) (p : ι → J' → J)
    (hp : ∀ q, Function.Injective (p q)) (hr : ∀ j, I.rnd j < I.n)
    (f : ι → Bool → View Msg C → J' → A) (hne : ∀ q v j, f q false v j ≠ f q true v j)
    (hf : ∀ q b r j, (I.coins (x q) (w q b)).w r ≠ 0 →
      I.leaf (x q) (w q b) r (cs c₀ (I.rnd (p q j))) (p q j)
        = f q b (fed (I.msg (x q) (w q b) r) (cs c₀ I.n), cs c₀ I.n) j) (σ : Law (J → V)) :
    let N := Fintype.card ι * Fintype.card J'
    let sd := SD (shownAll I K σ x w false) (shownAll I K σ x w true)
    (16 ≤ Nat.card Z → N * Nat.card Z ≤ Fintype.card V →
      √((N : ℝ) * (Nat.card Z / Fintype.card V)) / 4 ≤ sd) ∧
    1 - (1 - (1 - (Nat.card Z : ℝ)⁻¹) ^ Fintype.card V) ^ N ≤ sd := by
  obtain ⟨O, S, μ, h⟩ := shown_leak_compiled_link I K c₀ hH hG x hx w p hp hr f hne hf σ
  simp only [← Fintype.card_prod]
  exact ⟨fun a b => (shown_leak_hashes Z S μ a b).trans h, (shown_leak_collision Z S μ).trans h⟩

/-- the five-move instance meets the first bound of shown_leak_compiled with N' = |L| + 1 - λ₀ when the t points are distinct -/
theorem instance_tight {F κ P ι : Type} [Field F] [Finite F] [Fintype κ] [Fintype ι] (S : Inst F κ)
    (hI : S.I.Nonempty) (hL : Disjoint S.I S.L)
    (K : Compiler _ S.Mes S.Chal S.L (Inst.Col F κ) V Z P) (c₀ : ℕ → S.Chal)
    (hc : Function.Injective (c₀ 2).2) (hH : ∀ x T k m d so, K.H x T k m d so = c₀ m.length)
    (hG : ∀ x v, K.Good x v) (x : ι → _) (hx : Function.Injective x) (w : ι → Bool → _)
    (hw : ∀ q b, S.Rel (x q) (w q b)) (hne : ∀ q, ∃ i, ∃ a ∈ S.I, w q false i a ≠ w q true i a) (σ) :
    let N := Fintype.card ι * (S.L.card + 1 - S.lam0)
    16 ≤ Nat.card Z → N * Nat.card Z ≤ Fintype.card V → √((N : ℝ) * (Nat.card Z / Fintype.card V)) / 4
      ≤ SD (shownAll S.iop K σ x w false) (shownAll S.iop K σ x w true) := by
  choose p f h1 h2 h3 using fun q => S.tight hI hL (c₀ 3) (c₀ 2) (c₀ 1) hc (hw q) (hne q)
  have := (shown_leak_compiled Z S.iop K c₀ hH hG x hx w p h1 (fun _ => Nat.succ_pos 2) f h2
    (fun q b r j hr => h3 q b r j (unifOn_supp (S.coins_ok _) hr)) σ).1
  rwa [Fintype.card_fin] at this
end Reproofs.ReproofResults
