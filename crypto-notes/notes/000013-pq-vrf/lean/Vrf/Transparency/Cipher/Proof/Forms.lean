import Vrf.Transparency.Cipher.Statement.Forms
import Vrf.Transparency.Cipher.Proof.Numbered
import Vrf.Transparency.Quantum.Proof.Histories
import Vrf.Transparency.Quantum.Proof.Bound
import Vrf.Transparency.Quantum.Proof.Cipher
import Vrf.Transparency.Main.AesSystem
import Vrf.Transparency.Main.Hiding
import Vrf.Math.SteadyTabled
/-! The four claims on the directories, from the claims on each form. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Fintype Vrf.Nizk Vrf.Vole Vrf.Core Vrf.Qrom Vrf.Math Vrf.Core.Proof Transparency.Lists Nets

theorem answers_of {Z : Type} {V : Z → Type} (E : Env Z V) (z : Z) : Nonempty (V z) :=
  let ⟨s, _⟩ := E.start.support_nonempty; let ⟨r, _⟩ := (E.answer z s).support_nonempty; ⟨r.1⟩
section
variable (h₁ : Digests) (h₂ : Running) (h₃ : CipherTrees) (h₄ : CoveredAt)
include h₁ h₂ h₃ h₄
theorem good (dm g cap c b : ℕ) (cov : Covered (covering (padded dm g cap c 1) b)) (hb : 256 ≤ b) (hc : cap ≤ 128) {Key Pub U Y S I : Type} [Fintype I]
    {C : Keys (covering (padded dm g cap c 1) b).G.K Key Pub U Y} {rel : S → Key × Key → Prop} {J : I → Job C rel} (e) (r : ℕ)
    (hJ : ∀ i, Finite (J i).A.St ∧ (J i).z.steps.length ≤ r) (φ : Form _ J) :
    Sound (φ.suite e r).Γ (φ.suite e r).E₀ (φ.suite e r).sound ∧
    Hides (φ.suite e r).Γ (φ.suite e r).T (φ.suite e r).E₀ (φ.suite e r).keep (φ.suite e r).hide ∧
    (∀ s π, NoDraw ((φ.suite e r).Γ.verify s π)) ∧ Core.Whole (φ.suite e r).E₀ := by
  have v := ((h₄ c 1 b hb).2.2 dm g cap r).1
  cases φ with
  | digests =>
    obtain ⟨x, y, z⟩ := h₁ _ _ _ _ _ _ _ C e rel J r cov hJ
    rw [v] at x
    exact ⟨x, y false, z.plain, whole_random _⟩
  | running w =>
    obtain ⟨x, y, z⟩ := h₂ _ _ _ _ _ _ _ C e rel J w r cov hJ
    rw [v] at x
    exact ⟨x, y false, z.plain, whole_random _⟩
  | trees K a salt short =>
    obtain ⟨x, y, z⟩ := h₃ _ K _ _ _ _ _ _ C e rel J a r 256 cov salt le_rfl hc (by norm_num) fun i => ⟨short i, (hJ i).2⟩
    rw [v] at x y
    exact ⟨x, y, z.plain, Core.Proof.whole_beside (whole_table _ _) (whole_random _)⟩
  | numbered K a salt short =>
    obtain ⟨x, y, z⟩ := (numberedTrees _ K _ _ _ _ _ _ C e rel J).2 a r 256 cov salt le_rfl hc (by norm_num) fun i => ⟨short i, (hJ i).2⟩
    rw [v] at x y
    exact ⟨x, y false, z.plain, Core.Proof.whole_beside (whole_table _ _) (whole_random _)⟩
end
section
variable {G₀ X U Y Key Pub : Type} {R₀ : G₀ → Type} (L : Labelling R₀ U Y Key Pub) (Ψ : Suite L.rel)
theorem Suite.audits (s : Sound Ψ.Γ Ψ.E₀ Ψ.sound) (p : ∀ s π, NoDraw (Ψ.Γ.verify s π)) (w : Core.Whole Ψ.E₀)
    (inj : ∀ k p, (L.label k p).Injective) (d₀ : Says U Y Pub × Ψ.P) : Ψ.Audits L := fun q d h =>
  ⟨fun G Pk D N R E pub T B hE c =>
    (((audit _ G _ _ _ _ Pk D N _ _ _ _ R _ L pub T Ψ.Γ d₀ p).2 E Ψ.E₀ _ q d h hE w s).1 B c).trans_eq (add_assoc ..).symm,
  fun G Pk D N R E pub T B hE a c =>
    (((audit _ G _ _ _ _ Pk D N _ _ _ _ R _ L pub T Ψ.Γ d₀ p).2 E Ψ.E₀ _ q d h hE w s).2 inj a B c).trans_eq (add_assoc ..).symm⟩
theorem Suite.private [Nonempty U] [Countable U] [Nonempty Y] [Nonempty Pub] (s : Hides Ψ.Γ Ψ.T Ψ.E₀ Ψ.keep Ψ.hide) (w : Core.Whole Ψ.E₀)
    {E : Env G₀ R₀} (hE : Core.Whole E) (νX : X → PMF U) : Ψ.Private L E νX (fresh L (world E νX Ψ.E₀)) := fun N _ q d h n cut A hc hq hn =>
  have := answers_of E; have := answers_of Ψ.E₀
  privacyBound _ _ _ _ _ _ _ _ _ _ _ N L Ψ.Γ Ψ.T Ψ.keep cut E νX Ψ.E₀ _ q d h n A hc s (steady_of_tabled (whole_tabled hE _))
    (steady_of_tabled (whole_tabled (Core.Proof.whole_beside (Core.Proof.whole_beside hE (whole_random _)) w) _)) hq hn
end
theorem proofs {F : Whole} (c : Fin F.z.counters) {Key Pub U Y S I : Type} [Fintype I] (i : I) {C : Keys F.G.K Key Pub U Y}
    {rel : S → Key × Key → Prop} {J : I → Job C rel} (e) (r : ℕ) (φ : Form F J) : Nonempty (φ.suite e r).P := by
  cases φ with
  | digests => exact ⟨⟨some i, Classical.arbitrary F.z.Sent, 0, 0, [], default, (), 0, fun _ => 0, fun _ _ => 0, 0, 0, c⟩⟩
  | running w => exact ⟨⟨some i, Classical.arbitrary F.z.Sent, 0, 0, [], default, (), 0, fun _ => 0, fun _ _ => 0, 0, 0, c⟩⟩
  | trees K a => exact let ⟨x⟩ := ((a i).part e).ne; ⟨⟨i, x.2⟩⟩
  | numbered K a => exact let ⟨x⟩ := ((a i).part e).ne; ⟨0, ⟨i, x.2⟩⟩
instance {S F : Type} [Field F] [Finite S] [Finite F] : Finite (Alternating.Pub S F) :=
  .of_injective (fun p => (p.odd, p.seed, p.c, p.h, p.α, p.β)) fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h => by simpa using h
instance {S B : Type} [Finite S] [Finite B] : Finite (Block.Pub S B) :=
  .of_injective (fun p => (p.seed, p.c₀, p.c₁, p.β)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simpa using h
instance {F : Type} [Finite F] : Finite (Anchored.AnchorRow F) :=
  .of_injective (fun p => (p.y, p.t, p.c, p.h₀, p.h₁, p.h₂)) fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h => by simpa using h
instance {F Sh : Type} [Finite F] [Finite Sh] : Finite (Anchored.CarryRow F Sh) :=
  .of_injective (fun p => (p.label, p.t, p.c, p.e, p.D, p.h, p.m₀, p.m₁, p.share, p.gives, p.takes, p.record))
    fun ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ h => by simpa using h
section
variable (h₁ : Digests) (h₂ : Running) (h₃ : CipherTrees) (h₄ : CoveredAt)
include h₁ h₂ h₃ h₄
theorem asconForms_of : AsconForms := by
  intro X S _ _ long c b ν D o e φ hb hc L Ψ
  obtain ⟨s, h, p, w⟩ := good h₁ h₂ h₃ h₄ 8 9 106 c b (h₄ c 1 b hb).1 hb (by norm_num) e (25 * ν + 608) (fun i => ⟨by
    rcases i with _ | n
    · exact inferInstanceAs (Finite (Subtype _))
    · exact inferInstanceAs (Finite (_ × _)), (asconRounds _ S long ν 0 D o num).1 i⟩) φ
  have : Nonempty (Alternating.Pub S F320) := ⟨⟨true, Classical.arbitrary _, 0, 0, 1, 0⟩⟩
  exact ⟨Ψ.audits L s p w (Agreement.one_to_one.1 _ _ _ _) (.direct this.some [], (proofs ⟨0, hc⟩ none e _ φ).some),
    Ψ.private L h w (whole_random _) _⟩
theorem aesForms_of : AesForms := by
  intro X S _ _ P H c b ν D o e φ hb hc hH L Ψ
  obtain ⟨s, h, p, w⟩ := good h₁ h₂ h₃ h₄ 14 10 109 c b (h₄ c 1 b hb).2.1 hb (by norm_num) e (41 * ν + 648) (fun i => ⟨by
    rcases i with _ | n
    · exact inferInstanceAs (Finite (Subtype _))
    · exact inferInstanceAs (Finite (_ × _)), aesRounds _ S P ν D o i⟩) φ
  have : Nonempty (Block.Pub S Block) := ⟨⟨Classical.arbitrary _, 0, 0, 0⟩⟩
  refine ⟨Ψ.audits L s p w (Agreement.one_to_one.2 _ _ _ _ _ _) (.direct this.some [], (proofs ⟨0, hc⟩ none e _ φ).some), ?_⟩
  have := answers_of Ψ.E₀
  convert Ψ.private L h w hH (fun x => .pure (P.pad x)) using 1
  funext j D
  exact ((blockLink X _ _ S Block Ψ.V aesPerm P H Ψ.E₀ j).2 D).1.symm
theorem anchored_good {S : Type} [Fintype S] [Nonempty S] (long c b ν ν' D o o' e) (hb : 256 ≤ b)
    (φ : Form (asconSet c b) (anchoredJobs _ S long (ν := ν) (ν' := ν') o o' D)) : let Ψ := φ.suite e (39 * max ν ν' + 1110)
    Sound Ψ.Γ Ψ.E₀ Ψ.sound ∧ Hides Ψ.Γ Ψ.T Ψ.E₀ Ψ.keep Ψ.hide ∧ (∀ s π, NoDraw (Ψ.Γ.verify s π)) ∧ Core.Whole Ψ.E₀ :=
  good h₁ h₂ h₃ h₄ 8 9 106 c b (h₄ c 1 b hb).1 hb (by norm_num) e _ (fun i => ⟨by
    rcases i with n | _ | _ <;> exact inferInstanceAs (Finite (_ × _)), (asconRounds _ S long ν ν' D o o').2 i⟩) φ
theorem historyForms_of : HistoryForms := by
  intro X S C Sd A G N _ _ _ _ R E long c b ν ν' D n links q d h q' d' h' εs o o' e H T φ hb hc hE Ψ γ W B ap h0 hs cq cq'
  obtain ⟨s, -, p, w⟩ := anchored_good h₁ h₂ h₃ h₄ long c b ν ν' D o o' e hb φ
  have := ((theorem3 X _ S F320 _ C Sd A _ _ _ G N _ R γ H T Ψ.Γ
    (.direct ⟨true, Classical.arbitrary _, 0, 0, 1, 0⟩ [], (proofs ⟨0, hc⟩ (.inr true) e _ φ).some) E Ψ.E₀ εs n links q' d' h'
    setting p hE w h0 hs).2 ap B (by convert cq' using 2 with x; rcases x with (_ | _) | _ <;> rfl)).2 _ q d h s cq
  linarith
theorem hiddenForms_of (four : HiddenBound) : HiddenForms := by
  intro X S C Sd _ _ _ _ _ long N _ c b ν ν' D a u l s q d h first o o' e dig le cutA cut hidden φ hb Ψ γ L W A M B h1 h2 h3 h4 h5 h6
  obtain ⟨-, hid, -, w⟩ := anchored_good h₁ h₂ h₃ h₄ long c b ν ν' D o o' e hb φ
  have := answers_of Ψ.E₀
  have := four X _ S F320 _ C Sd _ _ _ Ψ.V N γ Ψ.Γ Ψ.T Ψ.keep dig le cutA cut first hidden Ψ.E₀ _ a u l s q d h A setting (cut_unif long)
    h1 h2 h3 h4 hid w h5 h6
  rwa [F320.card, Nat.cast_pow, Nat.cast_ofNat] at this
end
end Vrf.Transparency.Post
