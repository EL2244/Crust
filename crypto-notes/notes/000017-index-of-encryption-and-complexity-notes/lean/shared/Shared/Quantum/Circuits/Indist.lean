import Shared.Quantum.Circuits.Attackers

/-! # Indistinguishability and unpredictability against quantum circuits -/

noncomputable section
namespace Shared.Quantum
open Complexity Cryptography
variable {G G' : Set QGate} {advice : Advice} {X Y Ω : Type} [Bits X] [Bits Y] {s s' t : ℕ} {ε δ : ℝ} {μ ν ρ : Law X}

theorem qIndist_iff : QIndist G advice s ε μ ν ↔ ∀ D : X → Law F2, HasQCirc G advice D s →
    |(μ.ex fun x => (D x).pr (· = 1)) - ν.ex fun x => (D x).pr (· = 1)| ≤ ε := Iff.rfl

theorem _root_.Close.qIndist (h : Close ε μ ν) : QIndist G advice s ε μ ν := fun D _ => h.bind_left D _

namespace QIndist

protected theorem refl (μ : Law X) : QIndist G advice s 0 μ μ := fun _ _ => by simp [advantage]

protected theorem symm (h : QIndist G advice s ε μ ν) : QIndist G advice s ε ν μ :=
  fun D hD => (abs_sub_comm _ _).trans_le (h D hD)

protected theorem trans (h : QIndist G advice s ε μ ν) (h' : QIndist G advice s δ ν ρ) : QIndist G advice s (ε + δ) μ ρ :=
  fun D hD => (abs_sub_le _ _ _).trans (add_le_add (h D hD) (h' D hD))

theorem mono (h : QIndist G advice s ε μ ν) (hs : s' ≤ s) (he : ε ≤ δ) : QIndist G advice s' δ μ ν :=
  fun D hD => (h D (hD.mono hs)).trans he

theorem of_subset (h : QIndist G' advice s ε μ ν) (sub : G ⊆ G') : QIndist G advice s ε μ ν := fun D hD => h D (hD.of_subset sub)

theorem to_classical (h : QIndist G advice s ε μ ν) : QIndist G .classical s ε μ ν := fun D hD => h D hD.of_classical

/-- The hybrid argument. -/
theorem chain {H : ℕ → Law X} : ∀ {n : ℕ}, (∀ i < n, QIndist G advice s ε (H i) (H (i + 1))) →
    QIndist G advice s (n * ε) (H 0) (H n)
  | 0, _ => (QIndist.refl _).mono le_rfl (by simp)
  | n + 1, h => ((chain fun i hi => h i (Nat.lt_succ_of_lt hi)).trans (h n n.lt_succ_self)).mono le_rfl
      (le_of_eq (by push_cast; ring))

/-- Mixtures of indistinguishable pairs are indistinguishable. -/
protected theorem bind (ω : Law Ω) {f g : Ω → Law X} (h : ∀ a, QIndist G advice s ε (f a) (g a)) :
    QIndist G advice s ε (ω.bind f) (ω.bind g) := fun D hD => ω.abs_ex_sub_le_const fun a => h a D hD

/-- Dropping or reordering bits costs nothing. -/
theorem select (h : QIndist G advice s ε μ ν) (p : X → Y) (sel : Idx Y → Idx X) (inj : sel.Injective)
    (hp : ∀ x i, bit i (p x) = bit (sel i) x) : QIndist G advice s ε (μ.map p) (ν.map p) :=
  fun _ hD => h _ (hD.restrict p sel inj hp)

variable (hG : toffoliHadamard ⊆ G)
include hG

/-- A quantum reduction. -/
theorem process (h : QIndist G advice s ε μ ν) {f : X → Law Y} (hf : HasQCirc G advice f t) (hs : s' + t + 2 * len Y ≤ s) :
    QIndist G advice s' ε (μ.bind f) (ν.bind f) := fun _ hD => h _ ((hf.bind hG hD).mono (by omega))

/-- A classical reduction. -/
protected theorem map (h : QIndist G advice s ε μ ν) {f : X → Y} (hf : HasCirc f t) (hs : s' + 9 * t + 4 * len Y ≤ s) :
    QIndist G advice s' ε (μ.map f) (ν.map f) := fun _ hD => h _ ((hD.comp hG hf).mono hs)

/-- Security against quantum circuits includes security against Boolean circuits. -/
theorem indist (h : QIndist G advice s ε μ ν) (hs : 9 * s' + 2 ≤ s) : Indist s' ε μ ν :=
  fun _ hD => h _ ((hD.hasQCirc hG).mono (by rwa [len_F2]))

end QIndist

namespace QUnpredictable
variable {μ : Law (X × Y)}

theorem mono (h : QUnpredictable G advice μ s ε) (hs : s' ≤ s) (he : ε ≤ δ) : QUnpredictable G advice μ s' δ :=
  fun A hA => (h A (hA.mono hs)).trans he

/-- The bound for an attacker whose output is an element, and not just a string. -/
theorem success_le (h : QUnpredictable G advice μ s ε) {A : X → Law Y} (hA : HasQCirc G advice A s) :
    (μ.ex fun p => (A p.1).pr (· = p.2)) ≤ ε := by
  refine (μ.ex_mono fun p => ?_).trans
    (h _ (hA.select bits (fun j => j.1) (by rintro ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩ (rfl : i = j); rfl) fun _ _ => rfl))
  rw [Law.pr_map]
  exact Law.pr_mono _ fun y e j => congrArg (bit j) e

theorem unpredictable (hG : toffoliHadamard ⊆ G) (h : QUnpredictable G advice μ s ε) (hs : 9 * s' + 2 * len Y ≤ s) :
    Unpredictable μ s' ε := fun _ hA => h.success_le ((hA.hasQCirc hG).mono hs)

end QUnpredictable

end Shared.Quantum
