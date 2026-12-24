import KRW.Formulas.Strings
import KRW.Formulas.Arithmetic

/-!
# Nondeterministic formulas

A predicate is certifiable in depth `O(log s)` exactly when it has nondeterministic circuits of size `poly(s)`. This form of
`NP/poly` is used throughout, because the rules for formulas apply to it.
-/

noncomputable section

namespace KRW

open Complexity

variable {α β ι : Type} [Bits α] [Bits β] {d d' b : ℝ} {p q : α → Prop}

/-- `p x` holds exactly if it has a witness that a formula of depth `d` accepts. -/
def Certifiable (d : ℝ) (p : α → Prop) : Prop :=
  ∃ (n : ℕ) (V : α × (Fin n → Bool) → Prop), Measure.depth.Decides d V ∧ ∀ x, p x ↔ ∃ w, V (x, w)

/-- Whatever is certifiable in depth `ℓ`, on at most `2^ℓ` bits, has a negation that is certifiable in depth `d`. -/
def Complementable (ℓ d : ℝ) : Prop :=
  ∀ (N : ℕ) (A : (Fin N → Bool) → Prop), lg N ≤ ℓ → Certifiable ℓ A → Certifiable d fun a => ¬ A a

theorem Measure.Decides.certifiable (h : Measure.depth.Decides d p) : Certifiable d p :=
  ⟨0, _, h.comp_proj fun x => x.1, by simp⟩

namespace Certifiable

theorem mono (h : Certifiable d p) (le : d ≤ d') : Certifiable d' p := let ⟨n, V, hV, e⟩ := h; ⟨n, V, hV.mono le, e⟩

theorem congr (h : Certifiable d p) (e : ∀ x, p x ↔ q x) : Certifiable d q := (funext fun x => propext (e x)) ▸ h

/-- The witness may be of any type that can be read from a string. -/
theorem of_witness [Readable β] {V : α × β → Prop} (h : Measure.depth.Decides d V) : Certifiable d fun x => ∃ w, V (x, w) :=
  ⟨len β, _, h.comp_proj fun x => (x.1, read x.2), fun x => ⟨fun ⟨w, h⟩ => ⟨write w, by simpa⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩⟩

theorem comp_proj {p : β → Prop} (hp : Certifiable d p) (φ : α → β) (h : IsProj φ := by fun_prop) :
    Certifiable d fun x => p (φ x) :=
  let ⟨n, _, hV, e⟩ := hp
  ⟨n, _, hV.comp_proj (fun x => (φ x.1, x.2)) ((h.comp IsProj.id.fst).prodMk IsProj.id.snd), fun _ => e _⟩

theorem guess [Readable β] {p : α × β → Prop} (h : Certifiable d p) : Certifiable d fun x => ∃ y, p (x, y) := by
  obtain ⟨n, V, hV, e⟩ := h
  exact (of_witness (hV.comp_proj fun x : α × β × (Fin n → Bool) => ((x.1, x.2.1), x.2.2))).congr (by simp [e])

theorem and (hp : Certifiable d p) (hq : Certifiable d q) : Certifiable (d + 1) fun x => p x ∧ q x := by
  obtain ⟨m, V, hV, eV⟩ := hp
  obtain ⟨n, W, hW, eW⟩ := hq
  exact (of_witness ((hV.comp_proj fun x : α × (Fin m → Bool) × (Fin n → Bool) => (x.1, x.2.1)).and
    (hW.comp_proj fun x => (x.1, x.2.2)))).congr (by simp [eV, eW])

theorem or (hp : Certifiable d p) (hq : Certifiable d q) : Certifiable (d + 1) fun x => p x ∨ q x := by
  obtain ⟨m, V, hV, eV⟩ := hp
  obtain ⟨n, W, hW, eW⟩ := hq
  exact (of_witness ((hV.comp_proj fun x : α × (Fin m → Bool) × (Fin n → Bool) => (x.1, x.2.1)).or
    (hW.comp_proj fun x => (x.1, x.2.2)))).congr (by simp [eV, eW, exists_or])

theorem all [Fintype ι] {p : ι → α → Prop} (hd : 0 ≤ d) (hι : lg (Fintype.card ι) ≤ b) (h : ∀ i, Certifiable d (p i)) :
    Certifiable (d + b + 1) fun x => ∀ i, p i x := by
  choose n V hV e using h
  refine (of_witness (Measure.Decides.all hd hι fun i =>
    (hV i).comp_proj fun x : α × ((Σ i, Fin (n i)) → Bool) => (x.1, fun j => x.2 ⟨i, j⟩))).congr fun x => ?_
  simp only [e, Classical.skolem]
  exact ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨w, h⟩ => ⟨fun v => w v.1 v.2, h⟩⟩

end Certifiable

theorem Complementable.mono {ℓ ℓ' : ℝ} (h : Complementable ℓ d) (hℓ : ℓ' ≤ ℓ) (hd : d ≤ d') : Complementable ℓ' d' :=
  fun N A hN hA => (h N A (hN.trans hℓ) (hA.mono hℓ)).mono hd

end KRW
