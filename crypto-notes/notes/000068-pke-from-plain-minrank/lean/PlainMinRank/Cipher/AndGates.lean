import PlainMinRank.Garbling.Parts

/-!
# Computing with few AND gates

A hinting circuit is a decryption circuit with the ciphertext wired in. This file builds such circuits: first with the
ciphertext as a further input, and then with it moved into the constant terms of the affine forms. The description of the
circuit is then an affine function of the ciphertext.
-/

noncomputable section
namespace PlainMinRank
open Complexity Cryptography

variable {Ω Ω' A A' V W : Type} [AddCommGroup A] [AddCommGroup A'] [AddCommGroup V] [AddCommGroup W]

/-- The function `f` can be computed from `σ` with at most `g` products of two bits, and any number of additions. -/
def Computes (g : ℕ) {A : Type} [AddCommGroup A] (σ : Ω → A) (f : Ω → V) : Prop :=
  match g with
  | 0 => AffineIn σ f
  | g + 1 => ∃ a b : Ω → F2, AffineIn σ a ∧ AffineIn σ b ∧ Computes g (fun ω => (σ ω, a ω * b ω)) f

namespace Computes
variable {g g' : ℕ} {σ : Ω → A} {f : Ω → V} {h : Ω → W}

/-- More may be known to begin with. -/
theorem given {σ' : Ω → A'} (hf : Computes g σ f) (hσ : AffineIn σ' σ := by affine) : Computes g σ' f := by
  induction g generalizing A A' with
  | zero => exact hσ.trans hf
  | succ g ih =>
    obtain ⟨a, b, ha, hb, hf⟩ := hf
    have both := AffineIn.refl fun ω => (σ' ω, a ω * b ω)
    exact ⟨a, b, hσ.trans ha, hσ.trans hb, ih hf ((both.fst.trans hσ).pair both.snd)⟩

theorem of_affine (hf : AffineIn σ f := by affine) : Computes g σ f := by
  induction g with
  | zero => exact hf
  | succ g ih => exact ⟨0, 0, .const 0, .const 0, ih.given (AffineIn.refl _).fst⟩

theorem comap (hf : Computes g σ f) (e : Ω' → Ω) : Computes g (fun ω => σ (e ω)) fun ω => f (e ω) := by
  induction g generalizing A with
  | zero => exact AffineIn.comap hf e
  | succ g ih =>
    obtain ⟨a, b, ha, hb, hf⟩ := hf
    exact ⟨_, _, ha.comap e, hb.comap e, ih hf⟩

/-- One computation after another. -/
theorem trans (hf : Computes g σ f) (hh : Computes g' (fun ω => (σ ω, f ω)) h) : Computes (g' + g) σ h := by
  induction g generalizing A with
  | zero => exact hh.given ((AffineIn.refl σ).pair hf)
  | succ g ih =>
    obtain ⟨a, b, ha, hb, hf⟩ := hf
    exact ⟨a, b, ha, hb, ih hf hh.given⟩

theorem mono (hf : Computes g σ f) (le : g ≤ g') : Computes g' σ f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' le
  exact hf.trans of_affine

theorem finish (hf : Computes g σ f) (hh : AffineIn (fun ω => (σ ω, f ω)) h := by affine) : Computes g σ h :=
  (hf.trans (g' := 0) hh).mono (by omega)

/-- Running a known computation on an affine function of what has been computed. -/
theorem apply {F : A' → V} (hF : Computes g (fun x : A' => x) F) (x : Ω → A') (hx : AffineIn σ x := by affine) :
    Computes g σ fun ω => F (x ω) := (hF.comap x).given hx

theorem pi {ι : Type} [Fintype ι] {f : Ω → ι → V} (hf : ∀ i, Computes g σ fun ω => f ω i) :
    Computes (Fintype.card ι * g) σ f := by
  classical
  suffices ∀ S : Finset ι, Computes (S.card * g) σ fun ω i => if i ∈ S then f ω i else 0 by simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact of_affine ((AffineIn.const 0).congr fun _ => rfl)
  | insert i S hi ih =>
    refine (ih.trans ((hf i).given.finish (.pi fun j => ?_))).mono (by rw [Finset.card_insert_of_notMem hi]; linarith)
    by_cases e : j = i
    · exact (AffineIn.refl _).snd.congr (by simp [e])
    · exact ((AffineIn.refl _).fst.snd.additive (fun x : ι → V => x j) fun _ _ => rfl).congr (by simp [e])

/-- Many products at once. -/
theorem products {ι : Type} [Fintype ι] (a b : Ω → ι → F2) (ha : ∀ i, AffineIn σ fun ω => a ω i := by affine)
    (hb : ∀ i, AffineIn σ fun ω => b ω i := by affine) : Computes (Fintype.card ι) σ fun ω i => a ω i * b ω i :=
  (pi (g := 1) fun i => ⟨_, _, ha i, hb i, (AffineIn.refl _).snd⟩).mono (by simp)

/-- Applying an affine map to what is known and what has been computed. -/
theorem map (hf : Computes g σ f) (φ : A × V → W) (hφ : Affine φ := by affine) : Computes g σ fun ω => φ (σ ω, f ω) :=
  hf.finish (hφ.comap _)

/-- A computation from `σ` makes sense on every value of the type of `σ`. -/
theorem exists_function (hf : Computes g σ f) : ∃ F : A → V, Computes g (fun x : A => x) F ∧ ∀ ω, F (σ ω) = f ω := by
  induction g generalizing A with
  | zero =>
    obtain ⟨ℓ, c, hf⟩ := hf
    exact ⟨fun x => ℓ x + c, of_affine, fun ω => (hf ω).symm⟩
  | succ g ih =>
    obtain ⟨a, b, ⟨ℓ, c, ha⟩, ⟨ℓ', c', hb⟩, hf⟩ := hf
    obtain ⟨F, hF, eq⟩ := ih hf
    exact ⟨fun x => F (x, (ℓ x + c) * (ℓ' x + c')), ⟨fun x => ℓ x + c, fun x => ℓ' x + c', by affine, by affine,
      hF.comap fun x => (x, (ℓ x + c) * (ℓ' x + c'))⟩, fun ω => by simp only [← ha, ← hb, eq]⟩

/-- The values of the gates, as a sequence. -/
theorem exists_gates (hf : Computes g σ f) : ∃ a b : ℕ → Ω → F2,
    (∀ v, AffineIn (fun ω => (σ ω, fun i : Fin v => a i ω * b i ω)) fun ω => (a v ω, b v ω)) ∧
      AffineIn (fun ω => (σ ω, fun i : Fin g => a i ω * b i ω)) f := by
  induction g generalizing A with
  | zero => exact ⟨0, 0, fun _ => .const (0, 0), (AffineIn.refl _).fst.trans hf⟩
  | succ g ih =>
    obtain ⟨a₀, b₀, ha, hb, hf⟩ := hf
    obtain ⟨a, b, gates, output⟩ := ih hf
    let shift (v : ℕ) (x : A × Str (v + 1)) : (A × F2) × Str v := ((x.1, x.2 0), fun i => x.2 i.succ)
    let a' : ℕ → Ω → F2 := fun | 0 => a₀ | v + 1 => a v
    let b' : ℕ → Ω → F2 := fun | 0 => b₀ | v + 1 => b v
    have known (v : ℕ) : AffineIn (fun ω => (σ ω, fun i : Fin (v + 1) => a' i ω * b' i ω))
        fun ω => ((σ ω, a₀ ω * b₀ ω), fun i : Fin v => a i ω * b i ω) :=
      (AffineIn.refl fun ω => (σ ω, fun i : Fin (v + 1) => a' i ω * b' i ω)).additive (shift v) fun _ _ => rfl
    refine ⟨a', b', fun v => ?_, (known g).trans output⟩
    cases v with
    | zero => exact (AffineIn.refl _).fst.trans (ha.pair hb)
    | succ v => exact (known v).trans (gates v)

end Computes

/-- In an affine function of a ciphertext, inputs and gates, the ciphertext contributes to the constant term. -/
theorem AffineIn.exists_form {M v : ℕ} {gates : A × Str M → Str v} {a : A × Str M → F2} (h : AffineIn (fun x => (x, gates x)) a) :
    ∃ φ : A → Form M v, Affine φ ∧ ∀ c u, (φ c).eval u (gates (c, u)) = a (c, u) := by
  obtain ⟨ℓ, c₀, h⟩ := h
  have coefficients {n : ℕ} (ℓ : Str n →+ F2) : ∃ a, ∀ x, a ⬝ᵥ x = ℓ x :=
    ((dotProductEquiv F2 _).surjective (ℓ.toZModLinearMap 2)).imp fun _ => LinearMap.congr_fun
  obtain ⟨a₁, h₁⟩ := coefficients ((ℓ.comp (.inl _ _)).comp (.inr _ _))
  obtain ⟨a₂, h₂⟩ := coefficients (ℓ.comp (.inr _ _))
  refine ⟨fun c => (ℓ ((c, 0), 0) + c₀, a₁, a₂), by affine, fun c u => ?_⟩
  rw [Form.eval, h₁, h₂, h, add_right_comm _ c₀, add_right_comm _ c₀]
  simp [← map_add]

/-- **Wiring in the ciphertext.** -/
theorem Computes.exists_circuit {M g k : ℕ} {f : A × Str M → F2 × (Fin M → Str k)} (hf : Computes g (fun x => x) f) :
    ∃ C : A → XorAndCircuit M g k, (Affine fun c => ((C c).gate, (C c).hidden, (C c).label)) ∧ ∀ c u,
      (C c).hidden.eval u ((C c).value u) = (f (c, u)).1 ∧
        ∀ i e, ((C c).label i e).eval u ((C c).value u) = (f (c, u)).2 i e := by
  obtain ⟨a, b, gates, output⟩ := hf.exists_gates
  choose left left_affine left_eq using fun v => (gates v).fst.exists_form
  choose right right_affine right_eq using fun v => (gates v).snd.exists_form
  obtain ⟨hidden, hidden_affine, hidden_eq⟩ := output.fst.exists_form
  choose label label_affine label_eq using fun i e => (output.additive (·.2 i e) fun _ _ => rfl).exists_form
  clear gates output
  let C (c : A) : XorAndCircuit M g k := ⟨fun v => (left v c, right v c), hidden c, fun i e => label i e c⟩
  refine ⟨C, by simp only [C]; affine, fun c u => ?_⟩
  have value : (C c).value u = fun v : Fin g => a v (c, u) * b v (c, u) := by
    funext ⟨v, hv⟩
    induction v using Nat.strong_induction_on with | _ v ih => ?_
    rw [XorAndCircuit.value]
    simp only [fun w : Fin v => ih w w.2]
    exact congrArg₂ _ (left_eq v c u) (right_eq v c u)
  rw [value]
  exact ⟨hidden_eq c u, fun i e => label_eq i e c u⟩

end PlainMinRank
