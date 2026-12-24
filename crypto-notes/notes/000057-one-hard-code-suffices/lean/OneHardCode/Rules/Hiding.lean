import OneHardCode.Rules.Pseudorandom

/-!
# Masking procedures

The paper's basic move is to publish strings that reveal nothing about an input, after which the input is a simple public function
of a short secret. `Hides ε R` says that this can be done so that the relation `R input published` always holds. The secret is
quantified inside `R`. Pads, one-time ciphers and generators with a public seed are all of this form.
-/

noncomputable section
namespace OneHardCode
open Complexity

variable {I J Ω P Q V : Type} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup V] [Finite V] {ε ε' : ℝ}

/-- For every input `i` one can publish a string `p` with `R i p`, and its distribution looks the same for all inputs. -/
def Hides (ε : ℝ) (R : I → P → Prop) : Prop :=
  ∃ dummy : Law P, ∀ i, ∃ μ : Law P, μ ∼[ε] dummy ∧ ∀ p ∈ μ.support, R i p

namespace Hides
variable {R : I → P → Prop}

theorem nonneg [Nonempty I] (h : Hides ε R) : 0 ≤ ε :=
  let ⟨_, h⟩ := h
  let ⟨_, h, _⟩ := h (Classical.arbitrary I)
  h.nonneg

theorem mono (h : Hides ε R) (le : ε ≤ ε') : Hides ε' R :=
  Exists.imp (fun _ h i => (h i).imp fun _ h => ⟨h.1.mono le, h.2⟩) h

/-- Nothing secret is published. -/
theorem const (p : P) (h : ∀ i, R i p) : Hides 0 R := ⟨.pure p, fun i => ⟨_, .refl _, by simpa using h i⟩⟩

/-- Run the procedure on an input that depends on the new input. -/
theorem comap {R' : J → P → Prop} (h : Hides ε R) (input : J → I) (H : ∀ j p, R (input j) p → R' j p) : Hides ε R' :=
  Exists.imp (fun _ h j => (h (input j)).imp fun _ h => ⟨h.1, fun p hp => H j p (h.2 p hp)⟩) h

theorem imp {R' : I → P → Prop} (h : Hides ε R) (H : ∀ i p, R i p → R' i p) : Hides ε R' := h.comap id H

/-- Apply a circuit to the published string. -/
theorem map_ands {R' : J → Q → Prop} {f : P → Q} {n : ℕ} (h : Hides ε R) (input : J → I) (hf : Ands f n)
    (H : ∀ j p, R (input j) p → R' j (f p)) : Hides ((n + 1) * ε) R' := by
  obtain ⟨ν, h⟩ := h
  refine ⟨ν.map f, fun j => ?_⟩
  obtain ⟨μ, near, holds⟩ := h (input j)
  exact ⟨μ.map f, near.map_ands hf, fun q hq => let ⟨p, hp, e⟩ := Law.mem_support_map.1 hq; e ▸ H j p (holds p hp)⟩

/-- Apply an affine map to the published string. -/
theorem map {R' : J → Q → Prop} (h : Hides ε R) (input : J → I) (f : P → Q) (H : ∀ j p, R (input j) p → R' j (f p))
    (hf : Affine f := by affine) : Hides ε R' := (h.map_ands input (.affine f hf) H).mono (by simp)

/-- The secret `j` of one procedure is the input of the next. -/
theorem seq {R : I → P → J → Prop} {R' : J → Q → Prop} (h : Hides ε fun i p => ∃ j, R i p j) (h' : Hides ε' R') :
    Hides (ε + ε') fun i (p : P × Q) => ∃ j, R i p.1 j ∧ R' j p.2 := by
  obtain ⟨ν, h⟩ := h
  obtain ⟨ν', h'⟩ := h'
  choose μ' near' holds' using h'
  refine ⟨ν.prod ν', fun i => ?_⟩
  obtain ⟨μ, near, holds⟩ := h i
  have : Nonempty J := let ⟨p, hp⟩ := μ.support_nonempty; ⟨(holds p hp).choose⟩
  choose! next holds using holds
  refine ⟨μ.bind fun p => (μ' (next p)).map fun q => (p, q), ?_, fun x hx => ?_⟩
  · exact ((Near.bind μ fun p _ => (near' (next p)).map fun q => (p, q)).trans
      (near.process' ν' fun p q => (p, q))).mono (add_comm _ _).le
  · obtain ⟨p, hp, hx⟩ := Law.mem_support_bind.1 hx
    obtain ⟨q, hq, rfl⟩ := Law.mem_support_map.1 hx
    exact ⟨next p, holds p hp, holds' _ q hq⟩

/-- Two procedures side by side. -/
theorem prod {R' : J → Q → Prop} (h : Hides ε R) (h' : Hides ε' R') :
    Hides (ε + ε') fun (i : I × J) (p : P × Q) => R i.1 p.1 ∧ R' i.2 p.2 :=
  (seq (R := fun (i : I × J) p j => R i.1 p ∧ j = i.2) (h.comap Prod.fst fun _ _ h => ⟨_, h, rfl⟩) h').imp
    fun _ _ ⟨_, ⟨h, e⟩, h'⟩ => ⟨h, e ▸ h'⟩

/-- Many procedures side by side. -/
theorem pi {ι : Type} [Fintype ι] {R : ι → I → P → Prop} (h : ∀ k, Hides ε (R k)) :
    Hides (Fintype.card ι * ε) fun (i : ι → I) (p : ι → P) => ∀ k, R k (i k) (p k) := by
  choose ν μ near holds using h
  exact ⟨.pi ν, fun i => ⟨.pi fun k => μ k (i k), .pi fun k => near k _,
    fun p hp k => holds k _ _ (Law.mem_support_pi.1 hp k)⟩⟩

/-- A uniform input is pseudorandom given the published string. -/
theorem exists_pseudorandom {R : V → P → Prop} (h : Hides ε R) :
    ∃ μ : Law (P × V), (∀ x ∈ μ.support, R x.2 x.1) ∧ Pseudorandom (2 * ε) μ Prod.fst Prod.snd := by
  obtain ⟨ν, h⟩ := h
  choose μ near holds using h
  refine ⟨(unif V).bind fun v => (μ v).map fun p => (p, v), fun x hx => ?_, ?_⟩
  · obtain ⟨v, -, hx⟩ := Law.mem_support_bind.1 hx
    obtain ⟨p, hp, rfl⟩ := Law.mem_support_map.1 hx
    exact holds v p hp
  · have h : ((unif V).bind fun v => (μ v).map fun p => (p, v)) ∼[ε] ν.prod (unif V) :=
      (Near.bind (unif V) fun v _ => (near v).map fun p => (p, v)).congr rfl (Law.bind_comm _ _ _)
    exact ((Pseudorandom.of_uniform (μ' := unif V) ν (fun p => p) (Y := Prod.snd) fun _ _ => rfl).of_near h).mono (by simp)

end Hides

/-- A pseudorandom element is a one-time pad. -/
theorem Pseudorandom.hides {μ : Law Ω} {σ : Ω → P} {Y : Ω → V} (h : Pseudorandom ε μ σ Y) :
    Hides ε fun (x : V) (p : P × V) => ∃ ω ∈ μ.support, p.1 = σ ω ∧ x = p.2 + Y ω := by
  refine ⟨μ.bind fun ω => law fun U : V => (σ ω, U), fun x => ⟨μ.map fun ω => (σ ω, x - Y ω), ?_, fun p hp => ?_⟩⟩
  · exact (h.replace fun ω U => (σ ω, x - U)).congr rfl (μ.bind_congr fun ω =>
      law_comp (law_bijective (Function.Involutive.bijective (f := (x - ·)) (sub_sub_cancel x))) fun U => (σ ω, U))
  · obtain ⟨ω, hω, rfl⟩ := Law.mem_support_map.1 hp
    exact ⟨ω, hω, rfl, (sub_add_cancel _ _).symm⟩

end OneHardCode
