import RandomizedEncodings.Garbling.Local
import Shared.Algebra.MvPolynomial.Functions

/-! # From a local encoding of labels to the encoding of the statements

A local encoding of the labels `α · f z i + β i` gives both the encoder and the simulator. The encoder takes `α = 1` and
`β = 0`. The simulator takes `α = 0`, the output as `β`, and any input. -/

noncomputable section

namespace RandomizedEncodings

open Complexity

variable {ℓ k s t : ℕ} {ι σ α : Type}

theorem DependsOnAtMost.mono {g : (ι → Bool) → α} (h : DependsOnAtMost s g) (hst : s ≤ t) : DependsOnAtMost t g :=
  let ⟨S, hS, h⟩ := h
  ⟨S, hS.trans hst, h⟩

theorem DependsOnAtMost.gate {f g : (ι → Bool) → α} (op : α → α → α) (hf : DependsOnAtMost s f)
    (hg : DependsOnAtMost t g) : DependsOnAtMost (s + t) fun x => op (f x) (g x) := by
  classical
  obtain ⟨S, hS, hf⟩ := hf
  obtain ⟨T, hT, hg⟩ := hg
  exact ⟨S ∪ T, (Finset.card_union_le S T).trans (by omega),
    fun _ _ h => congrArg₂ op (hf.mono (by simp) h) (hg.mono (by simp) h)⟩

/-- `f` has at most the given degree and depth, and reads at most the given number of bits. -/
structure IsSmall (f : (ι → Bool) → F2) (degree reads depth : ℕ) : Prop where
  degree : HasCubeDegreeLE f degree
  reads : DependsOnAtMost reads f
  depth : HasDepth (Set.range fun i x => F2.ofBool (x i)) depth f

namespace IsSmall

variable {f g : (ι → Bool) → F2} {a b c a' b' c' : ℕ}

theorem input (i : ι) : IsSmall (fun x => F2.ofBool (x i)) 1 1 0 :=
  ⟨hasCubeDegreeLE_bit i, ⟨{i}, by simp, fun _ _ h => congrArg _ (h i (by simp))⟩, .input ⟨i, rfl⟩⟩

theorem const (c : F2) : IsSmall (fun _ : ι → Bool => c) 1 1 0 :=
  ⟨HasDegreeLEIn.const c, ⟨∅, by simp, fun _ _ _ => rfl⟩, .const c⟩

theorem mono (h : IsSmall f a b c) (le : a ≤ a' ∧ b ≤ b' ∧ c ≤ c') : IsSmall f a' b' c' :=
  ⟨HasDegreeLEIn.mono h.degree le.1, h.reads.mono le.2.1, h.depth.mono le.2.2⟩

theorem add (hf : IsSmall f a b c) (hg : IsSmall g a' b' c') :
    IsSmall (fun x => f x + g x) (max a a') (b + b') (max c c' + 1) :=
  ⟨(HasDegreeLEIn.mono hf.degree (le_max_left _ _)).add (HasDegreeLEIn.mono hg.degree (le_max_right _ _)),
    hf.reads.gate _ hg.reads, (hf.depth.mono (le_max_left _ _)).add (hg.depth.mono (le_max_right _ _))⟩

theorem mul (hf : IsSmall f a b c) (hg : IsSmall g a' b' c') :
    IsSmall (fun x => f x * g x) (a + a') (b + b') (max c c' + 1) :=
  ⟨HasDegreeLEIn.mul hf.degree hg.degree, hf.reads.gate _ hg.reads,
    (hf.depth.mono (le_max_left _ _)).mul (hg.depth.mono (le_max_right _ _))⟩

end IsSmall

/-- A simple bit has degree 3, reads four bits and has depth 3, when bits or constants are put for its variables. -/
theorem IsSimple.isSmall {f : Str ℓ → (σ → F2) → F2} (h : IsSimple f) (z : (ι → Bool) → Str ℓ)
    (π : (ι → Bool) → σ → F2) (hz : ∀ i, IsSmall (fun x => F2.ofBool (z x i)) 1 1 0)
    (hπ : ∀ c, IsSmall (fun x => π x c) 1 1 0) : IsSmall (fun x => f (z x) (π x)) 3 4 3 := by
  have wire {w : (σ → F2) → F2} (hw : IsWire w) : IsSmall (fun x => w (π x)) 1 1 0 := by
    cases hw with
    | input hw => obtain ⟨c, rfl⟩ := hw; exact hπ c
    | const c => exact .const c
  cases h with
  | label i hα hβ => exact (((wire hα).mul (hz i)).add (wire hβ)).mono (by decide)
  | product ha hb hc he => exact (((wire ha).mul ((wire hb).mul (wire hc))).add (wire he)).mono (by decide)
  | sum ha hb hc => exact (((wire ha).add (wire hb)).add (wire hc)).mono (by decide)

theorem IsSimple.decomposable {f : Str ℓ → (σ → F2) → F2} (h : IsSimple f) : DependsOnAtMost 1 f := by
  cases h with
  | label i => exact ⟨{i}, by simp, fun z z' h => by simp only [h i (by simp)]⟩
  | _ => exact ⟨∅, by simp, fun _ _ _ => rfl⟩

theorem HasLocalEncoding.exists_randomizedEncoding {f : Str ℓ → Str k} {N D : ℕ}
    (h : HasLocalEncoding (fun z (x : Option (Fin k) → F2) => labels (outputBit f) (fun i => (x none, x (some i))) z)
      N D) :
    ∃ E : RandomizedEncoding ℓ k, E.IsPerfect f ∧ E.IsDecomposable ∧ E.HasDegree 3 ∧ E.HasLocality 4 ∧
      E.coins ≤ N ∧ E.length ≤ N ∧ MapInSizeDepth .binary E.encoder (N * 7) 3 ∧
      MapInSizeDepth .binary E.simulator (N * 7) 3 ∧ MapInSizeDepth .binary E.decoder N D := by
  obtain ⟨ρ, κ, _, _, g, decode, hρ, hκ, hdecode, simple, perfect⟩ := h
  have coin := Finite.equivFin ρ
  have result := (Finite.equivFin κ).symm
  let coins : Str (Nat.card ρ) ≃ (ρ → F2) := (coin.arrowCongr boolEquiv).symm
  let real : Option (Fin k) → F2 := fun i => i.elim 1 fun _ => 0
  let simulated (y : Str k) : Option (Fin k) → F2 := fun i => i.elim 0 fun i => F2.ofBool (y i)
  let E : RandomizedEncoding ℓ k :=
    { coins := Nat.card ρ
      length := Nat.card κ
      encoder x j := F2.toBool (g (fun i => x (.inl i)) (Sum.elim real (coins fun c => x (.inr c))) (result j))
      decoder w i := F2.toBool (decode (fun j => F2.ofBool (w (result.symm j))) i)
      simulator x j := F2.toBool
        (g (fun _ => false) (Sum.elim (simulated fun i => x (.inl i)) (coins fun c => x (.inr c))) (result j)) }
  have encoder (j) := (simple (result j)).isSmall (ι := Fin ℓ ⊕ Fin (Nat.card ρ)) (fun x i => x (.inl i))
    (fun x => Sum.elim real (coins fun c => x (.inr c))) (fun i => .input (Sum.inl i))
    (by rintro ((_ | _) | c); exacts [.const 1, .const 0, .input (Sum.inr (coin c))])
  have simulator (j) := (simple (result j)).isSmall (ι := Fin k ⊕ Fin (Nat.card ρ)) (fun _ _ => false)
    (fun x => Sum.elim (simulated fun i => x (.inl i)) (coins fun c => x (.inr c))) (fun _ => .const _)
    (by rintro ((_ | i) | c); exacts [.const 0, .input (Sum.inl i), .input (Sum.inr (coin c))])
  have size : Fintype.card (Fin (Nat.card κ)) * (2 ^ 3 - 1) ≤ N * 7 := by simpa using hκ
  refine ⟨E, ⟨fun z r => funext fun i => ?_, fun z => ?_⟩, fun j => ?_, fun j => ?_, fun j => ?_, hρ, hκ,
    (MapInSizeDepth.pi fun j => (encoder j).depth.inSizeDepth).mono size le_rfl,
    (MapInSizeDepth.pi fun j => (simulator j).depth.inSizeDepth).mono size le_rfl,
    MapInSizeDepth.rename hdecode result.symm⟩
  · have := congrArg (fun w => F2.toBool (w i)) (perfect.correct (z, real) (coins r))
    refine Eq.trans (by simp [E, RandomizedEncoding.encode]) (this.trans ?_)
    simp [labels, real, outputBit, F2.toBool]
  · refine (((perfect.rename_coins coins).hides (z, real) (fun _ => false, simulated (f z)) ?_).mono
      fun r r' e => funext fun j => congrArg F2.toBool (congrFun e (result j))).law_eq
    funext i
    simp [labels, real, simulated, outputBit, F2.ofBool]
  · obtain ⟨S, hS, h⟩ := (simple (result j)).decomposable
    exact ⟨S, hS, fun _ _ e => funext fun r => congrArg F2.toBool (congrFun (h e) (Sum.elim real (coins r)))⟩
  · exact HasDegreeLEIn.congr (encoder j).degree fun _ => (F2.ofBool_toBool _).symm
  · obtain ⟨S, hS, h⟩ := (encoder j).reads
    exact ⟨S, hS, fun _ _ e => congrArg F2.toBool (h e)⟩

end RandomizedEncodings
