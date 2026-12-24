import SecretSBoxes.Scheme.Format.Programs

/-! # A formula is a circuit of quadratic layers

Layer `e` holds the subformulas of multiplicative depth at most `e`. A bit is its own square, so it can be copied from one
layer to the next. -/

noncomputable section
namespace SecretSBoxes.Scheme
open Complexity Cryptography Submodule

variable {m s d w w' : ℕ} {V V' : ℕ → List (Str m → F2)} {f : Str m → F2}

/-- The terms that may be summed in a layer: inputs at first, and later products of two functions of the layer before. -/
def terms (V : ℕ → List (Str m → F2)) : ℕ → Set (Str m → F2)
  | 0 => inputs (Str m)
  | e + 1 => {f | ∃ a ∈ V e, ∃ b ∈ V e, f = a * b}

theorem terms_mono (h : ∀ e, V e ⊆ V' e) : ∀ e, terms V e ⊆ terms V' e
  | 0 => subset_rfl
  | e + 1 => fun _ ⟨a, ha, b, hb, eq⟩ => ⟨a, h e ha, b, h e hb, eq⟩

/-- The lists `V e` are the layers of a circuit of width `w`. -/
structure AreLayers (V : ℕ → List (Str m → F2)) (w : ℕ) : Prop where
  width : ∀ e, (V e).length ≤ w
  allowed : ∀ e, ∀ f ∈ V e, f ∈ span F2 (terms V e)

/-- In some circuit of width `w`, the function `f` is in every layer from `d` on. -/
def InLayers (f : Str m → F2) (w d : ℕ) : Prop := ∃ V, AreLayers V w ∧ ∀ e ≥ d, f ∈ V e

theorem AreLayers.append (h : AreLayers V w) (h' : AreLayers V' w') : AreLayers (fun e => V e ++ V' e) (w + w') where
  width e := List.length_append.trans_le (add_le_add (h.width e) (h'.width e))
  allowed e f hf := (List.mem_append.1 hf).elim
    (fun hf => span_mono (terms_mono (fun _ => List.subset_append_left ..) e) (h.allowed e f hf))
    fun hf => span_mono (terms_mono (fun _ => List.subset_append_right ..) e) (h'.allowed e f hf)

theorem AreLayers.insert (h : AreLayers V w) (hf : f ∈ span F2 (terms V d)) : InLayers f (w + 1) d := by
  let V' (e : ℕ) := if d ≤ e then f :: V e else V e
  have larger (e : ℕ) : span F2 (terms V e) ≤ span F2 (terms V' e) :=
    span_mono (terms_mono (fun e => by by_cases le : d ≤ e <;> simp [V', le]) e)
  have mem (e : ℕ) (le : d ≤ e) : f ∈ V' e := by simp [V', le]
  refine ⟨V', ⟨fun e => ?_, fun e g hg => ?_⟩, mem⟩
  · have := h.width e
    by_cases le : d ≤ e <;> simp only [V', le, ite_true, ite_false, List.length_cons] <;> omega
  obtain ⟨le, rfl⟩ | hg : d ≤ e ∧ g = f ∨ g ∈ V e := by by_cases le : d ≤ e <;> simpa [V', le] using hg
  · cases le with
    | refl => exact larger _ hf
    | step le => exact subset_span ⟨g, mem _ le, g, mem _ le, funext fun x => (F2.mul_self _).symm⟩
  · exact larger e (h.allowed e g hg)

theorem HasFormula.inLayers (hf : HasFormula f s d) : ∃ w < 2 * s, InLayers f w d := by
  induction hf with
  | input hf =>
    exact ⟨1, by omega, AreLayers.insert (V := fun _ => []) (d := 0) ⟨fun _ => le_rfl, fun _ _ => nofun⟩ (subset_span hf)⟩
  | add _ _ first second =>
    obtain ⟨w, _, V, hV, hf⟩ := first
    obtain ⟨w', _, V', hV', hg⟩ := second
    have both := hV.append hV'
    exact ⟨_, by omega, both.insert (add_mem (both.allowed _ _ (List.mem_append_left _ (hf _ le_rfl)))
      (both.allowed _ _ (List.mem_append_right _ (hg _ le_rfl))))⟩
  | mul _ _ first second =>
    obtain ⟨w, _, V, hV, hf⟩ := first
    obtain ⟨w', _, V', hV', hg⟩ := second
    exact ⟨_, by omega, (hV.append hV').insert (subset_span
      ⟨_, List.mem_append_left _ (hf _ le_rfl), _, List.mem_append_right _ (hg _ le_rfl), rfl⟩)⟩
  | mono _ _ deeper ih =>
    obtain ⟨w, _, V, hV, hf⟩ := ih
    exact ⟨w, by omega, V, hV, fun e he => hf e (deeper.trans he)⟩

/-! ## Reading off the coefficients -/

theorem exists_form_of_mem_span (h : f ∈ span F2 (inputs (Str m))) : ∃ c, ∀ x, f x = c ⬝ᵥ withOne x := by
  induction h using span_induction with
  | mem f hf => exact exists_form hf
  | zero => exact ⟨0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨c, hf⟩ := hf
    obtain ⟨c', hg⟩ := hg
    exact ⟨c + c', by simp [hf, hg]⟩
  | smul a f _ hf => exact hf.elim fun c hf => ⟨a • c, by simp [hf]⟩

/-- The quadratic polynomial with the coefficients `c`. -/
def quadratic (c : Fin (w + 1) → Str (w + 1)) (y : Str w) : F2 := ∑ a, withOne y a * c a ⬝ᵥ withOne y

theorem quadratic_eq (c : Fin (w + 1) → Str (w + 1)) (y : Str w) :
    quadratic c y = ThreeXors.sum (w + 1) fun a => ThreeXors.snoc (α := Fin 2) y 1 a * ThreeXors.affine (c a) y :=
  (xor_eq_sum ..).symm.trans (congrArg (ThreeXors.sum _) (funext fun a =>
    (congrArg₂ (fun p q : F2 => p * q) (congrFun (snoc_eq_withOne y) a) (affine_eq (c a) y)).symm))

theorem exists_quadratic {layer : Fin w → Str m → F2} {e : ℕ} (covers : ∀ g ∈ V e, ∃ i, layer i = g)
    (h : f ∈ span F2 (terms V (e + 1))) : ∃ c, ∀ x, f x = quadratic c (layer · x) := by
  induction h using span_induction with
  | mem f hf =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hf
    obtain ⟨i, rfl⟩ := covers a ha
    obtain ⟨j, rfl⟩ := covers b hb
    refine ⟨Pi.single i.castSucc (Pi.single j.castSucc 1), fun x => ?_⟩
    rw [quadratic, Fintype.sum_eq_single i.castSucc fun a ne => by simp [ne]]
    simp [withOne]
  | zero => exact ⟨0, by simp [quadratic]⟩
  | add f g _ _ hf hg =>
    obtain ⟨c, hf⟩ := hf
    obtain ⟨c', hg⟩ := hg
    exact ⟨c + c', by simp [hf, hg, quadratic, mul_add, Finset.sum_add_distrib]⟩
  | smul a f _ hf =>
    rcases F2.eq_zero_or_one a with rfl | rfl
    · exact ⟨0, by simp [quadratic]⟩
    · rwa [one_smul]

theorem InLayers.exists_level (h : InLayers f w' d) (wider : w' ≤ w) :
    ∃ base c o, ∀ x : Str m, f x = ThreeXors.level (m := m) (w := w) base c x d o := by
  obtain ⟨V, hV, hf⟩ := h
  let layer (e : ℕ) (i : Fin w) : Str m → F2 := if h : i < (V e).length then (V e)[i] else 0
  have covers (e : ℕ) (g) (hg : g ∈ V e) : ∃ i, layer e i = g := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    exact ⟨⟨i, by have := hV.width e; omega⟩, dite_eq_left hi⟩
  have allowed (e : ℕ) (i : Fin w) : layer e i ∈ span F2 (terms V e) := by
    dsimp only [layer]
    split_ifs
    exacts [hV.allowed e _ (List.getElem_mem _), zero_mem _]
  choose base hbase using fun i => exists_form_of_mem_span (allowed 0 i)
  choose c hc using fun e i => exists_quadratic (covers e) (allowed (e + 1) i)
  have same (x : Str m) (e : ℕ) : @Eq (Str w) (layer e · x) (ThreeXors.level (m := m) (w := w) base c x e) := by
    induction e with
    | zero => exact funext fun i => (hbase i x).trans (affine_eq ..).symm
    | succ e ih => exact funext fun i => ((hc e i x).trans (congrArg _ ih)).trans (quadratic_eq ..)
  obtain ⟨o, rfl⟩ := covers d f (hf d le_rfl)
  exact ⟨base, c, o, fun x => congrFun (same x d) o⟩

theorem HasFormula.exists_level (hf : HasFormula f s d) (size : 2 * s ≤ w) :
    ∃ base c o, ∀ x : Str m, f x = ThreeXors.level (m := m) (w := w) base c x d o :=
  let ⟨_, _, h⟩ := hf.inLayers
  h.exists_level (by omega)

end SecretSBoxes.Scheme
