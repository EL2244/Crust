import ThreeXors.IndependentFactors.QuadraticGenerator.TemplateOfCodes
import ThreeXors.IndependentFactors.RunningTime.NamesOfFixedLength
import ThreeXors.IndependentFactors.RunningTime.TargetsOfCodes

/-! # Computing the template and the names of the generator

The template (Definition 21.26) and the labels of the factors (Table 2) are computable in polynomial time. So are the
injective maps in Construction 21.28, which are built here from words for a few basic index sets (`UFrame`). Such words
can be chosen in polynomial time if those sets are small and the number of regions is a large enough constant
(`exists_uframe`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors.Quad

open Pke.Keys Unif

noncomputable instance : Coded Use := .ofFinite Use
noncomputable instance (b : ℕ) (Cl : Type) [Fintype Cl] : Coded (Letters b Cl) := .ofFinite _
noncomputable instance (C : Codes) [C.IsCoded] (b : ℕ) : (template C b).IsCoded where
  region := inferInstanceAs (Coded (Use × Option (Fin 3) ⊕ Fin (b + 1) × Fin 4))
  area := inferInstanceAs (Coded C.Area)
  chunk := inferInstanceAs (Coded C.Chunk)
  plain := inferInstanceAs (Coded (Fin (b + 1)))
  part := inferInstanceAs (Coded Use)
  cell := inferInstanceAs (Coded (Option (Fin 3)))

end Pke.IndependentFactors.Quad

namespace Pke.IndependentFactors.Time

open Pke.Keys Unif Quad

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Nd J V Jx ι : α → Type} {C : α → Codes} {b : ℕ}
  [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)] [∀ a, Coded (J a)] [∀ a, Coded (V a)] [∀ a, Coded (Jx a)]
  [∀ a, Coded (ι a)] [∀ a, Fintype (J a)] [∀ a, Fintype (V a)] [∀ a, Fintype (Jx a)]

/-- The sources of the template can be listed. -/
theorem ucodes_template (h : UCodes e C) (b : ℕ) : UCodes e fun a => template (C a) b :=
  ⟨.const _, h.area, h.chunk, .const _, .const _, .const _⟩

/-- Each of the six codes of the template is computable. -/
@[ptime] theorem ptime_quadCode {u : α → Use} (hu : PTime e u) : PTime e fun a => Quad.code (C a) b (u a) :=
  ptime_code hu (fun o => .const o) fun o => (hu.pair (.const o)).inl

/-- The naming data of the generator are computable in polynomial time: lists of the basic index sets and words for
their elements. The number of regions is bounded by a constant. -/
structure UFrame (e : α → Unif.Tree) (Φ : ∀ a, Quad.Frame (Nd a) (J a) (V a) (Jx a) (C a) b) : Prop where
  codes : UCodes e C
  /-- The number of regions is bounded. -/
  few : ∃ K, ∀ a, (Φ a).k ≤ K
  J : Unif.Listed e J
  V : Unif.Listed e V
  Jx : Unif.Listed e Jx
  /-- The length of the bit string of a wire. -/
  M : PTime e fun a => (Φ a).M
  area : PTime e fun a => ⇑(Φ a).area
  area₀ : PTime e fun a => (Φ a).area₀
  tag : PTime e fun a => ⇑(Φ a).tag
  wordLit : UNaming e fun a => (Φ a).wordLit
  wordJ : UNaming e fun a => (Φ a).wordJ
  wordV : UNaming e fun a => (Φ a).wordV
  wordJx : UNaming e fun a => (Φ a).wordJx
  /-- The translations from words to bit strings and back. -/
  bits : PTime e fun a => ⇑(Φ a).bits
  wordBits : UNaming e fun a => (Φ a).wordBits

namespace UFrame
variable {Φ : ∀ a, Quad.Frame (Nd a) (J a) (V a) (Jx a) (C a) b} (h : UFrame e Φ)
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UFrame e' fun a => Φ (φ a) :=
  ⟨h.codes.pull φ hφ, h.few.imp fun _ le a => le (φ a), h.J.pull φ hφ, h.V.pull φ hφ, h.Jx.pull φ hφ, h.M.pull φ hφ,
    h.area.pull φ hφ, h.area₀.pull φ hφ, h.tag.pull φ hφ, h.wordLit.pull φ hφ, h.wordJ.pull φ hφ, h.wordV.pull φ hφ,
    h.wordJx.pull φ hφ, h.bits.pull φ hφ, h.wordBits.pull φ hφ⟩

attribute [ptime] M area area₀ tag wordLit wordJ wordV wordJx bits wordBits

/-- The length of the basic words. -/
@[ptime] theorem m : PTime e fun a => (Φ a).m := h.wordJ.len

/-- The length of the word for a bit string. -/
@[ptime] theorem m' : PTime e fun a => (Φ a).m' := h.wordBits.len

/-- The length of the name of a component. -/
@[ptime] theorem len : PTime e fun a => (Φ a).len := by
  unfold Quad.Frame.len
  ptime

/-- There are polynomially many names of components, because their length is bounded. -/
theorem pbound_names : PBound e fun a => Fintype.card (C a).Chunk ^ (Φ a).len :=
  let ⟨K, le⟩ := h.few
  ((PTime.fintypeCard h.codes.chunk).pbound.pow K).of_le fun a =>
    Nat.pow_le_pow_right (Fintype.card_pos_iff.2 ⟨(Φ a).tag true⟩) ((Φ a).len_le.trans (le a))
theorem names : Unif.Listed e fun a => Fin (Φ a).len → (C a).Chunk :=
  .pi (.fin h.len) (h.codes.chunk.pull _ ptree_ext) (by simpa using h.pbound_names)

/-- The labels of Table 2, one for each factor of the generator. -/
theorem label : PTime e fun a => (Φ a).label := by
  obtain ⟨_, _, _, _, _, _⟩ := ucodes_template h.codes b
  refine .pi_const fun t => .pi_const fun s => ?_
  unfold Quad.Frame.label Quad.label
  ptime
  exacts [.of_finite fun c : Fin (b + 1) × Fin 4 => stageSign t s (c.1, some c.2),
    .of_finite fun i : Fin (b + 1) => stageSign t s (i, none)]
@[ptime] theorem name {l : α → ℕ} {c : ∀ a, Naming (ι a) (C a).Chunk (l a)} {x : ∀ a, ι a} (hc : UNaming e c)
    (hx : PTime e x) : PTime e fun a => (Φ a).name (c a) (x a) := hc.toName h.area (by ptime) hx

@[ptime] theorem wordSide : UNaming e fun a => (Φ a).wordSide :=
  .comap (.ofEmbedding h.tag.unlam) (.of_finite _)
@[ptime] theorem wordPair : UNaming e fun a => (Φ a).wordPair := h.wordV.prod h.wordV
@[ptime] theorem wordStep : UNaming e fun a => (Φ a).wordStep :=
  h.wordBits.comap (PTime.var.snd.cons PTime.var.fst.subtypeVal)

variable {c : ∀ a, Naming (ι a) (C a).Chunk (4 * (Φ a).m)} (hc : UNaming e c)
include hc

@[ptime] theorem wordItem : UNaming e fun a => (Φ a).wordItem (c a) :=
  .pad (h.wordPair.prod (h.wordSide.prod hc)) (by ptime) (by ptime)
@[ptime] theorem wordGate : UNaming e fun a => (Φ a).wordGate (c a) :=
  .pad ((h.wordItem hc).prod h.wordJx) (by ptime) (by ptime)
@[ptime] theorem wordWire : UNaming e fun a => (Φ a).wordWire (c a) :=
  .pad (.sum h.tag h.wordPair (h.wordGate hc)) (by ptime) (by ptime)
@[ptime] theorem wordCell : UNaming e fun a => (Φ a).wordCell (c a) :=
  .pad (.option h.tag (.sum h.tag (h.wordItem hc) ((h.wordGate hc).prod (h.wordSide.prod hc)))) (by ptime) (by ptime)
@[ptime] theorem wordDebt : UNaming e fun a => (Φ a).wordDebt (c a) :=
  .pad ((h.wordCell hc).prod (h.wordWire hc)) (by ptime) (by ptime)

/-- The bit string of a wire, along which the boxes are opened. -/
@[ptime] theorem wireBits {x : ∀ a, Wire (V a) (ι a) (Jx a)} (hx : PTime e x) :
    PTime e fun a => (Φ a).wireBits (c a) (x a) :=
  h.bits.app _ _ ((h.wordWire hc).toName (φ := fun _ => .refl _)
    (show PTime e fun a (i : Fin (7 * (Φ a).m + 2)) => i by ptime) (by ptime) hx)

end UFrame

/-- Computable naming data exist if each basic index set fits into `m` chunks of `w` bits, and the number of regions is
large enough but bounded. -/
theorem exists_uframe [∀ a, Fintype (Nd a)] {w : α → ℕ} {m K : ℕ} (hC : UCodes e C) (nodes : Unif.Listed e Nd)
    (hJ : Unif.Listed e J) (hV : Unif.Listed e V) (hJx : Unif.Listed e Jx) (hw : PTime e w) (pos : ∀ a, 0 < w a)
    (chunk : ∀ a, Fintype.card (C a).Chunk = 2 ^ w a)
    (lit : ∀ a, Fintype.card (Lit (Nd a) (template (C a) b)) ≤ 2 ^ (w a * m))
    (cJ : ∀ a, Fintype.card (J a) ≤ 2 ^ (w a * m)) (cV : ∀ a, Fintype.card (V a) ≤ 2 ^ (w a * m))
    (cJx : ∀ a, Fintype.card (Jx a) ≤ 2 ^ (w a * m))
    (long : ∀ a, 2 ^ b * (20 * m + 8) + 55 * m + 45 ≤ Fintype.card (C a).Area)
    (few : ∀ a, Fintype.card (C a).Area ≤ K) :
    ∃ Φ : ∀ a, Quad.Frame (Nd a) (J a) (V a) (Jx a) (C a) b, UFrame e Φ ∧
      ∀ a, (Φ a).m = m ∧ (Φ a).len = 2 ^ b * (20 * m + 8) + 55 * m + 45 := by
  -- A listed set of at most 2^(wl) elements gets words of length `l`.
  have bd (l : ℕ) := (PTime.fintypeCard hC.chunk).pbound.pow l
  have word {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] {l : ℕ} (hι : Unif.Listed e ι)
      (h : ∀ a, Fintype.card (ι a) ≤ 2 ^ (w a * l)) : ∃ c : ∀ a, Naming (ι a) (C a).Chunk l, UNaming e c :=
    UNaming.exists_of_card_le hι hC.chunk (.const l) (bd l) fun a => by rw [chunk, ← pow_mul]; exact h a
  have hM : PTime e fun a => w a * (7 * m + 2) := by ptime
  have bdM : PBound e fun a => 2 ^ (w a * (7 * m + 2)) := by simpa only [chunk, ← pow_mul] using bd (7 * m + 2)
  -- Number the regions, pick one of them, and pick two chunks.
  obtain ⟨area, harea, -⟩ := hC.area.exists_equivFin
  obtain ⟨area₀, harea₀, -⟩ := PDec.exists_ptime (p := fun _ _ => True) hC.area (.const _) fun _ =>
    ⟨Classical.arbitrary _, trivial⟩
  obtain ⟨tag, htag⟩ := (Unif.Listed.const Bool).exists_embedding hC.chunk fun a => by
    simpa [chunk] using Nat.le_self_pow (pos a).ne' 2
  -- Translate words to bit strings and back.
  obtain ⟨bits, hbits⟩ := (hC.chunk.piConst (Fin (7 * m + 2))).exists_embedding (.words (I := Bool) hM bdM)
    fun a => by simp [chunk, pow_mul]
  obtain ⟨cb, hb⟩ := word (l := 14 * m + 4) (.words (I := Option Bool) hM bdM) fun a => by
    rw [show w a * (14 * m + 4) = 2 * (w a * (7 * m + 2)) by ring, pow_mul]
    simpa using Nat.pow_le_pow_left (by norm_num : 3 ≤ 4) _
  -- Give words to the literals and to the three index sets.
  obtain ⟨_, h₁⟩ := word ((ucodes_template hC b).lit nodes) lit
  obtain ⟨_, h₂⟩ := word hJ cJ
  obtain ⟨_, h₃⟩ := word hV cV
  obtain ⟨_, h₄⟩ := word hJx cJx
  refine ⟨fun a => {
    k := _, m := m, m' := 14 * m + 4, M := w a * (7 * m + 2), area := area a, area₀ := area₀ a, tag := tag a
    wordLit := _, wordJ := _, wordV := _, wordJx := _
    bits := (bits a).trans ⟨fun x => ⟨List.ofFn x, List.length_ofFn.le⟩,
      fun _ _ e => List.ofFn_injective (congrArg Subtype.val e)⟩
    wordBits := (cb a).comap (Naming.entries Bool _)
    long := by have := long a; omega }, ⟨hC, ⟨K, few⟩, hJ, hV, hJx, hM, harea, harea₀, htag, h₁, h₂, h₃, h₄,
      .lam hbits.listed (.ofFn hM.weaken hbits.unlam.unlam), hb.comap ?_⟩,
    fun a => ⟨rfl, by simp only [Quad.Frame.len]; omega⟩⟩
  exact show PTime _ fun (p : Σ a, Word (w a * (7 * m + 2))) (i : Fin (w p.1 * (7 * m + 2))) => p.2.1[i.1]? by ptime

end Pke.IndependentFactors.Time
