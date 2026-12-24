import QuantumIdealCipher.Gates.Programs
import QuantumIdealCipher.Simulator.Search
import Shared.Complexity.PolyTime.Calculus.MoreNumbers

/-! # Entries and traces in polynomial time

The simulator's instructions describe entries and traces by sums of registers. This file teaches the tactic `ptime`
that these descriptions are computed in polynomial time. The one point of substance is `listed_candidate`: the search
for a chain to complete runs through polynomially many candidates. -/

noncomputable section
namespace QuantumIdealCipher
open Complexity
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

instance {σ : Shape} {V : Type} [Coded σ.Tag] [Coded V] : Coded (Entry σ V) :=
  .comap (fun w : Entry σ V => (w.tag, w.word)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

variable {α α' : Type} {e : α → Complexity.Tree} {e' : α' → Complexity.Tree} {V : α → Type} [∀ a, Coded (V a)]
  {back : α → Bool}

/-! ## Entries -/

section Entries
variable {σ : α → Shape} [∀ a, Coded (σ a).Tag] {w : ∀ a, Entry (σ a) (V a)}

theorem ptime_entry_iff : PTime e w ↔ PTime e fun a => ((w a).tag, (w a).word) := Iff.rfl

@[ptime] theorem ptime_entry_tag (h : PTime e w) : PTime e fun a => (w a).tag := (ptime_entry_iff.1 h).fst

@[ptime] theorem ptime_entry_word (h : PTime e w) : PTime e fun a => (w a).word := (ptime_entry_iff.1 h).snd

@[ptime] theorem ptime_entry {tag : ∀ a, (σ a).Tag} {word : ∀ a, (σ a).Part → V a} (ht : PTime e tag)
    (hw : PTime e word) : PTime e fun a => Entry.mk (tag a) (word a) :=
  ptime_entry_iff.2 (ht.pair hw)

variable (hσ : PShape e σ)
include hσ

@[ptime] theorem ptime_asked {i : ∀ a, (σ a).Arg} (hb : PTime e back) (hi : PTime e i) :
    PTime e fun a => (σ a).asked (back a) (i a) :=
  PTime.congr (f := fun a => (i a).elim (fun l => .inl l) fun l => .inr (back a && (σ a).invertible, l)) (by ptime)
    fun _ => rfl

@[ptime] theorem ptime_answered {l : ∀ a, Fin (σ a).width} (hb : PTime e back) (hl : PTime e l) :
    PTime e fun a => (σ a).answered (back a) (l a) := by
  unfold Shape.answered
  ptime

@[ptime] theorem ptime_entry_point (hw : PTime e w) (hb : PTime e back) : PTime e fun a => (w a).point (back a) := by
  unfold Entry.point
  ptime

@[ptime] theorem ptime_point_entry {z : ∀ a, Point (σ a) (V a)} {y : ∀ a, Fin (σ a).width → V a} (hz : PTime e z)
    (hy : PTime e y) : PTime e fun a => (z a).entry (y a) := by
  unfold Point.entry
  ptime

end Entries

/-! ## Networks -/

/-- A family of networks with a bounded number of rounds, and keys of polynomial length. -/
structure PNetwork (e : α → Complexity.Tree) (net : α → Network) [∀ a, Coded (net a).Key] : Prop where
  d : PTime e fun a => (net a).d
  r : PTime e fun a => (net a).r
  blank : PTime e fun a => (default : (net a).Key)
  stored : Stored e fun a => (net a).Key
  few : ∃ R, ∀ a, (net a).r ≤ R

attribute [ptime] PNetwork.d PNetwork.r PNetwork.blank PNetwork.stored

variable {net : α → Network} [∀ a, Coded (net a).Key]

theorem PNetwork.pull (h : PNetwork e net) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    PNetwork e' fun a => net (φ a) :=
  ⟨h.d.pull φ hφ, h.r.pull φ hφ, h.blank.pull φ hφ, h.stored.pull φ hφ, h.few.imp fun _ le _ => le _⟩

@[ptime] theorem PNetwork.roundShape (h : PNetwork e net) : PShape e fun a => (net a).roundShape where
  keyWords := .const 0
  width := .const 1
  invertible := show PTime e fun a => decide ((net a).d = 1) by ptime
  blank := PTime.pair (f := fun a => (⟨0, Nat.pos_of_neZero _⟩ : Fin (net a).r)) (.finMk (.const 0)) h.blank
  stored := (Stored.fin h.r).prod h.stored

@[ptime] theorem PNetwork.cipherShape (h : PNetwork e net) : PShape e fun a => (net a).cipherShape :=
  ⟨show PTime e fun a => 2 - (net a).d by ptime, h.d, .const true, h.blank, h.stored⟩

/-! The tactic cannot recognize a shape from its type of tags, so we repeat the rules about tags for our two shapes. -/

@[ptime] theorem ptime_round_tag {w : ∀ a, (net a).Round (V a)} (h : PTime e w) : PTime e fun a => (w a).tag :=
  ptime_entry_tag (σ := fun a => (net a).roundShape) h

@[ptime] theorem ptime_cipher_tag {w : ∀ a, (net a).Cipher (V a)} (h : PTime e w) : PTime e fun a => (w a).tag :=
  ptime_entry_tag (σ := fun a => (net a).cipherShape) h

/-! ## Traces -/

/-- The key and each coordinate of a trace are computed in polynomial time. -/
structure PTrace (e : α → Complexity.Tree) (t : ∀ a, Trace (net a) (V a)) : Prop where
  key : PTime e fun a => (t a).key
  mask : PTime e fun a => (t a).mask
  x : PTime (ext e fun _ => ℕ) fun p => (t p.1).x p.2

attribute [ptime] PTrace.key PTrace.mask

variable {t : ∀ a, Trace (net a) (V a)} {i : α → ℕ} {key : ∀ a, (net a).Key}

theorem PTrace.pull (h : PTrace e t) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PTrace e' fun a => t (φ a) :=
  ⟨h.key.pull φ hφ, h.mask.pull φ hφ, h.x.pull _ (hφ.ext_map fun _ => ℕ)⟩

@[ptime] theorem PTrace.coordinate (h : PTrace e t) (hi : PTime e i) : PTime e fun a => (t a).x (i a) :=
  h.x.pull _ hi.ptree_ext

@[ptime] theorem PTrace.of_fields {mask : ∀ a, V a} {x : ∀ a, ℕ → V a} (hk : PTime e key) (hm : PTime e mask)
    (hx : PTime (ext e fun _ => ℕ) fun p => x p.1 p.2) : PTrace e fun a => Trace.mk (key a) (mask a) (x a) :=
  ⟨hk, hm, hx⟩

variable [∀ a, AddCommGroup (V a)] (hnet : PNetwork e net) (hV : PAdd e V)
include hnet hV

@[ptime] theorem PTrace.side (h : PTrace e t) (hi : PTime e i) (hb : PTime e back) :
    PTime e fun a => (t a).side (i a) (back a) :=
  .constCases (f := fun b a => (t a).side (i a) b) (fun b => by cases b <;> simp only [Trace.side] <;> ptime) hb

@[ptime] theorem PTrace.offset (h : PTrace e t) (hi : PTime e i) (hb : PTime e back) :
    PTime e fun a => (t a).offset (i a) (back a) :=
  .constCases (f := fun b a => (t a).offset (i a) b) (fun b => by cases b <;> simp only [Trace.offset] <;> ptime) hb

@[ptime] theorem PTrace.round {j : ∀ a, Fin (net a).r} (h : PTrace e t) (hj : PTime e j) :
    PTime e fun a => (t a).round (j a) := by
  have words : PTime e fun a (p : (net a).roundShape.Part) =>
    p.elim (fun _ => 0) fun p => (t a).side (j a).val p.1 := by ptime
  refine ptime_entry (σ := fun a => (net a).roundShape) (hj.pair h.key) (words.congr fun _ => funext fun p => ?_)
  rcases p with l | _
  exacts [l.elim0, rfl]

@[ptime] theorem PTrace.cipher (h : PTrace e t) : PTime e fun a => (t a).cipher :=
  ptime_entry (σ := fun a => (net a).cipherShape) h.key (by unfold Network.outer; ptime)

@[ptime] theorem PTrace.ofPair {w w' : ∀ a, (net a).Round (V a)} (h : PTime e w) (h' : PTime e w') :
    PTrace e fun a => Trace.ofPair (w a) (w' a) := by
  unfold Trace.ofPair Entry.sideWord
  ptime

@[ptime] theorem PTrace.ofCoords {x : ∀ a, (net a).Coord → V a} (hk : PTime e key) (hx : PTime e x) :
    PTrace e fun a => Trace.ofCoords (key a) (x a) := by
  unfold Trace.ofCoords
  ptime

@[ptime] theorem PTrace.vertex (h : PTrace e t) (hi : PTime e i) : PTime e fun a => (t a).vertex (i a) := by
  unfold Trace.vertex
  ptime

@[ptime] theorem ptime_outerPoint {w w' : ∀ a, Option ((net a).Round (V a))} (h : PTime e w) (h' : PTime e w') :
    PTime e fun a => outerPoint (w a) (w' a) := by
  unfold outerPoint
  ptime

/-! ## The search for a window -/

variable {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)]

omit hV in
/-- There are polynomially many candidates, because the number of rounds is bounded. -/
theorem listed_candidate (h : Listed e ι) : Listed e fun a => Candidate (net a) (ι a) := by
  obtain ⟨R, few⟩ := hnet.few
  have slots : Listed e fun a => Fin ((net a).d + 2) → ι a :=
    .fun_of_card_le (k := 4) (by ptime) h fun a => by rcases (net a).d_eq with d | d <;> simp [d]
  have sums : Listed e fun a => Form (net a).WindowWord :=
    .fun_of_card_le (k := 12) (by ptime) (.const F2) fun a => by rcases (net a).d_eq with d | d <;> simp [d]
  have coordinates : Listed e fun a => (net a).Coord → Form (net a).WindowWord :=
    .fun_of_card_le (k := R + 2 + 1) (by ptime) sums fun a => by
      have := few a
      have := (net a).d_eq
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
      omega
  exact .prod (by ptime) (.prod slots (.prod (by ptime) coordinates))

variable [∀ a, Module F2 (V a)] {slot : ∀ a, ι a → Option ((net a).Round (V a))}
  {cipher : ∀ a, ι a × ι a → Option ((net a).Cipher (V a))} {guess : ∀ a, Candidate (net a) (ι a)}

@[ptime] theorem ptime_candidate_word (hg : PTime e guess) (hs : PTime e slot) (hc : PTime e cipher) :
    PTime e fun a => (guess a).word (slot a) (cipher a) := by
  unfold Candidate.word wordOf Candidate.pair
  ptime

@[ptime] theorem PTrace.candidate (hg : PTime e guess) (hs : PTime e slot) (hc : PTime e cipher) :
    PTrace e fun a => (guess a).trace (slot a) (cipher a) := by
  simp only [Candidate.trace, Candidate.key, combine_eq_sum]
  ptime

@[ptime] theorem ptime_tested (hs : PTime e slot) (hc : PTime e cipher) :
    PTime e fun a => Search.tested (slot a) (cipher a) := by
  have hι := hs.listed
  have := listed_candidate hnet hι
  unfold Search.tested wordOf windowRound
  ptime

omit hV in
@[ptime] theorem ptime_find [∀ a, DecidableEq (ι a)] [∀ a, Coded (κ a)] [∀ a, Fintype (κ a)]
    {log : ∀ a, κ a × Fin (net a).r → ι a} {tag : ∀ a, ι a → Option (net a).roundShape.Tag}
    {cipherTag : ∀ a, ι a × ι a → Option (net a).Key} {equal : ∀ a, Search.Test (net a) (ι a) → Bool}
    (hκ : Listed e κ) (hl : PTime e log) (ht : PTime e tag) (hc : PTime e cipherTag) (he : PTime e equal) :
    PTime e fun a => Search.find (log a) (tag a) (cipherTag a) (equal a) := by
  have := listed_candidate hnet ht.listed
  unfold Search.find Candidate.key Candidate.pair windowRound
  ptime

end QuantumIdealCipher
