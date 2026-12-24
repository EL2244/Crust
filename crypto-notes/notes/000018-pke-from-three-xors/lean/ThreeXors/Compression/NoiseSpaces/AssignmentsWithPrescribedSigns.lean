import ThreeXors.Compression.NoiseSpaces.TermsFollowingAssignment
import ThreeXors.IndependentFactors.Share.ConditionsOnWindows

/-! # Labels with prescribed signs

Definition 24.41 and Lemma 24.42. Suppose that a set contains, in the upper zone, a short term of factor literals that
do not conflict with the helpers' upper codes. Then it is anchored under a label with any signs that we like in those
codes (`exists_signed`): take a label that satisfies the term, and change it there. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Noise Finset

variable {Nd : Type} {C : Codes} {X : Type}

/-- A pool that does not conflict with a code has no literal of that code, since the literal with the opposite sign
would belong to the code as well. -/
theorem Code.not_own_of_apart {κ : Code C} {own : Lit Nd C → Prop} (h : Apart κ.Own own) {l} (hl : own l) :
    ¬κ.Own l := fun e => by
  cases l with
  | node => simp [Code.Own, source] at e
  | reg s r j a => exact h (.reg (!s) r j a) _ e hl (by simp [Lit.Clash])
  | plain s y => exact h (.plain (!s) y) _ e hl (by simp [Lit.Clash])
  | part s p i => exact h (.part (!s) p i) _ e hl (by simp [Lit.Clash])

variable [Fintype X] [DecidableEq X]

/-- Two sets are disjoint if they are disjoint in each zone. -/
theorem disjoint_zones {σ : System Nd C X} {L L' H H' : Finset X} (hL : L ⊆ σ.low) (hL' : L' ⊆ σ.low)
    (low : Disjoint L L') (high : Disjoint H H') : Disjoint (L ∪ σ.zone .high ∩ H) (L' ∪ σ.zone .high ∩ H') := by
  simp only [disjoint_left, System.zone, mem_union, mem_inter, mem_compl] at *
  grind

/-- The case in which the second set lies in the upper zone. -/
theorem disjoint_zone_high {σ : System Nd C X} {L H H' : Finset X} (hL : L ⊆ σ.low) (high : Disjoint H H') :
    Disjoint (L ∪ σ.zone .high ∩ H) (σ.zone .high ∩ H') := by
  simpa using disjoint_zones hL (empty_subset _) (disjoint_empty_right _) high

/-- The set X(h, ω) lies in the lower zone. -/
theorem Noise.Datum.named_subset_low {A : Type} [DecidableEq A] {w : Ground Nd C X A} (p : Datum w) (h om) :
    p.named h om ⊆ w.sys.low := inter_subset_left.trans inter_subset_left

namespace Noise.Ground
variable {A : Type} [DecidableEq A] {w : Ground Nd C X A} {c : Bool}

omit [DecidableEq A] in
/-- The literals of a helper's upper code are factor literals of its sort. -/
theorem flagOf_of_own {h : Helper} {l : Lit Nd C} (e : (w.codes.high c h).Own l) : w.flagOf l = some (c, some h.1) := by
  rcases e with e | ⟨o, e⟩ <;> rw [flagOf, e]
  exacts [w.codes.own_high_part c h, w.codes.own_high c h o]

/-- A signed label (Definition 24.41): for both modes `e`, it matches the helper `(𝔰, e)` and gives every chunk the sign
`sign e` in that helper's code. -/
structure Signed (w : Ground Nd C X A) (c : Bool) (𝔰 : Srt) (sign : Bool → Bool) (ω : C.Label) : Prop where
  seated : ∀ e, w.MatchesHelper c (𝔰, e) ω
  fits : ∀ e, (Signs.const (sign e)).Fits ((w.codes.high c (𝔰, e)).region none) ω

variable {𝔰 : Srt} {own : Lit Nd C → Prop} {n : ℕ} {W : Finset X}

/-- **Lemma 24.42(a).** Let `W` be large in the upper zone for a pool of factor literals. If every label can be changed
into one with the property `p` without losing a literal of the pool, then `W` is anchored under a label with this
property. -/
theorem exists_holds_inside (h : Inside w.sys own n (w.sys.zone .high) W)
    (owner : ∀ l, own l → w.flagOf l = some (c, some 𝔰)) {p : C.Label → Prop} {S : Lit Nd C → Prop}
    (change : ∀ ω₀, ∃ ω, p ω ∧ ∀ l : Lit Nd C, S l → l.Holds ω₀ → l.Holds ω) (hS : own ≤ S) :
    ∃ ω, p ω ∧ w.Holds c 𝔰 ω 0 n W := by
  obtain ⟨L, hL, sub⟩ := h
  obtain ⟨ω₀, h₀⟩ := noClash_iff_exists_label.1 hL.noClash
  obtain ⟨ω, hp, hω⟩ := change ω₀
  refine ⟨ω, hp, (holds_fresh (hL.mono owner le_rfl) fun l hl => ?_).of_upper fun x hx hz =>
    sub (mem_inter.2 ⟨mem_compl.2 hz, hx⟩)⟩
  rcases hL.mem l hl with ⟨ν, rfl⟩ | e
  exacts [trivial, hω l (hS l e) (h₀ l hl)]

/-- **Lemma 24.42(b).** If the pool conflicts with neither helper's upper code, then both signs can be prescribed. -/
theorem exists_signed (h : Inside w.sys own n (w.sys.zone .high) W)
    (owner : ∀ l, own l → w.flagOf l = some (c, some 𝔰)) (apart : ∀ e, Apart (w.codes.high c (𝔰, e)).Own own)
    (sign : Bool → Bool) : ∃ ω, w.Signed c 𝔰 sign ω ∧ w.Holds c 𝔰 ω 0 n W := by
  refine exists_holds_inside h owner (S := fun l => ∀ e, ¬(w.codes.high c (𝔰, e)).Own l) (fun ω₀ => ?_)
    fun l hl e => Code.not_own_of_apart (apart e) hl
  obtain ⟨ω, h₁, h₂, h₃, h₄, h₅⟩ := exists_label (w := w) (c := c) ω₀ (𝔰, true) (.const (sign true)) (sign false)
  exact ⟨ω, ⟨Bool.rec h₂ h₁, Bool.rec (h₄ rfl) h₃⟩, fun l e => h₅ l (e _) (e _)⟩

/-- **Lemma 24.42(c).** If the pool does not conflict with the upper code of the helper for the inputs, then the sign in
that code can be prescribed. -/
theorem exists_signed_at_inputs (h : Inside w.sys own n (w.sys.zone .high) W)
    (owner : ∀ l, own l → w.flagOf l = some (c, some 𝔰)) (apart : Apart (w.codes.high c (𝔰, false)).Own own)
    (s : Bool) :
    ∃ ω, (w.MatchesHelper c (𝔰, false) ω ∧ (Signs.const s).Fits ((w.codes.high c (𝔰, false)).region none) ω) ∧
      w.Holds c 𝔰 ω 0 n W := by
  refine exists_holds_inside h owner (S := fun l => ¬(w.codes.high c (𝔰, false)).Own l) (fun ω₀ => ?_)
    fun l => Code.not_own_of_apart apart
  obtain ⟨ω, h₁, -, h₃, -, h₅⟩ := exists_label (w := w) (c := c) ω₀ (𝔰, false) (.const s) s
  exact ⟨ω, ⟨h₁, h₃⟩, fun l e => h₅ l e e⟩

end Noise.Ground

end Pke.IndependentFactors
