import SymmetricActions.Protocol.Gadget

/-! # Three sorts of wires (Lemmas 8.7 and 8.9)

Bob can show Alice the sum of two shares under one claim, a share that he holds under two claims as a share under their
quotient, and anything under a claim that is trivially true. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity

variable {n : ℕ} {I : Type} {L : Line n I} {c : Leaf n I → F2} {τ : Claim n}

/-- The recoloring that keeps the colors of `τ`. -/
def keep (τ : Claim n) (l : Color n) : Finset (Color n) := if l ∈ τ then {l} else ∅

theorem recolor_keep {ρ : Claim n} (h : τ ⊆ ρ) (b : F2) : recolor (keep τ) (side ρ b) = side τ b := by
  funext l
  by_cases mem : l ∈ τ
  · simp [recolor, keep, side, mem, h mem]
  · simp [recolor, keep, side, mem]

namespace Wire

/-- The kind is the share `f`, plus the share `e` if there is one. Bob shows one card of each. -/
def sum (τ : Claim n) (e : Option (Leaf n I)) (f : Leaf n I) (factor : List (Leaf n I)) : Wire n I where
  kind := f :: e.toList
  factor := factor
  flip := e.toList
  slot γ b := (if b = 0 then e.map (·, 0) else some (f, γ + 1), keep τ)

theorem isPlain_sum (τ : Claim n) (f : Leaf n I) (factor : List (Leaf n I)) : (sum τ none f factor).IsPlain :=
  ⟨rfl, fun _ => rfl⟩

theorem sum_carries {e : Option (Leaf n I)} {f : Leaf n I} (he : ∀ e' ∈ e, τ ⊆ L.claim e') (hf : τ ⊆ L.claim f)
    (factor : List (Leaf n I)) : (sum τ e f factor).Carries L c τ := by
  have shows (γ b) : L.painting c ((sum τ e f factor).slot γ b) = side τ (if b = 0 then total e.toList c else c f + (γ + 1)) := by
    by_cases first : b = 0
    · cases e with
      | none => simp [Line.painting, sum, first, recolor_keep]
      | some e => simp [Line.painting, sum, first, recolor_keep (he e rfl)]
    · simp [Line.painting, sum, first, recolor_keep hf]
  refine ⟨fun b => (shows ..).trans (congrArg _ ?_), fun γ ne => (shows ..).trans (.trans (congrArg _ ?_) (shows ..).symm)⟩
  · simp only [sum, total_cons]
    exact (by decide : ∀ b e f : F2, (if b = 0 then e else f + (f + e + 1)) = e + b) _ _ _
  · simp only [sum, total_cons] at ne
    exact (by decide : ∀ γ e f : F2, γ ≠ f + e → e = f + (γ + 1)) _ _ _ ne

/-- Bob paints both cards himself. This serves if the kind is 0, or if the two sides of `τ` are the same. -/
def known (τ : Claim n) (kind : List (Leaf n I)) : Wire n I where
  kind := kind
  factor := kind
  flip := []
  slot γ b := (none, fun l => if l ∈ τ then {(endpoint l (if γ = 0 then b else 0), l.1)} else ∅)

theorem known_carries {kind : List (Leaf n I)} (h : total kind c = 0 ∨ ∀ l ∈ τ, l.1 = l.2) : (known τ kind).Carries L c τ := by
  have shows (γ b) : L.painting c ((known τ kind).slot γ b) = side τ (if γ = 0 then b else 0) := by
    funext l
    by_cases mem : l ∈ τ <;> simp [Line.painting, known, recolor, side, mem]
  obtain zero | diagonal := h
  · exact ⟨fun b => by rw [shows]; simp [known, zero], fun γ ne => by simp only [shows, ite_eq_right (zero ▸ ne : γ ≠ 0)]⟩
  · have same (b b') : side τ b = side τ b' := funext fun l => by
      by_cases mem : l ∈ τ
      · simp [side, endpoint, diagonal l mem]
      · simp [side, mem]
    exact ⟨fun b => (shows ..).trans (same ..), fun γ _ => by rw [shows, shows, same]⟩

/-- The points that the claim of `e` sends to the source of `l`, and the claim of `f` to its target. -/
def links (L : Line n I) (τ : Claim n) (e f : Leaf n I) (l : Color n) : Finset (Fin n) :=
  {o | l ∈ τ ∧ (o, l.1) ∈ L.claim e ∧ (o, l.2) ∈ L.claim f}

/-- The rule "multiply". Bob shows one card of each of two equal shares. Both show the linking points if the shares are 0.
Otherwise they show the two images of these points. -/
def quotient (L : Line n I) (τ : Claim n) (e f : Leaf n I) : Wire n I where
  kind := [e]
  factor := [e]
  flip := []
  slot γ b := (some (if b = 0 then e else f, γ + 1), fun l => (links L τ e f l).image (·, endpoint l b))

theorem quotient_carries {e f : Leaf n I} (equal : c e = c f)
    (h : ∀ l ∈ τ, ∃ o, (o, l.1) ∈ L.claim e ∧ (o, l.2) ∈ L.claim f) : (quotient L τ e f).Carries L c τ := by
  have shows (γ b l) : L.painting c ((quotient L τ e f).slot γ b) l =
      (links L τ e f l).image fun o => endpoint (o, endpoint l b) (c e + (γ + 1)) := by
    have mem (o) (ho : o ∈ links L τ e f l) : (o, endpoint l b) ∈ L.claim (if b = 0 then e else f) := by
      simp only [links, Finset.mem_filter] at ho
      by_cases first : b = 0 <;> simp [endpoint, first, ho]
    have share : c (if b = 0 then e else f) = c e := by split_ifs <;> simp [equal]
    ext p
    simp only [Line.painting, quotient, recolor, Option.elim_some, Finset.mem_biUnion, Finset.mem_image,
      exists_exists_and_eq_and, share]
    exact exists_congr fun o => and_congr_right fun ho => by rw [side, ite_eq_left (mem o ho), Finset.mem_singleton, eq_comm]
  have kind : total (quotient L τ e f).kind c = c e := by simp [quotient]
  refine ⟨fun b => funext fun l => ?_, fun γ ne => funext fun l => ?_⟩
  · rw [shows, kind, (by decide : ∀ u : F2, u + (u + 1) = 1)]
    ext p
    by_cases mem : l ∈ τ <;> simp [links, side, mem, quotient, h l, eq_comm]
  · simp only [shows, (by decide : ∀ u γ : F2, γ ≠ u → u + (γ + 1) = 0) _ _ (kind ▸ ne), endpoint_zero]

end Wire
end SymmetricActions.Cards
