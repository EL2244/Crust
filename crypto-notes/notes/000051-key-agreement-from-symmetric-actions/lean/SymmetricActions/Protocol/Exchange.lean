import SymmetricActions.Protocol.Gadget

/-! # An empty request gets nothing, and a real one gets the secret

These are the properties (hide) and (hold) of Definition 8.6. The argument is that of Lemma 9.3. If Bob's shares are `c`, then
the secret that he selects on a wire is `ρ + u(c) m(μ) + m(c) u(μ) + s u(c) m(c)`, where `u` is the kind and `m` the factor. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity

variable {n : ℕ} {I X : Type} [MulAction (Perm (Fin n)) X] [Fintype I] [DecidableEq I] [Coded I]

/-- A change of the bit that is split can be confined to one chosen part `j v` for each point `v`. -/
theorem split_add (s δ : F2) (r : Color n → F2) (j : Fin n → Fin n) (o : Option (Color n)) :
    split (s + δ) (r + fun l => (if l.2 = l.1 then δ else 0) + if l.2 = j l.1 then δ else 0) o =
      split s r o + o.elim δ fun l => if l.2 = j l.1 then δ else 0 := by
  rcases o with _ | ⟨v, p⟩
  · rfl
  simp only [split, Option.elim_some, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  generalize r (v, p) = a, ∑ p, r (v, p) = b
  split_ifs <;> decide +revert

/-- Keeps only the colors of `τ`, and turns the dot into the color `o`. -/
def trim (τ : Claim n) (o : Option (Color n)) (card : Card n X) : Card n X :=
  (card.1, fun l => if l ∈ τ then if o = some l then card.2.2 else card.2.1 l else ∅, ∅)

theorem Alike.trim {card card' : Card n X} (h : Alike card card') (τ : Claim n) (o : Option (Color n)) :
    Alike (trim τ o card) (trim τ o card') := by
  obtain ⟨g, rfl⟩ := alike_iff.1 h
  exact alike_iff.2 ⟨g, by simp [Cards.trim, shuffle_def, apply_ite (Finset.image _)]⟩

namespace Gadget
variable (G : Gadget n I)

/-- The commitment that Bob selects for a leaf of the target, after a real request. -/
def chosen (β : RequestCoins n I) (e : Leaf n I) : Commitment n I :=
  let γ := total (G.wire e.1).kind (G.shares 1 β)
  ((e.1, e.2.map fun l => (l.1, G.turn β e.1 γ 1 l.2)), γ, total (G.wire e.1).factor (G.shares 1 β))

/-- The deck that he takes from Alice's reply. -/
def hold (β : RequestCoins n I) (reply : Pairs n I X) : Deck n I X := fun k =>
  trim (G.target.claim k.1) k.1.2 (reply (G.chosen β k.1, total (G.wire k.1.1).flip (G.shares 1 β) + k.2))

variable {G} (valid : G.Valid) (one : ∃ c, G.source.IsSharing 1 c)
include valid one

/-- **The property (hide).** The reply to an empty request does not depend on Alice's secret. -/
theorem Valid.ex_reply_empty (x : X) (s : F2) (β : RequestCoins n I) (φ : Pairs n I X → ℝ) :
    ((unif _).ex fun α => φ (G.reply s (G.request x 0 β) α)) = (unif _).ex fun α => φ (G.reply 0 (G.request x 0 β) α) := by
  have hc := G.isSharing_shares one 0 β
  obtain ⟨d, hd, value⟩ := valid.exists_image hc
  -- Alice can make up for the change of secret by shifting her seeds. Only hiding commitments see a difference.
  let δ (k : I × F2 × F2) : F2 :=
    s * (k.2.1 + total (G.wire k.1).kind (G.shares 0 β)) * (k.2.2 + total (G.wire k.1).factor (G.shares 0 β))
  let partner (k : I × F2 × F2) (v : Fin n) : Fin n := G.turn β k.1 k.2.1 1 ((G.turn β k.1 k.2.1 0)⁻¹ v)
  let shift : Seeds n I := (s • G.shares 0 β, s • d,
    fun k l => (if l.2 = l.1 then δ k else 0) + if l.2 = partner k l.1 then δ k else 0)
  have shifted (seeds z o γ γ') : G.bits 0 (seeds + shift) ((z, o), γ, γ') = G.bits s seeds ((z, o), γ, γ') +
      o.elim (δ (z, γ, γ')) fun l => if l.2 = partner (z, γ, γ') l.1 then δ (z, γ, γ') else 0 := by
    refine Eq.trans (congrArg (split · _ o) ?_) (split_add ..)
    simp only [offer, shift, Prod.fst_add, Prod.snd_add, G.source.blind_add (mul_zero s ▸ hc.smul s),
      G.target.blind_add (mul_zero s ▸ hd.smul s), total_add, total_smul, Pi.add_apply, Pi.smul_apply, value, Gadget.value]
    exact (by decide : ∀ ρ s u m γ γ' a b : F2, ρ + s • (u * m) + γ * (a + s * m) + γ' * (b + s * u) + γ * γ' * 0 =
      ρ + γ * a + γ' * b + γ * γ' * s + s * (γ + u) * (γ' + m)) _ _ _ _ _ _ _ _
  have hides (z o γ γ') (change : δ (z, γ, γ') ≠ 0) (dots : ∀ l ∈ o, l.2 = partner (z, γ, γ') l.1) (b : F2) :
      Alike (G.request x 0 β (((z, o), γ, γ'), b)) (G.request x 0 β (((z, o), γ, γ'), 0)) := by
    obtain rfl | rfl := F2.eq_zero_or_one b
    · rfl
    refine (G.alike_request ..).trans (.symm ((G.alike_request ..).trans ?_))
    rw [(valid.carries _ _ hc z).other γ ((by decide : ∀ s γ u t : F2, s * (γ + u) * t ≠ 0 → γ ≠ u) _ _ _ _ change)]
    rcases o with _ | l
    · rfl
    · simpa [dots l rfl, partner] using Alike.refl _
  rw [ex_unif_pair, ex_unif_pair (Ω := _ → Perm (Fin n))]
  refine Eq.trans ?_ (ex_unif_comp (law_add_right shift) _)
  unfold reply
  dsimp only
  refine Law.ex_congr _ fun seeds => ex_shuffle_congr ?_ φ
  rintro ⟨⟨⟨z, o⟩, γ, γ'⟩, b⟩
  by_cases h : δ (z, γ, γ') ≠ 0 ∧ ∀ l ∈ o, l.2 = partner (z, γ, γ') l.1
  · exact (hides z o γ γ' h.1 h.2 _).trans (hides z o γ γ' h.1 h.2 _).symm
  · have same : G.bits 0 (seeds + shift) ((z, o), γ, γ') = G.bits s seeds ((z, o), γ, γ') := by
      rw [shifted, add_eq_left]
      cases o <;> grind
    dsimp only
    rw [same]

/-- The secrets that Bob selects with a real request form a sharing of Alice's secret. -/
theorem Valid.isSharing_chosen (s : F2) (β : RequestCoins n I) (seeds : Seeds n I) :
    G.target.IsSharing s fun e => G.bits s seeds (G.chosen β e) := by
  have hc := G.isSharing_shares one 1 β
  have hμ := G.source.isSharing_blind seeds.1
  obtain ⟨dc, hdc, valueC⟩ := valid.exists_image hc
  obtain ⟨dμ, hdμ, valueμ⟩ := valid.exists_image hμ
  have splits : Splits fun e => G.bits s seeds (G.chosen β e) := fun z v => by
    simp only [bits, chosen, Option.map_some, Option.map_none]
    generalize G.offer _ _ _ _ _ _ = offer, seeds.2.2 _ = r, G.turn _ _ _ _ = turn
    exact (Equiv.sum_comp turn fun p => split offer r (some (v, p))).trans (sum_split offer r v)
  -- They differ from the image of `c + μ` by this sharing.
  have rest := ((G.target.isSharing_blind seeds.2.1).add hdμ).add (hdc.smul (1 + s))
  have image := valid.maps _ _ ((fun e => G.bits s seeds (G.chosen β e)) + (G.target.blind seeds.2.1 + dμ + (1 + s) • dc))
    (hc.add hμ)
    (splits.add rest.splits)
    (fun z => by
      simp only [Pi.add_apply, Pi.smul_apply, valueC, valueμ, value, total_add]
      exact (by decide : ∀ ρ u m a b s : F2,
        ρ + u * b + m * a + u * m * s + (ρ + a * b + (1 + s) • (u * m)) = (u + a) * (m + b)) _ _ _ _ _ _)
  convert image.add rest using 1
  · exact (by decide : ∀ s : F2, s = 1 + 0 + (0 + 0 + (1 + s) * 1)) s
  · exact (add_add_cancel_right ..).symm

/-- **The property (hold).** After a real request, Bob holds the target with Alice's secret as its value. -/
theorem Valid.holds (x : X) (s : F2) (β : RequestCoins n I) (α : ReplyCoins n I) :
    G.target.Holds x s (G.hold β (G.reply s (G.request x 1 β) α)) := by
  refine ⟨_, valid.isSharing_chosen one s β α.1, ?_⟩
  rintro ⟨⟨z, o⟩, b⟩
  refine (((alike_shuffle ..).trans (G.alike_request ..)).trim ..).trans (alike_iff.2 ⟨1, ?_⟩)
  simp only [(valid.carries _ _ (G.isSharing_shares one 1 β) z).selected, shuffle_one,
    (by decide : ∀ f d b : F2, f + (d + (f + b)) = d + b)]
  refine Prod.ext rfl (Prod.ext (funext fun l => ?_) rfl)
  simp only [trim, Line.deal, face]
  rcases o with _ | l'
  · by_cases mem : l ∈ G.target.claim (z, none) <;> simp [side, mem]
  obtain empty | ⟨plain, claim⟩ := valid.parts z l'
  · simp [empty, side]
  by_cases same : l' = l
  · subst same
    have first (γ) : G.turn β z γ 0 = 1 := by simp [turn, plain.2]
    obtain h | h := F2.eq_zero_or_one (G.bits s α.1 (G.chosen β (z, some l')) + b) <;>
      simp [claim, side, plain.1, h, first]
  · by_cases mem : l ∈ G.target.claim (z, none) <;> simp [claim, side, same, Ne.symm same, mem]

end Gadget
end SymmetricActions.Cards
