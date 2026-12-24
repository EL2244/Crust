import RandomizedEncodings.Stacking.Masks

/-!
# The stack as an encoding without public state (Section 9.2)

A long key for `ψ` is encoded by the hints and by shift calls. All runs of the given encoder are side by side, including
the one that masks `ψ`. So the encoder's depth grows by an additive term only, which matters since this is repeated
for each layer of a circuit.
-/

noncomputable section

namespace RandomizedEncodings.Stacking.Layout

open Complexity Finset

variable {b k ν p T D : ℕ} {Y Ω K ι ρ : Type} (L : Layout b k) (sharing : Sharing L.Copy L.opened L.closed ν)
  (q : Ω → Y → F2) (ψ : Y → F2) (E : Encoder Y ι ρ (K × (Fin b → Ω))) (dec : (K × (Fin b → Ω) → F2) → ι → F2) (i₀ : ι)

/-- The stack for the masks `m`. The two values of the key `a` are shared in the order given by the mask of `ψ`. -/
def maskedView (a : Y → L.Label ν Ω ι → F2) (m : Mask b Ω ι ρ → F2) (r : L.Coin ν Ω ι ρ → F2) (y : Y) :
    L.Result ν Ω K (Input ι ρ) → F2 :=
  L.view (maskedEntry q ψ E i₀ m) (fun ω => q ω y + m (.inl ω))
    (L.strings sharing (fun t i => table ψ (a · i) (t + flipOf i₀ m)) r)

/-- The decoder of the stack, with the hints `h` in place of the state. -/
def maskedDecode (h : Hint b Ω K → F2) (w : L.Result ν Ω K (Input ι ρ) → F2) : L.Label ν Ω ι → F2 :=
  L.decode sharing dec (knownEntry q ψ E h) (fun ω => h (.inl ω)) (dec (fun j => h (.inr (.inl j))) i₀) w

variable {q ψ E dec}

theorem maskedDecode_maskedView
    (hE : IsEncoding (key ι ψ) (calls fun j => lookup fun y l => q (j.2 l) y) E fun _ => dec)
    {a : Y → L.Label ν Ω ι → F2} (ha : a ∈ key _ ψ) (m : Mask b Ω ι ρ → F2) (r : L.Coin ν Ω ι ρ → F2) (y : Y) :
    L.maskedDecode sharing q ψ E dec i₀ (hint q ψ E i₀ m y) (L.maskedView sharing q ψ E i₀ a m r y) = a y := by
  rw [maskedDecode, decode_hint i₀ hE]
  refine (L.decode_view sharing hE (maskedEntry_eq i₀ hE m y) (knownEntry_eq i₀ m y) _ r).trans (funext fun i => ?_)
  rw [Complexity.add_add_cancel_right]
  exact table_apply (ha i) y

section Depth

variable {X : Type} {S : Set (X → F2)} (hp : 4 * b ^ 2 ≤ p) (hν : ν ≤ 2 ^ p) (hT : EncoderDepth E T)

include hp hν hT

theorem maskedView_depth {a : X → Y → L.Label ν Ω ι → F2} {m : X → Mask b Ω ι ρ → F2} {r : X → L.Coin ν Ω ι ρ → F2}
    (ha : ∀ y i, HasDepth S 0 fun z => a z y i) (hm : ∀ c, HasDepth S 0 fun z => m z c)
    (hr : ∀ c, HasDepth S 0 fun z => r z c) (y : Y) (j : L.Result ν Ω K (Input ι ρ)) :
    HasDepth S (T + 7 * p + 5) fun z => L.maskedView sharing q ψ E i₀ (a z) (m z) (r z) y j := by
  have hb : b ≤ p := by have := L.add_rest; omega
  have values (t i) : HasDepth S 2 fun z => table ψ (a z · i) (t + flipOf i₀ (m z)) :=
    HasDepth.select_bit (f := fun flip z => table ψ (a z · i) (t + flip)) (hm _) fun _ => .table ψ (ha · i) _
  have strings := L.strings_depth sharing hp hν values fun c => (hr c).mono (Nat.zero_le 2)
  have entries (l β ζ) := mix_depth q ψ hb hT (fun j c γ => masks_depth i₀ hb hm j (selector · · c γ))
    (fun ξ => (hm (.inr (.inr ξ))).mono (Nat.zero_le _)) (strings l β ζ)
  exact (L.view_depth (entry := fun z => maskedEntry q ψ E i₀ (m z)) (e := 2 + 2 * p + T + 2 * p + 3) hp
    (fun ω => ((HasDepth.const (q ω y)).add (hm (.inl ω))).mono (by omega))
    (fun l β ζ pos => (strings l β ζ pos).mono (by omega)) entries j).mono (by omega)

/-- The decoder runs the given encoder, on the opened strings, and then the given decoder. -/
theorem maskedDecode_depth (hD : HasMapDepth dec D) {h : X → Hint b Ω K → F2} {w : X → L.Result ν Ω K (Input ι ρ) → F2}
    (hh : ∀ j, HasDepth S 0 fun z => h z j) (hw : ∀ j, HasDepth S 0 fun z => w z j) (i : L.Label ν Ω ι) :
    HasDepth S (T + D + 9 * p + 6) fun z => L.maskedDecode sharing q ψ E dec i₀ (h z) (w z) i := by
  have hb : b ≤ p := by have := L.add_rest; omega
  have entries (l β o) := mix_depth q ψ hb hT (str := fun z => L.openedString (w z) l β o)
    (fun _ _ _ => HasDepth.const 0) (fun ξ => hh (.inr (.inr ξ))) fun _ => hw _
  have wanted := L.unstack_depth (entry := fun z => knownEntry q ψ E (h z)) hp
    (fun ω => (hh (.inl ω)).mono (Nat.zero_le _)) (fun j => (hw j).mono (Nat.zero_le _)) entries
  exact (L.decode_depth sharing (e := 0 + T + 2 * p + 3 + 3 * p + 1 + D) hp hν
    (fun ω => (hh (.inl ω)).mono (Nat.zero_le _)) ((hD.apply (fun j => hh (.inr (.inl j))) i₀).mono (by omega))
    (fun j => (hw j).mono (Nat.zero_le _)) (fun l β u => hD.apply (wanted l β u)) i).mono (by omega)

end Depth

/-- The hints determine the masks, and for fixed masks the stack determines the other coins. -/
theorem isEncoding_masked [Finite Ω] [Finite K] [Finite ι] [Finite ρ]
    (hE : IsEncoding (key ι ψ) (calls fun j => lookup fun y l => q (j.2 l) y) E fun _ => dec) :
    IsEncoding (key (L.Label ν Ω ι) ψ)
      (both (calls (hintCall (b := b) (K := K) q)) (L.shiftCalls q ν K (Input ι ρ) fun σ => affineWeights (L.spot σ)))
      (fun a (r : Mask b Ω ι ρ ⊕ L.Coin ν Ω ι ρ → F2) y => Sum.elim (hint q ψ E i₀ (fun c => r (.inl c)) y)
        (L.maskedView sharing q ψ E i₀ a (fun c => r (.inl c)) (fun c => r (.inr c)) y))
      fun _ w => L.maskedDecode sharing q ψ E dec i₀ (fun j => w (.inl j)) fun j => w (.inr j) where
  card_coins := by
    have masks : Nat.card (Mask b Ω ι ρ) = Nat.card (Hint b Ω K) := by simp only [Nat.card_sum, hE.card_coins]
    rw [Nat.card_sum (α := Mask b Ω ι ρ), Nat.card_sum (α := Hint b Ω K), ← L.card_coin hE.card_coins, masks,
      add_left_comm]
  mem a _ r := by
    simp only [both, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, maskedView, maskedEntry]
    exact ⟨hint_mem i₀ hE fun c => r (.inl c), L.view_mem q (fun ω => r (.inl (.inl ω))) (cell_mix q ψ E L _ _) _⟩
  correct a ha r y := L.maskedDecode_maskedView sharing i₀ hE ha (fun c => r (.inl c)) (fun c => r (.inr c)) y
  injective a _ y r r' same := by
    obtain ⟨hints, views⟩ := Sum.elim_eq_iff.1 same
    have masks := masks_determined i₀ hE hints
    rw [masks] at views
    have coins := L.coins_determined sharing hE (maskedEntry_eq i₀ hE (fun c => r' (.inl c)) y)
      (knownEntry_eq i₀ (fun c => r' (.inl c)) y) _ views
    exact funext (Sum.rec (congrFun masks) (congrFun coins))

include i₀ in
/-- An encoding of a key by lookups of arity `b` gives an encoding of a longer key by hints and shift calls. -/
theorem encodes_by_shifts [Finite Ω] [Finite K] [Finite ι] [Finite ρ] (hp : 4 * b ^ 2 ≤ p)
    (hE : IsEncoding (key ι ψ) (calls fun j => lookup fun y l => q (j.2 l) y) E fun _ => dec) (hT : EncoderDepth E T)
    (hD : HasMapDepth dec D) :
    Encodes (key (L.Label (2 ^ p) Ω ι) ψ)
      (both (calls (hintCall (b := b) (K := K) q))
        (L.shiftCalls q (2 ^ p) K (Input ι ρ) fun σ => affineWeights (L.spot σ)))
      (T + 7 * p + 5) (T + D + 9 * p + 6) := by
  obtain ⟨sharing⟩ := L.nonempty_sharing hp
  have hb : b ≤ p := by have := L.add_rest; omega
  refine ⟨Mask b Ω ι ρ ⊕ L.Coin (2 ^ p) Ω ι ρ, inferInstance, _, _, L.isEncoding_masked sharing i₀ hE, ?_, fun i => ?_⟩
  · rintro y (j | j) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · exact (hint_depth q ψ i₀ hb hT (fun c => HasDepth.coin (Sum.inl c)) y j).mono (by omega)
    · exact L.maskedView_depth sharing i₀ hp le_rfl hT HasDepth.argument (fun c => HasDepth.coin (Sum.inl c))
        (fun c => HasDepth.coin (Sum.inr c)) y j
  · exact L.maskedDecode_depth sharing i₀ hp le_rfl hT hD (fun j => HasDepth.coord (Sum.inl j))
      (fun j => HasDepth.coord (Sum.inr j)) i

end RandomizedEncodings.Stacking.Layout
