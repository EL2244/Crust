import EKEM.Scheme.Graph

/-! # Joining two codes

Bob's spaces do not change if each code is masked along with its half, or if both are scrambled on the first block. -/

noncomputable section
namespace EKEM
open Module Finset

variable {C C' D D' : Padded} {A A' B B' : Finset (Fin n)}

theorem mem_pairs {p : (Word × F) × Word × F} : p ∈ pairs C A C' A' ↔
    p.1 ∈ C ∧ p.2 ∈ C' ∧ p.1.1 ∈ vanishing Aᶜ ∧ p.2.1 ∈ vanishing A'ᶜ ∧ block₁ p.1.1 = block₁ p.2.1 := by
  have outside (A : Finset (Fin n)) (c) : (∀ i ∉ A, positions c i = 0) ↔ c ∈ vanishing Aᶜ := by simp [mem_vanishing]
  let S : Set ((Word × F) × Word × F) :=
    {p | p.1 ∈ C ∧ p.2 ∈ C' ∧ p.1.1 ∈ vanishing Aᶜ ∧ p.2.1 ∈ vanishing A'ᶜ ∧ block₁ p.1.1 = block₁ p.2.1}
  have eq : pairs C A C' A' = Submodule.span F S := by
    unfold pairs
    refine congrArg _ (Set.ext fun p => ?_)
    exact Iff.rfl.and (Iff.rfl.and ((outside A p.1.1).and ((outside A' p.2.1).and Iff.rfl)))
  rw [eq]
  exact mem_span_of_closed (S := S) ⟨C.zero_mem, C'.zero_mem, Submodule.zero_mem _, Submodule.zero_mem _, rfl⟩
    (fun _ ⟨a, b, c, d, e⟩ _ ⟨a', b', c', d', e'⟩ =>
      ⟨C.add_mem a a', C'.add_mem b b', Submodule.add_mem _ c c', Submodule.add_mem _ d d', congrArg₂ (· + ·) e e'⟩)
    fun x _ ⟨a, b, c, d, e⟩ =>
      ⟨C.smul_mem x a, C'.smul_mem x b, Submodule.smul_mem _ x c, Submodule.smul_mem _ x d, congrArg (x • ·) e⟩

theorem isLinear_shown : IsLinearMap F fun p : (Word × F) × Word × F => ((block₂ p.1.1, block₂ p.2.1), p.1.2 - p.2.2) :=
  ⟨fun _ _ => Prod.ext rfl (add_sub_add_comm ..), fun _ _ => Prod.ext rfl (smul_sub ..).symm⟩

theorem mem_join {y y' : Block} {τ : F} : ((y, y'), τ) ∈ join C A C' A' ↔
    ∃ p ∈ pairs C A C' A', block₂ p.1.1 = y ∧ block₂ p.2.1 = y' ∧ p.1.2 - p.2.2 = τ := by
  simp only [join, mem_image isLinear_shown, Prod.mk.injEq, and_assoc]

theorem swap_mem_join {y y' : Block} {τ : F} (h : ((y, y'), τ) ∈ join C A C' A') : ((y', y), -τ) ∈ join C' A' C A := by
  obtain ⟨p, hp, rfl, rfl, rfl⟩ := mem_join.1 h
  obtain ⟨a, b, c, d, e⟩ := mem_pairs.1 hp
  exact mem_join.2 ⟨p.swap, mem_pairs.2 ⟨b, a, d, c, e.symm⟩, rfl, rfl, (neg_sub ..).symm⟩

/-! ## Changes that the pairs follow -/

theorem pairs_map (φ φ' : Word × F →ₗ[F] Word × F) (hA : ∀ c, (φ c).1 ∈ vanishing Bᶜ ↔ c.1 ∈ vanishing Aᶜ)
    (hA' : ∀ c, (φ' c).1 ∈ vanishing B'ᶜ ↔ c.1 ∈ vanishing A'ᶜ)
    (block : ∀ c c', block₁ (φ c).1 = block₁ (φ' c').1 ↔ block₁ c.1 = block₁ c'.1) :
    pairs (C.map φ) B (C'.map φ') B' = (pairs C A C' A').map (φ.prodMap φ') := by
  refine Submodule.ext fun ⟨d, d'⟩ => mem_pairs.trans ⟨?_, ?_⟩
  · rintro ⟨⟨c, hc, (rfl : φ c = d)⟩, ⟨c', hc', (rfl : φ' c' = d')⟩, h⟩
    exact ⟨(c, c'), mem_pairs.2 ⟨hc, hc', by simpa only [hA, hA', block] using h⟩, rfl⟩
  · rintro ⟨p, hp, ⟨⟩⟩
    obtain ⟨hc, hc', h⟩ := mem_pairs.1 hp
    exact ⟨⟨_, hc, rfl⟩, ⟨_, hc', rfl⟩, (hA _).2 h.1, (hA' _).2 h.2.1, (block ..).2 h.2.2⟩

theorem regular_iff_of_map {φ φ' : Word × F →ₗ[F] Word × F}
    (eq : pairs D B D' B' = (pairs C A C' A').map (φ.prodMap φ')) (inj : Function.Injective φ)
    (inj' : Function.Injective φ') (block : ∀ c, block₂ (φ c).1 = 0 ↔ block₂ c.1 = 0)
    (block' : ∀ c, block₂ (φ' c).1 = 0 ↔ block₂ c.1 = 0) : Regular D B D' B' ↔ Regular C A C' A' := by
  have both : Function.Injective (φ.prodMap φ') := fun _ _ h =>
    Prod.ext (inj (congrArg (·.1) h)) (inj' (congrArg (·.2) h))
  rw [Regular, Regular, eq, Submodule.finrank_map_of_injective both]
  refine and_congr_right' ⟨fun h p hp a b => both ((h _ ⟨p, hp, rfl⟩ ((block _).2 a) ((block' _).2 b)).trans
    (LinearMap.map_zero _).symm), ?_⟩
  rintro h _ ⟨p, hp, rfl⟩ a b
  rw [h p hp ((block _).1 a) ((block' _).1 b), LinearMap.map_zero]

/-! ## Masks and isometries -/

theorem image_eq_map_of {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] {f : V → W}
    {φ : V →ₗ[F] W} {C : Submodule F V} (h : ∀ v, f v = φ v) : image f C = C.map φ := by
  rw [show f = ⇑φ from funext h, image_eq_map]

section Move
variable {g g' : Mask n} (a b b' : Isometries Block)
  (hA : ∀ i, g.perm i ∈ B ↔ i ∈ A) (hA' : ∀ i, g'.perm i ∈ B' ↔ i ∈ A')

theorem move_eq_map (g : Mask n) (C : Padded) : move g a b C = C.map ((wordIsometry g a b).linear.prodMap .id) := by
  unfold move
  apply image_eq_map_of
  exact fun _ => rfl

include hA in
theorem wordIsometry_mem_vanishing (c : Word) : wordIsometry g a b c ∈ vanishing Bᶜ ↔ c ∈ vanishing Aᶜ := by
  rw [mem_vanishing, g.perm.surjective.forall]
  exact forall_congr' fun i => by cases h : g.negates i <;> simp [positions, Mask.apply_perm, hA, h]

include hA hA'

theorem pairs_move : pairs (move g a b C) B (move g' a b' C') B' = (pairs C A C' A').map
    (((wordIsometry g a b).linear.prodMap .id).prodMap ((wordIsometry g' a b').linear.prodMap .id)) := by
  rw [move_eq_map, move_eq_map]
  exact pairs_map _ _ (fun c => wordIsometry_mem_vanishing a b hA c.1)
    (fun c => wordIsometry_mem_vanishing a b' hA' c.1)
    fun _ _ => a.injective.eq_iff

theorem regular_move : Regular (move g a b C) B (move g' a b' C') B' ↔ Regular C A C' A' :=
  regular_iff_of_map (pairs_move a b b' hA hA') ((wordIsometry ..).injective.prodMap Function.injective_id)
    ((wordIsometry ..).injective.prodMap Function.injective_id) (fun _ => b.apply_eq_zero _) fun _ => b'.apply_eq_zero _

theorem mem_join_move {y y' : Block} {τ : F} :
    ((b y, b' y'), τ) ∈ join (move g a b C) B (move g' a b' C') B' ↔ ((y, y'), τ) ∈ join C A C' A' := by
  rw [mem_join, mem_join, pairs_move a b b' hA hA']
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h, h', pad⟩
    exact ⟨p, hp, b.injective h, b'.injective h', pad⟩
  · rintro ⟨p, hp, rfl, rfl, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, rfl, rfl, rfl⟩

end Move

theorem move_one (C : Padded) : move 1 id id C = C := (image_eq_map .id C).trans (Submodule.map_id C)

/-! ## The message -/

/-- The change of the pad that carries the message. -/
def messageMap (K : Message) : Word × F →ₗ[F] Word × F :=
  (LinearMap.fst F _ _).prod (.snd F _ _ - form.flip (messageVector K) ∘ₗ secondBlock ∘ₗ .fst F _ _)

theorem messageMap_apply (K : Message) (c : Word × F) :
    messageMap K c = (c.1, c.2 - form (block₂ c.1) (messageVector K)) := rfl

theorem withMessage_eq_map (K : Message) (C : Padded) : withMessage K C = C.map (messageMap K) :=
  image_eq_map (messageMap K) C

theorem mem_withMessage {K : Message} {c : Word × F} :
    c ∈ withMessage K C ↔ (c.1, c.2 + form (block₂ c.1) (messageVector K)) ∈ C := by
  rw [withMessage_eq_map]
  exact ⟨by rintro ⟨d, hd, rfl⟩; simpa [messageMap_apply], fun h => ⟨_, h, by simp [messageMap_apply]⟩⟩

theorem withMessage_withMessage (K K' : Message) (C : Padded) :
    withMessage K (withMessage K' C) = withMessage (K + K') C :=
  Submodule.ext fun c => by simp only [mem_withMessage, isLinear_messageVector.1, map_add, add_assoc]

theorem withMessage_withPad (K : Message) (C : Submodule F Word) (θ : Word) :
    withMessage K (withPad C θ) = withPad C (θ - (0, 0, messageVector K)) := Submodule.ext fun c => by
  have : form ((0, 0, messageVector K) : Word) c.1 = form (block₂ c.1) (messageVector K) := by
    rw [form_comm, form_prod, form_prod c.1.2, map_zero, map_zero, zero_add, zero_add]
  rw [mem_withMessage, mem_withPad, mem_withPad, map_sub, LinearMap.sub_apply, this, eq_sub_iff_add_eq]

theorem IsSelfDual.withMessage (h : IsSelfDual C) (K : Message) : IsSelfDual (withMessage K C) := by
  obtain ⟨C, θ, hC, rfl⟩ := h
  exact ⟨C, _, hC, withMessage_withPad ..⟩

theorem withMessage_move (K : Message) (g : Mask n) (a : Isometries Block) (C : Padded) :
    withMessage K (move g a id C) = move g a id (withMessage K C) := Submodule.ext fun _ =>
  mem_withMessage.trans <| (mem_move_isometries (a₂ := 1)).trans <|
    .symm <| (mem_move_isometries (a₂ := 1)).trans mem_withMessage

theorem regular_withMessage (K : Message) : Regular C A (withMessage K C') A' ↔ Regular C A C' A' := by
  have := pairs_map (C := C) (C' := C') (A := A) (A' := A') .id (messageMap K) (fun _ => .rfl) (fun _ => .rfl)
    fun _ _ => .rfl
  rw [Submodule.map_id, ← withMessage_eq_map] at this
  refine regular_iff_of_map this Function.injective_id (fun c c' h => ?_) (fun _ => .rfl) fun _ => .rfl
  obtain ⟨word, pad⟩ := Prod.mk.inj ((messageMap_apply ..).symm.trans (h.trans (messageMap_apply ..)))
  exact Prod.ext word (by simpa [word] using pad)

/-! ## The spaces of a ciphertext -/

/-- A ciphertext computed from masked codes, scrambled alike on the first block, is one for the original codes. -/
theorem makeSpaces_move {g₀ g₁ : Mask n} (a : Isometries Block) (C₀ C₁ : Padded) {J I J' I' : Finset (Fin n)}
    (hJ : ∀ i, g₁.perm i ∈ J' ↔ i ∈ J) (hI : ∀ i, g₀.perm i ∈ I' ↔ i ∈ I) (K : Message) :
    makeSpaces (move g₀ a id C₀) (move g₁ a id C₁) J' I' K = makeSpaces C₀ C₁ J I K := by
  have join_eq {g g' : Mask n} {A A' B B' C C'} (hA : ∀ i, g.perm i ∈ B ↔ i ∈ A) (hA' : ∀ i, g'.perm i ∈ B' ↔ i ∈ A') :
      join (move g a id C) B (move g' a id C') B' = join C A C' A' ∧
        (Regular (move g a id C) B (move g' a id C') B' ↔ Regular C A C' A') :=
    ⟨Submodule.ext fun ((_, _), _) => mem_join_move a 1 1 hA hA', regular_move a 1 1 hA hA'⟩
  have hJ' (i) : g₁.perm i ∈ J'ᶜ ↔ i ∈ Jᶜ := by simp [hJ]
  have hI' (i) : g₀.perm i ∈ I'ᶜ ↔ i ∈ Iᶜ := by simp [hI]
  unfold makeSpaces
  rw [withMessage_move, (join_eq hJ hI).1, (join_eq hJ' hI').1, (join_eq hJ hJ').1, (join_eq hJ hI).2,
    (join_eq hJ hJ').2]

/-- Changing the pad of the first code by a message has the same effect as adding that message. -/
theorem makeSpaces_withMessage (C₀ C₁ : Padded) (J I : Finset (Fin n)) (K K' : Message) :
    makeSpaces (withMessage K' C₀) C₁ J I K = makeSpaces C₀ C₁ J I (K + K') := by
  unfold makeSpaces
  rw [withMessage_withMessage, regular_withMessage]

end EKEM
