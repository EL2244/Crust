import RandomWiring.Fault.Collision
import RandomWiring.Fault.Defs
import RandomWiring.Fault.Universal

/-!
# The fault (Proposition 11.5)

The trees of a gadget evaluate a formula (`Trees`), and its double path lets the value show only if a guess for the
target is wrong (`Comparison`). Together they give a *local collision*: a difference that is added at the bottom of the
window and, if the guess is right, is cancelled by another at the top. Each word of these differences depends only on a
sum of two input bits of the formula.

We apply this to a universal formula, whose input is the description of a function `ψ` and an argument `p`. Each of
those words is then a function of `ψ` plus a function of `p`. The fault supplies the first summand at the bottom of the
window and cancels it at the top. The side wires supply the second.
-/

noncomputable section
namespace RandomWiring
open Complexity Cryptography Network

variable {F : Type} [Words F] {a h H ℓ μ : ℕ} {route : Route a}

/-- A gadget of height `O(e)` gives a local collision for every formula of depth `e`, whatever its key words are. -/
theorem gadget_gives_local_collision {S : Equiv.Perm F} {M : Matrix (Fin a) (Fin a) F} (admissible : Admissible S M) :
    ∃ (route : Route a) (C : ℕ), ∀ (h H : ℕ) (W : Wiring a h) (G : Gadget W route H) (Ω : Type) [Bits Ω] (Φ : Ω → F2)
      (e ℓ : ℕ) (κ : RoundKeys F a h), HasDepth e Φ → C * (e + 1) ≤ H →
      Nonempty (LocalCollision ⟨S, M, W⟩ G ℓ (G.keys ℓ κ) Φ) := by
  obtain ⟨C, evaluates⟩ := trees_evaluate_formulas admissible
  obtain ⟨route, compares⟩ := double_path_compares admissible
  refine ⟨route, 4 * C + 4, fun h H W G Ω _ Φ e ℓ κ depth tall => ?_⟩
  obtain ⟨comparison⟩ := compares h W G.path (G.keys ℓ κ)
  let N : Network F a h := ⟨S, M, W⟩
  have mds : IsMDS N.M := admissible.mds
  have room : 4 * (C * (e + 1)) + 4 ≤ H := by rw [Nat.add_mul, Nat.mul_assoc] at tall; omega
  obtain ⟨trail⟩ : Nonempty (Trail N G (G.keys ℓ κ) Φ) := exists_trail mds G comparison (evaluates Ω e Φ depth) room
  exact Trail.localCollision (N := N) mds trail

/-! ## Splitting a local collision between the fault and the side wires -/

namespace LocalCollision
variable {Z X : Type} [Bits Z] [Bits X] {N : Network F a h} {G : Gadget N.W route H} {key : Position a h → F}
  {Φ : Z × X → F2} (L : LocalCollision N G ℓ key Φ) (z₀ : Z) (p₀ : X)

/-- The difference in the round keys that changes the first half of the input from `z₀` to `z`. -/
def difference (z : Z) : RoundKeys F a h := fun i =>
  if i = ℓ then L.bottom (z, p₀) + L.bottom (z₀, p₀) else if i = ℓ + H then L.top (z, p₀) + L.top (z₀, p₀) else 0

theorem difference_self : L.difference z₀ p₀ z₀ = 0 := by
  funext i
  simp [difference, LinearBits.add_self]

theorem difference_eq_zero (z : Z) (i : ℕ) (first : i ≠ ℓ) (last : i ≠ ℓ + H) : L.difference z₀ p₀ z i = 0 := by
  rw [difference, ite_eq_right first, ite_eq_right last]

/-- Let the side wires hold a guess `b` and the second half `p` of the input. Then two differences give the same
ciphertext if and only if the formula has the same value for both, or the guess is right. -/
theorem encrypt_eq_iff (mds : IsMDS N.M) {r : ℕ} (fits : ℓ + H ≤ r) {κ : RoundKeys F a h} (keys : G.keys ℓ κ = key)
    {x : State F a h} {b : F} {p : X}
    (sides : ∀ v ∈ G.bottom.sides, N.encrypt κ ℓ x v = (L.guess b + L.bottom (z₀, p)) v) (z z' : Z) :
    N.encrypt (κ + L.difference z₀ p₀ z) r x = N.encrypt (κ + L.difference z₀ p₀ z') r x ↔
      Φ (z, p) = Φ (z', p) ∨ b = N.encrypt κ ℓ x G.bottom.target := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le fits
  have pos : 0 < H := by have := G.eight_le; omega
  have window (z) : N.encrypt (κ + L.difference z₀ p₀ z) (ℓ + H + t) x = N.rounds κ (ℓ + H) t
      (N.rounds κ ℓ H (N.encrypt κ ℓ x + L.bottom (z₀, p) + L.bottom (z, p)) + L.top (z, p) + L.top (z₀, p)) := by
    have bottom : L.difference z₀ p₀ z ℓ = L.bottom (z₀, p) + L.bottom (z, p) := by
      refine (ite_eq_left rfl).trans (funext fun v => ?_)
      simp only [Pi.add_apply, (L.onTwoBits_bottom v).split z z₀ p p₀]
      grobner
    have top : L.difference z₀ p₀ z (ℓ + H) = L.top (z, p) + L.top (z₀, p) := by
      refine ((ite_eq_right (by omega)).trans (ite_eq_left rfl)).trans (funext fun v => ?_)
      simp only [Pi.add_apply, (L.onTwoBits_top v).split z z₀ p p₀]
      grobner
    rw [encrypt_add_fault pos (L.difference_eq_zero z₀ p₀ z), bottom, top]
    simp only [add_assoc]
  rw [window, window, rounds_eq_iff mds, add_left_inj, L.collides κ keys b _ fun v side => by
    rw [Pi.add_apply, sides v side, Pi.add_apply, LinearBits.add_add_cancel_right]]
  rw [Pi.add_apply, L.bottom_target, add_zero]

end LocalCollision

/-! ## The switch -/

open Classical in
/-- The product of `ψ` with one more input bit, which the idle side wires set to 0. A function `ψ` that does not have
depth `e` counts as zero. -/
def switched (e : ℕ) (ψ : Str μ → F2) (ζ : F2 × Str μ) : F2 := if HasDepth e ψ then ζ.1 * ψ ζ.2 else 0

theorem hasDepth_switched (e : ℕ) (ψ : Str μ → F2) : HasDepth (e + 1) (switched e ψ) := by
  by_cases depth : HasDepth e ψ
  · exact ((HasDepth.of_isProj IsProj.id.fst).mul (depth.comp_proj IsProj.id.snd)).congr fun _ => ite_eq_left depth
  · exact (HasDepth.const 0).congr fun _ => ite_eq_right depth

/-- A local collision for the universal formula is a fault with a switch. -/
theorem LocalCollision.exists_fault {N : Network F a h} {G : Gadget N.W route H} {key : Position a h → F} {e r : ℕ}
    (L : LocalCollision N G ℓ key fun w : Description (Str μ → F2) × F2 × Str μ => switched e w.1.val w.2)
    (mds : IsMDS N.M) (pos : 1 ≤ μ) (fits : ℓ + H ≤ r) :
    ∃ f : Fault F a h μ, (∀ κ, G.keys ℓ κ = key → f.Works N r ℓ e G.bottom κ) ∧
      (∀ ψ i, i ≠ ℓ → i ≠ ℓ + H → f.Δ ψ i = 0) ∧
      ∀ b v, ∃ i j, ∀ p p' : Str μ, p i = p' i → p j = p' j → f.side b p v = f.side b p' v := by
  let never : Description (Str μ → F2) := ⟨fun _ => 0⟩
  let always : Description (Str μ → F2) := ⟨fun _ => 1⟩
  let fault : Fault F a h μ :=
    { Δ := fun ψ => L.difference never 0 ⟨ψ⟩
      side := fun b p => L.guess b + L.bottom (never, 1, p)
      idle := L.guess 0 + L.bottom (never, 0, 0) }
  refine ⟨fault, fun κ keys => ⟨fun x sides ψ _ => ?idle, fun x b p sides => ?shows⟩,
    fun ψ => L.difference_eq_zero never 0 ⟨ψ⟩, fun b v => ?two_bits⟩
  case idle =>
    simpa only [fault, L.difference_self, add_zero] using
      (L.encrypt_eq_iff never 0 mds fits keys sides ⟨ψ⟩ never).2 (.inl (by simp [switched]))
  case shows =>
    have same := L.encrypt_eq_iff never 0 mds fits keys sides
    have fault_free (z) := same z never
    simp only [L.difference_self, add_zero] at fault_free
    refine ⟨N.encrypt (κ + L.difference never 0 always) r x - N.encrypt κ r x, ?_, fun ψ depth => ?_⟩
    · rw [sub_eq_zero, fault_free]
      simp [switched, never, always, HasDepth.const]
    split_ifs with value
    · rw [add_sub_cancel]
      exact (same _ _).2 (.inl (by simp [switched, always, HasDepth.const, depth, value]))
    · rw [add_zero]
      exact (fault_free _).2 (.inl (by simp [switched, never, F2.ne_one_iff.1 value]))
  case two_bits =>
    have one_bit {f} (hf : f ∈ inputs (Description (Str μ → F2) × F2 × Str μ)) :
        ∃ i, ∀ p p' : Str μ, p i = p' i → f (never, 1, p) = f (never, 1, p') := by
      rcases hf with ⟨_ | _ | ⟨i, _⟩, rfl⟩ | ⟨c, rfl⟩
      exacts [⟨⟨0, pos⟩, fun _ _ _ => rfl⟩, ⟨⟨0, pos⟩, fun _ _ _ => rfl⟩, ⟨i, fun _ _ same => same⟩,
        ⟨⟨0, pos⟩, fun _ _ _ => rfl⟩]
    obtain ⟨f, hf, g, hg, determined⟩ := L.onTwoBits_bottom v
    obtain ⟨i, hi⟩ := one_bit hf
    obtain ⟨j, hj⟩ := one_bit hg
    exact ⟨i, j, fun p p' first second =>
      congrArg (L.guess b v + ·) (determined (congrArg₂ (· + ·) (hi p p' first) (hj p p' second)))⟩

/-- **Proposition 11.5.** A gadget of height `C e` carries a fault whose switch is any function of depth `e`. -/
theorem gadget_carries_faults {S : Equiv.Perm F} {M : Matrix (Fin a) (Fin a) F} (admissible : Admissible S M) :
    ∃ (route : Route a) (C : ℕ), ∀ (h H : ℕ) (W : Wiring a h) (G : Gadget W route H) (r ℓ μ e : ℕ),
      1 ≤ μ → μ ≤ 2 ^ e → 1 ≤ e → C * e ≤ H → ℓ + H ≤ r → Nonempty (Faults ⟨S, M, W⟩ r ℓ H μ e G.bottom) := by
  obtain ⟨route, C, collision⟩ := gadget_gives_local_collision admissible
  refine ⟨route, C * 13, fun h H W G r ℓ μ e pos short e_pos tall fits => ?_⟩
  have universal := hasDepth_universal (X := F2 × Str μ) (k := e + 1) (by simp; omega) _ _ (hasDepth_switched e)
  -- Choose one fault for each list of key words inside the gadget.
  have collision (key : Set.range (G.keys (F := F) ℓ)) : Nonempty (LocalCollision ⟨S, M, W⟩ G ℓ key.1
      fun w : Description (Str μ → F2) × F2 × Str μ => switched e w.1.val w.2) := by
    obtain ⟨_, κ, rfl⟩ := key
    refine collision h H W G _ _ _ ℓ κ universal (le_trans ?_ tall)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left C (by omega)
  choose fault works zero two_bits using fun key => (collision key).some.exists_fault admissible.mds pos fits
  refine ⟨{
    fault := fun κ => fault ⟨G.keys ℓ κ, κ, rfl⟩
    works := fun κ => works _ κ rfl
    Δ_eq_zero := fun κ => zero _
    two_bits := fun κ => two_bits _
    inner := ((G.nodes.filter fun y => G.round y < H) ×ˢ Finset.univ).image fun v => (ℓ + G.round v.1, v)
    inner_level := fun w mem => ?level
    fault_congr := fun κ κ' agree => congrArg fault (Subtype.ext (funext fun v => ?keys))
    card_inner := ?_
    card_wires := ?_ }⟩
  case level =>
    obtain ⟨v, written, rfl⟩ := Finset.mem_image.1 mem
    obtain ⟨node, inside⟩ := Finset.mem_filter.1 (Finset.mem_product.1 written).1
    exact ⟨Nat.lt_add_of_pos_right (G.round_mem _ node).1, Nat.add_lt_add_left inside ℓ⟩
  case keys =>
    show G.keys ℓ κ v = G.keys ℓ κ' v
    unfold Gadget.keys
    split_ifs with inside
    · exact agree (ℓ + G.round v.1, v) (Finset.mem_image.2 ⟨v, by simpa using inside, rfl⟩)
    · rfl
  all_goals
    refine Finset.card_image_le.trans (le_trans ?_ G.small)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right a (Finset.card_filter_le _ _)

end RandomWiring
