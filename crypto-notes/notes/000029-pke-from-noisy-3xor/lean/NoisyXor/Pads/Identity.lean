import NoisyXor.Levels
import NoisyXor.Pads.Remainder
import ThreeXors.Pads

/-! # The identity for one round (Lemma 8.7)

This is the two-part decomposition of Three XORs, stopped one step early. That paper goes on to spend one term on each
value of the address `ζ`. We keep the address, since the next round will read a new matrix there. -/

noncomputable section
namespace NoisyXor.Pads
open Finset Filter Pke Pke.Keys Pke.BiasedNoise.Node Pke.Halving Pke.Halving.GameStep

variable {K l T m a Q B : ℕ}

/-- From one lookup to `K` of them. Each of `Q` teams of blocks halves the degree, and adds `m` bits to the address. -/
theorem many_lookups (hT : 0 < T) (hK : K < 2 ^ Q) (one : LookupMatrices.FMerge K l T m (2 ^ a) (2 ^ a))
    (hB : Q + (Q + 1) * K * (a + Q + 1) + K * (a + T + 3) ≤ B) :
    ∃ (ζ : (Fin K → V l) → (Pl (Q + 1) T → V l) → Fin (Q + 1) → V m)
      (φ : Fin (2 ^ B) → (Fin K → V l) → (Pl (Q + 1) T → V l) → F2), ∀ S : V l → (Pl (Q + 1) T → V l) → F2,
    ∃ (W : Fin (2 ^ B) → (Fin (Q + 1) → V m) → (Pl (Q + 1) T → V l) → F2)
      (h : Fin (2 ^ B) → Pl (Q + 1) T → (Fin K → V l) → (Pl (Q + 1) T → V l) → F2),
      (∀ ι i p, Ignores i (h ι i p)) ∧
      ∀ p y, ∏ a, S (p a) y = (∑ r, φ r p y * W r (ζ p y) y) + ∑ ι, ∏ i, h ι i p y := by
  classical
  obtain ⟨ζ, c, d, hζ⟩ := one
  obtain ⟨monomial, -, expand⟩ := Fil.expand (ζ := ζ) (c := c) (N := Q + 1) (n := Q + 1)
    ((lists (a := a) (K := K) le_rfl).trans (two_pow_le (b := B) (by omega)))
  let address (x : Pt K l (Q + 1) T → F2) : Fin (Q + 1) → V m := fun q => vw ζ q x
  refine ⟨fun p y => address (enc p y), fun r p y => mon c (monomial r) (enc p y), fun S => ?_⟩
  choose v hv hη using fun l => GameStep.round hζ S 0 (e := 0) (Fil.const 1) l
  simp only [one_mul] at hη
  have start := startSt _ _ _ (gH K l) (fun l => v l + leaf S l) v (Fil ζ c 1) Fil.graded hv fun b => ∏ a, b a
  obtain ⟨simple, products, rest⟩ := roundsSt _ _ _ (gH K l) (fun l => v l + leaf S l)
    (fun q => Fil ζ c (q + 1) ((q + 1) * K)) Q (2 ^ ((Q + 1) * K * (a + Q + 1)) * (4 * (T * 2 ^ a)) ^ K)
    (fun _ => Fil.const 0) (fun _ _ _ h h' => h.add h')
    (fun q hq σ hσ k M hM => by
      have := step hζ S halveSt (Nat.mul_pos hT (Nat.two_pow_pos a)) ⟨q + 1, by omega⟩ (Nat.le_add_left 1 q)
        (lists (Nat.mul_le_mul_right K (show q + 1 ≤ Q + 1 by omega))) hσ hv hη M hM
      rwa [show (q + 1) * K + K = (q + 1 + 1) * K by ring] at this)
    (by rwa [Fintype.card_fin]) _ (by simpa only [Fintype.card_fin, zero_add, one_mul] using start)
  rw [Fintype.card_fin] at products
  obtain ⟨h, blind, simple_eq⟩ := (products.mono (count.trans (two_pow_le hB))).exists_fin
  obtain ⟨W₀, determined, sum⟩ := expand _ rest
  choose W hW using fun r => factor (fun x : Pt K l (Q + 1) T → F2 => (address x, gY x)) _ fun x x' e =>
    determined r x x' (congrArg Prod.snd e) fun q _ => congrFun (congrArg Prod.fst e) q
  refine ⟨fun r ξ y => W r (ξ, y), fun ι i p y => h ι i (enc p y), fun ι i p y y' same => blind ι i _ _ fun c hc => ?_,
    fun p y => ?_⟩
  · rcases c with c | ⟨j, b⟩
    · rfl
    · exact congrFun (same j fun e => hc (e ▸ mem_image.2 ⟨b, mem_univ _, rfl⟩)) b
  · have at_point := sum (enc p y)
    rw [simple_eq, Pi.add_apply, Finset.sum_apply] at at_point
    simp only [Finset.prod_apply, hW, Pi.add_apply, add_add_cancel_left] at at_point
    exact (add_add_cancel_right ..).symm.trans (congrArg (· + _) at_point)

theorem exists_writing {α : Type} [Fintype α] [Nonempty α] (small : Fintype.card α ≤ 2 ^ l) :
    ∃ (write : α → V l) (read : V l → α), ∀ a, read (write a) = a := by
  obtain ⟨write⟩ : Nonempty (α ↪ V l) := Function.Embedding.nonempty_of_card_le (by simpa using small)
  exact ⟨write, Function.invFun write, Function.leftInverse_invFun write.injective⟩

/-- The `K` lookups may use different tables, if each pointer is tagged with its number. Short blocks are padded. -/
theorem identity_of_one_lookup {j f m' : ℕ} (hT : 0 < T) (pos : 0 < K) (hK : K ≤ 2 ^ j) (hf : f ≤ l)
    (hm : (j + 2) * m ≤ m') (one : LookupMatrices.FMerge K (j + l) T m (2 ^ a) (2 ^ a))
    (hB : j + 1 + (j + 2) * K * (a + (j + 1) + 1) + K * (a + T + 3) ≤ B) :
    Nonempty (Identity K ((j + 2) * T + 1) l f m' B) := by
  have : Nonempty (Fin K) := ⟨⟨0, pos⟩⟩
  obtain ⟨ζ, φ, identity⟩ :=
    many_lookups (Q := j + 1) hT (lt_of_le_of_lt hK (Nat.pow_lt_pow_right one_lt_two j.lt_succ_self)) one hB
  obtain ⟨tag, untag, untag_tag⟩ := exists_writing (α := Fin K × V l) (l := j + l) (by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_add]; exact Nat.mul_le_mul_right _ hK)
  obtain ⟨pad, unpad, unpad_pad⟩ := exists_writing (α := V f) (l := j + l) (by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]; exact two_pow_le (by omega))
  obtain ⟨write, read, read_write⟩ := exists_writing (α := Fin (j + 1 + 1) → V m) (l := m') (by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]; rw [← pow_mul, mul_comm]; exact two_pow_le hm)
  let name : Pl (j + 1 + 1) T ≃ Fin ((j + 2) * T + 1) := Fintype.equivFinOfCardEq (by simp)
  let pointers (p : Fin K → V l) (a : Fin K) := tag (a, p a)
  let blocks (y : Fin ((j + 2) * T + 1) → V f) (i : Pl (j + 1 + 1) T) := pad (y (name i))
  refine ⟨fun p y => write (ζ (pointers p) (blocks y)), fun r p y => φ r (pointers p) (blocks y), fun g => ?_⟩
  obtain ⟨W, h, blind, eq⟩ := identity fun π y => g (untag π).1 (untag π).2 fun i => unpad (y (name.symm i))
  refine ⟨fun r ξ y => W r (read ξ) (blocks y), fun p => ⟨1, fun ι i y => h ι (name.symm i) (pointers p) (blocks y),
    fun ι i y y' same => blind _ _ _ fun i' ne => congrArg pad (same _ fun e => ne (name.eq_symm_apply.2 e)), fun y => ?_⟩⟩
  replace eq := eq (pointers p) (blocks y)
  conv_lhs at eq => simp only [pointers, blocks, untag_tag, unpad_pad, name.apply_symm_apply]
  simp only [read_write, eq, Pi.one_apply, one_mul, fun ι => name.symm.prod_comp fun i => h ι i (pointers p) (blocks y)]
  rw [add_comm, CharTwo.add_cancel_left]

/-- The terms of the identity are few, once the pointers are long enough to absorb the constants. -/
theorem few_terms {j E z : ℕ} (hK : K ≤ 2 ^ j) (hj : 0 < j) (short : a * 2 ^ ((E + 7) * j) ≤ 2 * (2 ^ (E * j) * z))
    (large : 2 * (j + 1 + (j + 2) * K * (j + 2) + K * (T + 3)) ≤ z) :
    j + 1 + (j + 2) * K * (a + (j + 1) + 1) + K * (a + T + 3) ≤ z := by
  have room : 2 ^ 2 * 2 ^ (E * j) * ((j + 3) * K) ≤ 2 ^ ((E + 7) * j) :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.lt_two_pow_self (n := j + 3)).le hK)).trans (by
      rw [← pow_add, ← pow_add, ← pow_add, add_mul]; exact two_pow_le (by omega))
  have half : 2 * ((j + 3) * K * a) ≤ z := Nat.le_of_mul_le_mul_left (c := 2 * 2 ^ (E * j))
    (le_trans (le_of_eq (by ring)) (((Nat.mul_le_mul_left a room).trans short).trans (le_of_eq (by ring)))) (by positivity)
  have : j + 1 + (j + 2) * K * (a + (j + 1) + 1) + K * (a + T + 3) =
    (j + 3) * K * a + (j + 1 + (j + 2) * K * (j + 2) + K * (T + 3)) := by ring
  omega

/-- **Lemma 8.7,** with its constants. The address is only `2 ^ e` times as long as one pointer, however many pointers there
are, with `e = o(j)`. There are so few blocks that `(log j T) ^ 3 log log j T = o(j)`. -/
theorem identities_exist (c E : ℕ) : ∀ᶠ j in atTop, ∃ T e v,
    0 < T ∧ c * (e + 1) ≤ j ∧ c * j * T < 2 ^ 2 ^ v ∧ c * ((v + 1) * 8 ^ v) ≤ j ∧ ∀ K, 0 < K → K ≤ 2 ^ j →
      ∀ᶠ z in atTop, ∀ l f, z ≤ l → l ≤ 2 ^ (E * j) * z → f ≤ l → Nonempty (Identity K T l f (2 ^ e * l) z) := by
  -- The identity for one lookup has a parameter `w`, which we choose with `2 ^ (23 w) = Θ(j)`.
  have beats_constants : ∀ᶠ w : ℕ in atTop, 2 ^ 23 * (E + 7) * c * (384 * w + 192) ≤ 2 ^ w := by
    generalize 2 ^ 23 * (E + 7) * c = C; growth
  have beats_linear : ∀ᶠ w : ℕ in atTop, 69 * w + 1 ≤ 2 ^ w := by growth
  obtain ⟨w₀, large⟩ := eventually_atTop.1 (_root_.Pads.one_lookup.and (beats_constants.and beats_linear))
  refine eventually_atTop.2 ⟨2 ^ (23 * w₀), fun j hj => ?_⟩
  have pos : 0 < j := lt_of_lt_of_le (Nat.two_pow_pos _) hj
  have seven : 7 * j ≤ (E + 7) * j := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨w, lower, upper⟩ : ∃ w, (E + 7) * j < 2 ^ (23 * w) ∧ 2 ^ (23 * w) ≤ 2 ^ 23 * (E + 7) * j := by
    refine ⟨Nat.log (2 ^ 23) ((E + 7) * j) + 1, ?_, ?_⟩ <;> rw [pow_mul]
    · exact Nat.lt_pow_succ_log_self (by decide) _
    · rw [Nat.pow_succ' (m := 2 ^ 23), mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  obtain ⟨⟨T, τ, l₀, hT, few_blocks, short_address, one⟩, constants, linear⟩ := large w (by
    by_contra small
    have := two_pow_le (show 23 * w ≤ 23 * w₀ by omega)
    omega)
  have negligible {x : ℕ} (h : x ≤ (384 * w + 192) * 2 ^ (22 * w)) : c * x ≤ j :=
    (Nat.mul_le_mul_left c h).trans <| Nat.le_of_mul_le_mul_left (c := 2 ^ 23 * (E + 7)) (by
      rw [← mul_assoc, ← mul_assoc]
      exact (Nat.mul_le_mul_right _ constants).trans (le_trans (by rw [← pow_add]; exact two_pow_le (by omega)) upper))
      (by omega)
  have one_le := Nat.two_pow_pos (22 * w)
  refine ⟨(j + 2) * T + 1, 23 * w + 1 + 23 * w * 2 ^ (22 * w), 6 * w + 2, by omega, negligible ?_, ?_, negligible ?_,
    fun K hK₀ hK => ?_⟩
  · have := Nat.le_mul_of_pos_right w one_le
    rw [add_mul, mul_assoc, mul_assoc]
    omega
  · have hc := negligible (x := 1) (Nat.mul_pos (by omega) one_le)
    have blocks : (j + 2) * T + 1 ≤ 2 ^ (23 * w) * 2 ^ 2 ^ (6 * w + 1) :=
      le_trans (by rw [add_one_mul (j + 2)]; omega) (Nat.mul_le_mul (show j + 2 + 1 ≤ _ by omega) few_blocks)
    refine lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (show c ≤ 2 ^ (23 * w) by omega) (show j ≤ 2 ^ (23 * w) by omega)) blocks) ?_
    have := two_pow_le (show w ≤ 6 * w + 1 by omega)
    rw [← pow_add, ← pow_add, ← pow_add, pow_succ 2 (6 * w + 1)]
    exact Nat.pow_lt_pow_right one_lt_two (by omega)
  · rw [show 8 ^ (6 * w + 2) = 2 ^ (3 * (6 * w)) * 64 by rw [pow_add, pow_mul 2 3]; rfl]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left (384 * w + 192) (two_pow_le (a := 3 * (6 * w)) (by omega)))
  refine eventually_atTop.2 ⟨l₀ + 2 * (j + 1 + (j + 2) * K * (j + 2) + K * (T + 3)), fun z hz l f lo hi hf => ?_⟩
  have tagged : j + l ≤ 2 * l := by omega
  refine identity_of_one_lookup hT hK₀ hK hf ?_ (one K (hK.trans (two_pow_le (by omega))) (j + l) (by omega))
    (few_terms (E := E) hK pos ?_ (by omega))
  · refine (Nat.mul_le_mul (show j + 2 ≤ 2 ^ (23 * w) by omega) (Nat.mul_le_mul tagged short_address)).trans (le_of_eq ?_)
    rw [pow_add, pow_add]
    generalize 2 ^ (23 * w * 2 ^ (22 * w)) = y
    ring
  · exact ((Nat.mul_le_mul_left _ (two_pow_le lower.le)).trans (Nat.div_mul_le_self _ _)).trans (by omega)

end NoisyXor.Pads
