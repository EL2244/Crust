import Shared.Complexity.PolyTime.Bridge
import Shared.Probability.Basic
import WhiteBox.Definitions.Obfuscation

/-! # Random strings, one-time pads and the format of an obfuscated program -/

noncomputable section
namespace WhiteBox.Separation
open Complexity Filter

/-! ## Random strings -/

@[simp] theorem mem_support_randomString {n : ℕ} {x : BitString} : x ∈ (randomString n).support ↔ x.length = n :=
  mem_support_law.trans ⟨by rintro ⟨r, rfl⟩; exact List.length_ofFn, by rintro rfl; exact ⟨x.get, List.ofFn_get x⟩⟩

theorem eventually_forall_length {P : ℕ → BitString → Prop} (n : ℕ) (h : ∀ x, ∀ᶠ N in atTop, P N x) :
    ∀ᶠ N in atTop, ∀ x, x.length = n → P N x := (List.finite_length_eq Bool n).eventually_all.2 fun x _ => h x

theorem pr_randomString_le {n : ℕ} {E : BitString → Prop} (x₀ : BitString) (unique : ∀ x, E x → x = x₀) :
    (randomString n).pr E ≤ 1 / 2 ^ n := by
  rw [randomString, pr_law]
  by_cases possible : ∃ r : Fin n → Bool, List.ofFn r = x₀
  · obtain ⟨r, rfl⟩ := possible
    exact (Law.pr_mono _ fun _ h => List.ofFn_injective (unique _ h)).trans ((pr_unif_eq r).trans_le (by simp))
  · exact (Law.pr_eq_zero _ fun r h => possible ⟨r, unique _ h⟩).trans_le (by positivity)

/-- A random string of length `2t` is rarely the image of a string of length `t`. -/
theorem pr_in_image_le (t : ℕ) (g : BitString → BitString) :
    ((randomString (2 * t)).pr fun y => ∃ x, x.length = t ∧ g x = y) ≤ 1 / 2 ^ t := by
  refine le_trans (Law.pr_mono _ ?_) ((Law.pr_exists_le_card_mul_const _ fun r : Fin t → Bool =>
    pr_randomString_le (n := 2 * t) (g (List.ofFn r)) fun _ => id).trans_eq ?_)
  · rintro _ ⟨x, rfl, rfl⟩
    exact ⟨x.get, by rw [List.ofFn_get]⟩
  · simp [two_mul, pow_add]

/-! ## One-time pads -/

/-- The string `x` under a one-time pad. -/
def mask (x pad : BitString) : BitString := x.mapIdx fun i b => b ^^ pad.getD i false

@[simp] theorem length_mask (x pad : BitString) : (mask x pad).length = x.length := List.length_mapIdx

@[simp] theorem mask_mask (x pad : BitString) : mask (mask x pad) pad = x :=
  List.ext_getElem (by simp) fun i _ _ => by
    simp only [mask, List.getElem_mapIdx, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

theorem randomString_map_mask (x : BitString) : (randomString x.length).map (mask x) = randomString x.length := by
  have flips : Function.Involutive fun (r : Fin x.length → Bool) (i : Fin x.length) => x[i] ^^ r i := fun r => by simp
  exact (law_congr fun r => List.ext_getElem (by simp) fun i h _ => by
    simp [mask, show i < x.length by simpa using h]).trans (law_comp (law_bijective flips.bijective) List.ofFn)

/-! ## Programs -/

/-- A program consists of the length of the tag in unary, the tag `z`, the nonce `u` and the encrypted circuit `e`. -/
def pack (u e z : BitString) : BitString := List.replicate z.length true ++ false :: (z ++ (u ++ e))

def unpack (h : BitString) : BitString × BitString × BitString :=
  let t := h.idxOf false
  let rest := h.drop (t + 1)
  ((rest.drop t).take (2 * t), (rest.drop t).drop (2 * t), rest.take t)

theorem unpack_pack (u e z : BitString) :
    unpack (pack u e z) = ((u ++ e).take (2 * z.length), (u ++ e).drop (2 * z.length), z) := by
  have mark : (pack u e z).idxOf false = z.length := by simp [pack, List.idxOf_append]
  have rest : (pack u e z).drop (z.length + 1) = z ++ (u ++ e) := by simp [pack, List.drop_append]
  simp only [unpack, mark, rest, List.drop_left, List.take_left]

theorem length_pack (u e z : BitString) : (pack u e z).length = e.length + u.length + 2 * z.length + 1 := by
  simp only [pack, List.length_append, List.length_replicate, List.length_cons]
  omega

/-! ## Lengths of codes -/

theorem codeLength_pair {α β : Type} [Coded α] [Coded β] (a : α) (b : β) :
    codeLength (a, b) = codeLength a + codeLength b + 1 := by
  simp only [codeLength_eq]
  rfl

theorem codeLength_nat (n : ℕ) : codeLength n = 2 * n + 1 := (codeLength_eq n).trans (size_enc_nat n)

theorem codeLength_string_le (x : BitString) : codeLength x ≤ 4 * x.length + 1 :=
  (codeLength_eq x).trans_le (Tree.size_ofBits_le x)

end WhiteBox.Separation
