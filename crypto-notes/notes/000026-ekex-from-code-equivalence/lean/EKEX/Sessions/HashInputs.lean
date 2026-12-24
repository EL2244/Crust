import EKEX.Definitions.Session
import Shared.Probability.Basic
import Shared.Probability.Part
import Shared.Complexity.Bits.Projection

/-! # The inputs and outputs of the hash function

Different uses of the hash function have different inputs, and the three parts of an output are independent. -/

noncomputable section
namespace EKEX
open Complexity Function
variable {W : ℕ}

theorem append_inj {α : Type} {m n : ℕ} {u u' : Fin m → α} {v v' : Fin n → α} (h : Fin.append u v = Fin.append u' v') :
    u = u' ∧ v = v' := Prod.mk.inj ((Fin.appendEquiv m n).injective (a₁ := (u, v)) (a₂ := (u', v')) h)

theorem coinInput_inj {r r' : Bool} {s s' : Seed} {c c' : Fin 574 → Bool} (h : coinInput r s c = coinInput r' s' c') :
    r = r' ∧ s = s' ∧ c = c' := by
  obtain ⟨h, hc⟩ := append_inj (m := 2 + 512) (n := 574) h
  obtain ⟨h, hs⟩ := append_inj h
  exact ⟨congrFun h 1, hs, hc⟩

theorem keyInput_inj {l l' : Fin 8} {s s' : Salt} {x x' : Fin W → Bool} (h : keyInput l s x = keyInput l' s' x') :
    l = l' ∧ s = s' ∧ (W ≤ 828 → x = x') := by
  obtain ⟨h, hx⟩ := append_inj (m := 4 + 256) (n := 828) h
  obtain ⟨h, hs⟩ := append_inj h
  have digits : ∀ l l' : Fin 8, l.val.testBit 0 = l'.val.testBit 0 → l.val.testBit 1 = l'.val.testBit 1 →
      l.val.testBit 2 = l'.val.testBit 2 → l = l' := by decide
  refine ⟨digits l l' (congrFun h 1) (congrFun h 2) (congrFun h 3), hs, fun hW => funext fun i => ?_⟩
  simpa using congrFun hx ⟨i, by omega⟩

theorem keyInput_injective (hW : W ≤ 828) (l : Fin 8) (s : Salt) : Injective (keyInput (W := W) l s) :=
  fun _ _ h => (keyInput_inj h).2.2 hW

theorem keyInput_zero (l : Fin 8) (s : Salt) (x : Fin W → Bool) : keyInput l s x 0 = false :=
  (Fin.append_left (m := 4 + 256) (n := 828) _ _ 0).trans (Fin.append_left (m := 4) (n := 256) _ _ 0)

/-- The place in an input where the key derivation puts the bits of the runs. -/
def stringIn (hW : W ≤ 696) (p : Block) : Fin W → Bool := fun i => p ⟨260 + i, by omega⟩

theorem isProj_stringIn (hW : W ≤ 696) : IsProj (stringIn hW) := .pi fun _ => .apply _

theorem stringIn_keyInput (hW : W ≤ 696) (l : Fin 8) (s : Salt) (x : Fin W → Bool) : stringIn hW (keyInput l s x) = x := by
  have right {m n : ℕ} (u : Fin m → Bool) (v : Fin n → Bool) (k : Fin (m + n)) (j : Fin n) (h : k.val = m + j) :
      Fin.append u v k = v j := by rw [Fin.ext (b := Fin.natAdd m j) h, Fin.append_right]
  funext i
  have lt := i.isLt
  unfold stringIn keyInput
  refine (right (m := 4 + 256) (n := 828) _ _ ⟨260 + i, by omega⟩ ⟨i, by omega⟩ (by simp)).trans ?_
  exact dite_eq_left lt

theorem coinInput_ne_keyInput (r : Bool) (seed : Seed) (c : Fin 574 → Bool) (l : Fin 8) (s : Salt) (x : Fin W → Bool) :
    coinInput r seed c ≠ keyInput l s x := fun h => by
  have first : coinInput r seed c 0 = true :=
    (Fin.append_left (m := 2 + 512) (n := 574) _ _ 0).trans (Fin.append_left (m := 2) (n := 512) _ _ 0)
  rw [h, keyInput_zero] at first
  cases first

theorem isProj_keyInput (l : Fin 8) (s : Salt) : IsProj (keyInput (W := W) l s) := by
  refine IsProj.append (m := 4 + 256) (n := 828) (.const _) (.pi fun i => ?_)
  by_cases h : i.val < W
  · simpa [h] using IsProj.apply (δ := fun _ : Fin W => Bool) ⟨i, h⟩
  · simpa [h] using IsProj.const (α := Fin W → Bool) false

/-- The output `y` with another key. -/
def Block.withKey (y : Block) (k : Key) : Block :=
  fun i => if h : 512 ≤ i.val ∧ i.val < 1024 then k ⟨i - 512, by omega⟩ else y i

namespace Block
variable (y : Block) (k : Key)

@[simp] theorem tag_withKey : (y.withKey k).tag = y.tag := funext fun i => dite_eq_right (by simp only; omega)
@[simp] theorem conf_withKey : (y.withKey k).conf = y.conf := funext fun i => dite_eq_right (by simp only; omega)
@[simp] theorem key_withKey : (y.withKey k).key = k :=
  funext fun i => (dite_eq_left (by simp only; omega)).trans (congrArg k (Fin.ext (by simp)))

@[simp] theorem withKey_withKey_key : (y.withKey k).withKey y.key = y := by
  funext i
  unfold withKey key
  split
  · exact congrArg y (Fin.ext (by simp only; omega))
  · rfl

theorem isProj_tag : IsProj tag := .pi fun _ => .apply _
theorem isProj_conf : IsProj conf := .pi fun _ => .apply _
theorem isProj_key : IsProj key := .pi fun _ => .apply _

theorem isProj_withKey : IsProj fun y : Block => y.withKey k := .pi fun i => by
  by_cases h : 512 ≤ i.val ∧ i.val < 1024
  · simp only [withKey, dite_eq_left h]; exact .const _
  · simp only [withKey, dite_eq_right h]; exact .apply i

theorem law_tag : law tag = unif Tag := law_restrict (Fin.castLE_injective (by norm_num : 256 ≤ 1088))

/-- A uniform key can change places with the key part of a uniform output. -/
theorem ex_swap_key (φ : Block → Key → ℝ) :
    ((unif Block).ex fun y => (unif Key).ex fun k => φ (y.withKey k) y.key) =
      (unif Block).ex fun y => (unif Key).ex fun k => φ y k := by
  have inv : Involutive fun p : Block × Key => (p.1.withKey p.2, p.1.key) :=
    fun p => Prod.ext (withKey_withKey_key _ _) (key_withKey _ _)
  have := ex_unif_comp (law_bijective inv.bijective) fun p => φ p.1 p.2
  rwa [ex_unif_pair, ex_unif_pair] at this

end Block

/-- An event that at most one string of `n` bits satisfies. -/
theorem pr_string_le {n : ℕ} {E : (Fin n → Bool) → Prop} (h : ∀ s s', E s → E s' → s = s') :
    (unif (Fin n → Bool)).pr E ≤ 1 / 2 ^ n := by
  by_cases some : ∃ s, E s
  · obtain ⟨s, hs⟩ := some
    refine (Law.pr_mono _ fun s' hs' => h s' s hs' hs).trans ?_
    rw [pr_unif_eq]
    simp
  · rw [Law.pr_eq_zero _ fun s hs => some ⟨s, hs⟩]
    positivity

/-- The value of a random function at one input can be drawn afresh. -/
theorem ex_reprogram {X Y : Type} [Finite X] [DecidableEq X] [Finite Y] [Nonempty Y] (p : X) (φ : (X → Y) → ℝ) :
    (unif (X → Y)).ex φ = (unif (X → Y)).ex fun H => (unif Y).ex fun y => φ (update H p y) := by
  rw [unif_fun]
  exact Law.ex_pi_update _ p φ

theorem pr_unif_apply {X Y : Type} [Finite X] [Finite Y] [Nonempty Y] (p : X) (E : Y → Prop) :
    ((unif (X → Y)).pr fun H => E (H p)) = (unif Y).pr E := pr_unif_comp (law_apply (K := fun _ => Y) p) E

theorem pr_same_tag {p p' : Block} (h : p' ≠ p) : ((unif Hash).pr fun H => (H p).tag = (H p').tag) ≤ 1 / 2 ^ 256 := by
  rw [unif_fun, Law.iid, Law.pr_pi_update _ p]
  refine Law.ex_le_const _ fun H => ?_
  simp only [update_self, update_of_ne h]
  exact (pr_unif_comp Block.law_tag (· = (H p').tag)).trans_le (pr_string_le fun _ _ e e' => e.trans e'.symm)

end EKEX
