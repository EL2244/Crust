import RandomWiring.Codewords
import RandomWiring.Network.Paths

/-!
# What the value of a wire depends on

Lemma 9.1(a): the value of a wire depends only on what lies below it, and along a single path it depends bijectively.
-/

noncomputable section
namespace RandomWiring
open Complexity Function

variable {F : Type} {a h : ℕ}

/-- The round keys, one state for each level. -/
abbrev RoundKeys (F : Type) (a h : ℕ) : Type := ℕ → State F a h

/-- The two lists of round keys have the same key words at the given levels and positions. -/
def AgreeOn (wires : Finset (ℕ × Position a h)) (κ κ' : RoundKeys F a h) : Prop := ∀ w ∈ wires, κ w.1 w.2 = κ' w.1 w.2

theorem agreeOn_union {s t : Finset (ℕ × Position a h)} {κ κ' : RoundKeys F a h} :
    AgreeOn (s ∪ t) κ κ' ↔ AgreeOn s κ κ' ∧ AgreeOn t κ κ' :=
  Finset.forall_mem_union

theorem agreeOn_biUnion {ι : Type} {s : Finset ι} {t : ι → Finset (ℕ × Position a h)} {κ κ' : RoundKeys F a h} :
    AgreeOn (s.biUnion t) κ κ' ↔ ∀ i ∈ s, AgreeOn (t i) κ κ' :=
  ⟨fun agree i mem w mem' => agree w (Finset.mem_biUnion.2 ⟨i, mem, mem'⟩),
    fun agree w mem => let ⟨i, mem, mem'⟩ := Finset.mem_biUnion.1 mem; agree i mem w mem'⟩

namespace Wiring

/-- The levels and positions of the wires strictly below the wire `v` at level `ℓ`. -/
def cone (W : Wiring a h) : ℕ → Position a h → Finset (ℕ × Position a h)
  | 0, _ => ∅
  | ℓ + 1, v => Finset.univ.biUnion fun j => insert (ℓ, W (v.1, j)) (W.cone ℓ (W (v.1, j)))

theorem agreeOn_cone_succ {W : Wiring a h} {ℓ : ℕ} {v : Position a h} {κ κ' : RoundKeys F a h} :
    AgreeOn (W.cone (ℓ + 1) v) κ κ' ↔
      ∀ j, κ ℓ (W (v.1, j)) = κ' ℓ (W (v.1, j)) ∧ AgreeOn (W.cone ℓ (W (v.1, j))) κ κ' := by
  rw [cone, agreeOn_biUnion]
  simp only [AgreeOn, Finset.mem_univ, true_imp_iff, Finset.mem_insert, forall_eq_or_imp]

theorem cone_congr_column (W : Wiring a h) (ℓ : ℕ) (v : Position a h) (i : Fin a) : W.cone ℓ v = W.cone ℓ (v.1, i) := by
  cases ℓ <;> rfl

theorem card_cone_le (W : Wiring a h) (two_le : 2 ≤ a) (ℓ : ℕ) (v : Position a h) :
    (W.cone ℓ v).card ≤ 2 * a ^ ℓ := by
  suffices (W.cone ℓ v).card + 2 ≤ 2 * a ^ ℓ by omega
  induction ℓ generalizing v with
  | zero => simp [cone]
  | succ ℓ ih =>
    obtain ⟨c, hc⟩ : ∃ c, 2 * a ^ ℓ = c + 1 := ⟨2 * a ^ ℓ - 1, by have := ih v; omega⟩
    have each (j) : (insert (ℓ, W (v.1, j)) (W.cone ℓ (W (v.1, j)))).card ≤ c :=
      (Finset.card_insert_le _ _).trans (by have := ih (W (v.1, j)); omega)
    have all : (W.cone (ℓ + 1) v).card ≤ a * c := by
      simpa [cone] using Finset.card_biUnion_le_card_mul Finset.univ _ c fun j _ => each j
    have : 2 * a ^ (ℓ + 1) = a * c + a := by rw [pow_succ, ← mul_assoc, hc]; ring
    omega

end Wiring

namespace Network
variable [Words F] (N : Network F a h)

/-- `N.rounds κ ℓ t s` is the state at level `ℓ + t` if the state at level `ℓ` is `s`. -/
def rounds (κ : RoundKeys F a h) (ℓ : ℕ) : ℕ → State F a h → State F a h
  | 0, s => s
  | t + 1, s => N.round (rounds κ ℓ t s) + κ (ℓ + t + 1)

variable {N} {κ κ' : RoundKeys F a h} {ℓ ℓ' t : ℕ} {s s' x x' : State F a h} {u v : Position a h}

theorem rounds_succ_apply : N.rounds κ ℓ (t + 1) s v =
    ∑ j, N.M v.2 j * N.S (N.rounds κ ℓ t s (N.W (v.1, j))) + κ (ℓ + t + 1) v := rfl

theorem encrypt_succ_apply : N.encrypt κ (ℓ + 1) x v =
    ∑ j, N.M v.2 j * N.S (N.encrypt κ ℓ x (N.W (v.1, j))) + κ (ℓ + 1) v := rfl

theorem encrypt_zero : N.encrypt κ 0 x = κ 0 + x := add_comm _ _

theorem encrypt_eq_rounds (level : ℓ + t = ℓ') : N.encrypt κ ℓ' x = N.rounds κ ℓ t (N.encrypt κ ℓ x) := by
  subst level
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun s => N.round s + κ (ℓ + t + 1)) ih

/-- Later round keys do not matter. -/
theorem rounds_congr_keys (same : ∀ i ≤ ℓ + t, κ i = κ' i) : N.rounds κ ℓ t s = N.rounds κ' ℓ t s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [rounds, rounds, same (ℓ + t + 1) le_rfl, ih fun i le => same i (by omega)]

/-- The value of a wire depends only on the values below it. -/
theorem rounds_congr (same : ∀ u, N.W.Below t u v → s u = s' u) : N.rounds κ ℓ t s v = N.rounds κ ℓ t s' v := by
  induction t generalizing v with
  | zero => exact same v ⟨[], rfl, rfl⟩
  | succ t ih =>
    have inputs (j) := ih (v := N.W (v.1, j)) fun u ⟨ω, length, ends⟩ => same u ⟨j :: ω, by simp [length], ends⟩
    simp only [rounds_succ_apply, inputs]

theorem encrypt_congr (level : ℓ + t = ℓ') (same : ∀ u, N.W.Below t u v → N.encrypt κ ℓ x u = N.encrypt κ ℓ x' u) :
    N.encrypt κ ℓ' x v = N.encrypt κ ℓ' x' v := by
  rw [encrypt_eq_rounds level, encrypt_eq_rounds level, rounds_congr same]

/-- A word that is added at a wire not below `v` has no effect on `v`. -/
theorem rounds_add_single (away : ¬N.W.Below t u v) (δ : F) :
    N.rounds κ ℓ t (s + Pi.single u δ) v = N.rounds κ ℓ t s v :=
  rounds_congr fun u' below => by simp [show u' ≠ u from fun same => away (same ▸ below)]

/-- Apart from its own key word, the value of a wire depends only on the key words below it. -/
theorem encrypt_congr_cone (agree : AgreeOn (N.W.cone ℓ v) κ κ') :
    N.encrypt κ' ℓ x v = N.encrypt κ ℓ x v + (κ' ℓ v - κ ℓ v) := by
  induction ℓ generalizing v with
  | zero => simp only [encrypt, Pi.add_apply]; ring
  | succ ℓ ih =>
    have inputs (j) : N.encrypt κ' ℓ x (N.W (v.1, j)) = N.encrypt κ ℓ x (N.W (v.1, j)) := by
      obtain ⟨key, cone⟩ := Wiring.agreeOn_cone_succ.1 agree j
      rw [ih cone, key, sub_self, add_zero]
    simp only [encrypt_succ_apply, inputs]
    ring

/-- If only input `j` of a node changes, then so does only one summand of each output. -/
theorem rounds_succ_sub (j : Fin a)
    (others : ∀ j', j' ≠ j → N.rounds κ ℓ t s (N.W (v.1, j')) = N.rounds κ ℓ t s' (N.W (v.1, j'))) :
    N.rounds κ ℓ (t + 1) s v - N.rounds κ ℓ (t + 1) s' v =
      N.M v.2 j * (N.S (N.rounds κ ℓ t s (N.W (v.1, j))) - N.S (N.rounds κ ℓ t s' (N.W (v.1, j)))) := by
  rw [rounds_succ_apply, rounds_succ_apply, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, mul_sub]
  exact Finset.sum_eq_single j (fun j' _ ne => by rw [others j' ne, sub_self]) (by simp)

/-- If all differences between two states reach `v` through the path `ξ`, then `v` changes exactly if the wire at the
lower end of that path does. -/
theorem rounds_eq_iff_of_through (mds : IsMDS N.M) (ξ : List (Fin a)) {t' : ℕ} (level : t' = t + ξ.length)
    (through : ∀ ω, ω.length = t' → s (N.W.down v ω) ≠ s' (N.W.down v ω) → ξ <+: ω) :
    N.rounds κ ℓ t' s v = N.rounds κ ℓ t' s' v ↔
      N.rounds κ ℓ t s (N.W.down v ξ) = N.rounds κ ℓ t s' (N.W.down v ξ) := by
  subst level
  induction ξ generalizing v with
  | nil => rfl
  | cons j ξ ih =>
    have others (j') (ne : j' ≠ j) :
        N.rounds κ ℓ (t + ξ.length) s (N.W (v.1, j')) = N.rounds κ ℓ (t + ξ.length) s' (N.W (v.1, j')) := by
      refine rounds_congr ?_
      rintro _ ⟨ω, length, rfl⟩
      by_contra differ
      exact ne (List.cons_prefix_cons.1 (through (j' :: ω) (congrArg (· + 1) length) differ)).1.symm
    rw [Wiring.down_cons, ← ih fun ω length differ =>
      (List.cons_prefix_cons.1 (through (j :: ω) (congrArg (· + 1) length) differ)).2]
    rw [← sub_eq_zero, List.length_cons, ← add_assoc, rounds_succ_sub j others]
    simp [mds.ne_zero, sub_eq_zero]

/-- Along a single path, the value of the upper wire is a bijective function of that of the lower one. -/
theorem bijective_of_onePath (mds : IsMDS N.M) (one : N.W.OnePath t u v) (κ : RoundKeys F a h) (ℓ : ℕ)
    (s : State F a h) : Bijective fun δ => N.rounds κ ℓ t (s + Pi.single u δ) v := by
  obtain ⟨ξ, ⟨length, ends⟩, unique⟩ := one
  refine Finite.injective_iff_bijective.1 fun δ δ' same => ?_
  have lower := (rounds_eq_iff_of_through (t := 0) mds ξ (by omega) fun ω length' differ => by
    rw [unique ω ⟨length', by_contra fun ne => differ (by simp [ne])⟩]).1 same
  simpa [rounds, ends] using lower

end Network
end RandomWiring
