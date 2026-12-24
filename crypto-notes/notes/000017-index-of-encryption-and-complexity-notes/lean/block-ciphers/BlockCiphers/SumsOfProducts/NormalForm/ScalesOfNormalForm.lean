import Mathlib
import Foundations.Math.Roots
import Foundations.Extra

/-! The size `progSize` of the programs in the normal form at scale `t` is at most `2^(t^3)` for large `t`. The
inequalities that relate `t` to the scale `u` of the layer invariant (`IsScale`) hold when `u` is a suitable root of
a large `t` (`exists_isScale`). -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

/-- Upper bound for the size of a program that computes an XOR of `j`-circuits on `n` bits, once the answers
are fixed. -/
def progSize (n D m s : ℕ) : ℕ → ℕ
  | 0 => (n + 1) ^ D * D + 1
  | j + 1 => s * (2 ^ (m + 1) * (m * progSize n D m s j + 1)) + 1

/-- If the remaining parameters are polynomial in `2 ^ m`, then so is the size. -/
private theorem progSize_le_pow (D A j : ℕ) : ∃ c, ∀ m ≥ 1, ∀ n ≤ (2 ^ m) ^ A, ∀ s ≤ (2 ^ m) ^ A,
    progSize n D m s j + 1 ≤ (2 ^ m) ^ c := by
  have two {m : ℕ} (hm : 1 ≤ m) : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
  have one (m k : ℕ) : 1 ≤ (2 ^ m) ^ k := Nat.one_le_pow _ _ (Nat.two_pow_pos m)
  induction j with
  | zero =>
    refine ⟨(A + 2) * D + D + 2, fun m hm n hn s _ => add_succ_le_pow (two hm) ?_ (one m _)⟩
    rw [pow_add, pow_mul]
    gcongr
    · exact (Nat.le_succ _).trans (add_succ_le_pow (two hm) hn (one m _))
    · exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (two hm) D)
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨A + 3 + c + 2, fun m hm n hn s hs => add_succ_le_pow (two hm) ?_ (one m _)⟩
    have h : m * progSize n D m s j + 1 ≤ 2 ^ m * (2 ^ m) ^ c :=
      calc m * progSize n D m s j + 1 ≤ m * (progSize n D m s j + 1) := by rw [mul_add]; omega
        _ ≤ 2 ^ m * (2 ^ m) ^ c := Nat.mul_le_mul Nat.lt_two_pow_self.le (hc m hm n hn s hs)
    calc s * (2 ^ (m + 1) * (m * progSize n D m s j + 1))
        ≤ (2 ^ m) ^ A * (2 ^ m * 2 ^ m * (2 ^ m * (2 ^ m) ^ c)) := by
          rw [pow_succ]
          gcongr
          exact two hm
      _ = (2 ^ m) ^ (A + 3 + c) := by generalize 2 ^ m = T; ring

theorem progSize_le (D A j e : ℕ) : ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ n ≤ t ^ A,
    t ^ e * (progSize n D (t ^ 2) (t ^ A) j + 1) ≤ 2 ^ t ^ 3 := by
  obtain ⟨c, hc⟩ := progSize_le_pow D A j
  refine ⟨e + c + 1, fun t ht n hn => ?_⟩
  have h : t ≤ 2 ^ t ^ 2 := (Nat.le_self_pow (by omega) t).trans Nat.lt_two_pow_self.le
  have hA := Nat.pow_le_pow_left h A
  calc t ^ e * (progSize n D (t ^ 2) (t ^ A) j + 1) ≤ (2 ^ t ^ 2) ^ e * (2 ^ t ^ 2) ^ c :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h e) (hc _ (Nat.one_le_pow _ _ (by omega)) n (hn.trans hA) _ hA)
    _ = 2 ^ (t ^ 2 * (e + c)) := by rw [← pow_add, ← pow_mul]
    _ ≤ 2 ^ t ^ 3 := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))

private theorem windows_le {k u ρ : ℕ} (hk : k < u) (hρ : 1 ≤ ρ) : k * u ^ ρ + u ≤ u ^ (2 * ρ) := by
  have h : u ≤ u ^ ρ := Nat.le_self_pow (by omega) u
  calc k * u ^ ρ + u ≤ (k + 1) * u ^ ρ := by rw [Nat.succ_mul]; omega
    _ ≤ u ^ ρ * u ^ ρ := Nat.mul_le_mul_right _ (le_trans hk h)
    _ = u ^ (2 * ρ) := by ring

private theorem wires_le {r t : ℕ} (ht : r + 5 ≤ t) (A : ℕ) : 2 * t ^ A + 1 + r * t ^ A ≤ t ^ (A + 1) := by
  have h : 1 ≤ t ^ A := Nat.pow_pos (by omega)
  calc 2 * t ^ A + 1 + r * t ^ A ≤ (r + 5) * t ^ A := by rw [add_mul]; omega
    _ ≤ t ^ (A + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ ht

private theorem answers_le {u t k : ℕ} (hu : 2 ≤ u) (ht : u ^ (2 * (k + 1)) ≤ t) :
    t * u ^ (k + 1 + k) + u ≤ t ^ 2 := by
  have h₁ : u ≤ t := (Nat.le_self_pow (by omega) u).trans ht
  have h₂ : t ≤ t * u ^ (k + 1 + k) := Nat.le_mul_of_pos_right t (Nat.pow_pos (by omega))
  calc t * u ^ (k + 1 + k) + u ≤ t * u ^ (k + 1 + k) * 2 := by omega
    _ ≤ t * u ^ (k + 1 + k) * u := Nat.mul_le_mul_left _ hu
    _ = t * u ^ (2 * (k + 1)) := by ring
    _ ≤ t ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left t ht

private theorem programs_le {t : ℕ} (ht : 2 ≤ t) (P : ℕ) : (t ^ 2 + 1) * (P + 2) ≤ t ^ 4 * (P + 1) := by
  have h : 1 ≤ t ^ 2 := Nat.pow_pos (by omega)
  calc (t ^ 2 + 1) * (P + 2) ≤ t ^ 2 * 2 * (2 * (P + 1)) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ t ^ 2 * t * (t * (P + 1)) := by gcongr
    _ = t ^ 4 * (P + 1) := by ring

theorem pow_mul_le_of_le_pow {s E u t k N : ℕ} (h : s ^ E * u ≤ N ^ E) (ht : t ≤ u ^ k) :
    s ^ (E * k) * t ≤ N ^ (E * k) := by
  calc s ^ (E * k) * t ≤ (s ^ E * u) ^ k := by rw [mul_pow, pow_mul]; exact Nat.mul_le_mul_left _ ht
    _ ≤ N ^ (E * k) := by rw [pow_mul]; exact Nat.pow_le_pow_left h k

/-- The inequalities relating the scale `t` of the normal form to the scale `u` of the layer invariant. The
parameters: `r` layers with `t ^ A` gates, `H` coordinates of size `u ^ (k + 1)`, a loss `u ^ k` in fan-in,
degree `D`, and XORs of `u ^ A'` gates. -/
structure IsScale (r A H k D A' t u : ℕ) : Prop where
  pos : 0 < u
  le : u ≤ t
  upper : t ≤ u ^ (2 * (2 * (k + 1)))
  windows : r * ((2 * H + 1) * u ^ (k + 1)) + u ≤ t
  fanIn : t ≤ u ^ ((k + 1) * H)
  wires : 2 * t ^ A + 1 + r * t ^ A ≤ u ^ ((k + 1) * H)
  inputs : t * u ^ k ≤ t ^ 2
  answers : t * u ^ (k + 1 + k) + u ≤ t ^ 2
  gates : ∀ n ≤ (k + 1) * H + A', u ^ n ≤ t ^ ((k + 1) * H + A' + (A + 1))
  programs : ∀ n ≤ 2 * t ^ A,
    (t ^ 2 + 1) * (progSize n D (t ^ 2) (t ^ ((k + 1) * H + A' + (A + 1))) (r + 1) + 2) ≤ 2 ^ t ^ 3

/-- For large `t` there is a large root of `t`, and any such root is a scale. -/
theorem exists_isScale (r A k D A' u₀ : ℕ) {H : ℕ} (hH : H = 4 * (A + 1)) : ∃ u₁ ≥ u₀, ∃ t₀, ∀ t ≥ t₀,
    (∃ u ≤ t, u₁ ≤ u ∧ u ^ (2 * (k + 1)) ≤ t ∧ t ≤ u ^ (2 * (2 * (k + 1)))) ∧
    ∀ u, u₁ ≤ u ∧ u ^ (2 * (k + 1)) ≤ t ∧ t ≤ u ^ (2 * (2 * (k + 1))) → IsScale r A H k D A' t u := by
  obtain ⟨t₁, hroot⟩ := exists_root (k := 2 * (k + 1)) (by omega) (u₀ + r * (2 * H + 1) + 2)
  obtain ⟨t₂, hprog⟩ := progSize_le D ((k + 1) * H + A' + (A + 1)) (r + 1) 4
  have le {u t : ℕ} (h : u ^ (2 * (k + 1)) ≤ t) : u ≤ t := (Nat.le_self_pow (by omega) u).trans h
  refine ⟨u₀ + r * (2 * H + 1) + 2, by omega, t₁ + t₂ + (r + 5), fun t ht => ⟨?_, fun u ⟨hu, hut, htu⟩ => ?_⟩⟩
  · obtain ⟨u, hu⟩ := hroot t (by omega)
    exact ⟨u, le hu.2.1, hu⟩
  have ht₀ : 0 < t := by omega
  have hwires := wires_le (r := r) (t := t) (by omega) A
  have hpow : t ^ (A + 1) ≤ u ^ ((k + 1) * H) := (Nat.pow_le_pow_left htu _).trans_eq (by rw [hH]; ring)
  exact ⟨by omega, le hut, htu, mul_assoc r _ _ ▸ (windows_le (by omega) (by omega)).trans hut,
    (Nat.le_self_pow (by omega) t).trans hpow, hwires.trans hpow,
    sq t ▸ Nat.mul_le_mul_left t ((Nat.pow_le_pow_right (by omega) (by omega)).trans hut), answers_le (by omega) hut,
    fun n hn => (Nat.pow_le_pow_left (le hut) n).trans (Nat.pow_le_pow_right ht₀ (by omega)),
    fun n hn => (programs_le (by omega) _).trans (hprog t (by omega) _
      (le_trans (by omega) (Nat.pow_le_pow_right ht₀ (Nat.le_add_left (A + 1) _))))⟩

end Pke.NormalForm
