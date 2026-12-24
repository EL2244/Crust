import Vrf.Math.Ascon.Standard
/-! Ring maps pass through Ascon's rounds; the rounds invert on bits, and the constraints are exact. -/
namespace Vrf.Ascon
variable {K K' : Type} [CommRing K] [CommRing K']

/-- A ring map on each entry. -/
def map (φ : K →+* K') (s : State K) : State K' := fun i j => φ (s i j)
def mapKey (φ : K →+* K') (k : Key K) : Key K' := (fun j => φ (k.1 j), fun j => φ (k.2 j))
section Map
variable (φ : K →+* K')
@[simp] theorem map_add (s t : State K) : map φ (s + t) = map φ s + map φ t := by ext i j; simp [map]
@[simp] theorem map_zero : map φ 0 = 0 := by ext i j; simp [map]
theorem map_sbox (x : Fin 5 → K) (i) : φ (sbox x i) = sbox (fun i => φ (x i)) i := by fin_cases i <;> simp [sbox]
theorem map_unbox (x : Fin 5 → K) (i) : φ (unbox x i) = unbox (fun i => φ (x i)) i := by fin_cases i <;> simp [unbox]
@[simp] theorem map_layer_sbox (s : State K) : map φ (layer sbox s) = layer sbox (map φ s) := by
  ext i j; exact map_sbox φ _ i
@[simp] theorem map_layer_unbox (s : State K) : map φ (layer unbox s) = layer unbox (map φ s) := by
  ext i j; exact map_unbox φ _ i
@[simp] theorem map_spread (e) (s : State K) : map φ (spread e s) = spread e (map φ s) := by ext i j; simp [map, spread]
@[simp] theorem map_lin (s : State K) : map φ (lin s) = lin (map φ s) := map_spread φ 1 s
@[simp] theorem map_unlin (s : State K) : map φ (unlin s) = unlin (map φ s) := by simp [unlin]
@[simp] theorem map_const (r) : map φ (const r) = const r := by ext i j; simp only [map, const]; split <;> simp
@[simp] theorem map_round (r) (s : State K) : map φ (round r s) = round r (map φ s) := by simp [round]
@[simp] theorem map_unround (r) (s : State K) : map φ (unround r s) = unround r (map φ s) := by simp [unround]
@[simp] theorem map_fwd (a n) (s : State K) : map φ (fwd a n s) = fwd a n (map φ s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fwd, ih]
@[simp] theorem map_back (a n) (s : State K) : map φ (back a n s) = back a n (map φ s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [back, ih]
@[simp] theorem map_put (a) (k : Key K) : map φ (put a k) = put a (mapKey φ k) := by
  ext i j; simp only [map, put, mapKey]; split_ifs <;> simp
@[simp] theorem map_middle (k : Key K) (h) : map φ (middle k h) = middle (mapKey φ k) (map φ h) := by simp [middle]
theorem map_keyed {f : (Fin 5 → K) → Fin 5 → K} {f' : (Fin 5 → K') → Fin 5 → K'}
    (hf : ∀ s, map φ (layer f s) = layer f' (map φ s)) (a c) (k : Key K) (z) :
    map φ (keyed f a c k z) = keyed f' a (map φ c) (mapKey φ k) (fun j => φ (z j)) := by
  ext i j
  have h : ∀ u v : K, φ (layer f (c + put a (fun _ => u, fun _ => v)) i j) =
      layer f' (map φ c + put a (fun _ => φ u, fun _ => φ v)) i j := fun u v => by
    have := congrFun (congrFun (hf (c + put a (fun _ => u, fun _ => v))) i) j
    rw [map_add, map_put] at this; exact this
  simp [map, keyed, h, mapKey]
@[simp] theorem map_first (h) (k : Key K) (z) :
    map φ (first h k z) = first (map φ h) (mapKey φ k) (fun j => φ (z j)) := by
  simp [first, map_keyed φ (map_layer_sbox φ)]
@[simp] theorem map_last (h) (k : Key K) (z) :
    map φ (last h k z) = last (map φ h) (mapKey φ k) (fun j => φ (z j)) := by
  simp [last, map_keyed φ (map_layer_unbox φ)]
theorem map_call (h y) (k : Key K) (z m b) :
    map φ (call h y k z m b) = call (map φ h) (map φ y) (mapKey φ k) (fun j => φ (z j)) (map φ m) b := by
  cases b <;> simp [call]
theorem map_meet (h y) (k : Key K) (z) :
    map φ (meet h y k z) = meet (map φ h) (map φ y) (mapKey φ k) (fun j => φ (z j)) := by simp [meet]
end Map

/-! ## Inverses -/
section Two
variable [CharP K 2]
theorem add_self (s : State K) : s + s = 0 := by ext i j; exact CharTwo.add_self_eq_zero _
theorem spread_sq (e) (s : State K) : spread e (spread e s) = spread (2 * e) s := by
  ext i j
  simp only [spread]
  have h1 : j + e * (turns i).1 + e * (turns i).1 = j + 2 * e * (turns i).1 := by ring
  have h2 : j + e * (turns i).2 + e * (turns i).2 = j + 2 * e * (turns i).2 := by ring
  have h3 : j + e * (turns i).2 + e * (turns i).1 = j + e * (turns i).1 + e * (turns i).2 := by ring
  rw [h1, h2, h3]
  have := CharTwo.two_eq_zero (R := K)
  linear_combination (s i (j + e * (turns i).1) + s i (j + e * (turns i).2) +
    s i (j + e * (turns i).1 + e * (turns i).2)) * this
omit [CharP K 2] in
theorem spread_comm (e e') (s : State K) : spread e (spread e' s) = spread e' (spread e s) := by
  ext i j
  simp only [spread, add_assoc, add_comm (e * _) (e' * _)]
  ring
theorem spread_zero (s : State K) : spread 0 s = s := by
  ext i j; simp [spread, CharTwo.add_self_eq_zero]
theorem lin_unlin (s : State K) : lin (unlin s) = s := by
  simp only [lin, unlin, spread_sq]
  have h1 : (2 * 1 : ZMod 64) = 2 := by decide
  have h2 : (2 * 2 : ZMod 64) = 4 := by decide
  have h3 : (2 * 4 : ZMod 64) = 8 := by decide
  have h4 : (2 * 8 : ZMod 64) = 16 := by decide
  have h5 : (2 * 16 : ZMod 64) = 32 := by decide
  have h6 : (2 * 32 : ZMod 64) = 0 := by decide
  rw [h1, spread_sq, h2, spread_sq, h3, spread_sq, h4, spread_sq, h5, spread_sq, h6, spread_zero]
theorem unlin_lin (s : State K) : unlin (lin s) = s := by
  have := lin_unlin s
  simp only [lin, unlin] at this ⊢
  rw [spread_comm 32 1, spread_comm 16 1, spread_comm 8 1, spread_comm 4 1, spread_comm 2 1]; exact this
end Two
theorem spread_add (e) (s t : State K) : spread e (s + t) = spread e s + spread e t := by
  ext i j; simp [spread]; ring
theorem lin_add (s t : State K) : lin (s + t) = lin s + lin t := spread_add 1 s t
theorem unlin_add (s t : State K) : unlin (s + t) = unlin s + unlin t := by simp [unlin, spread_add]

theorem unbox_sbox : ∀ x : Fin 5 → ZMod 2, unbox (sbox x) = x := by decide +kernel
theorem sbox_unbox : ∀ x : Fin 5 → ZMod 2, sbox (unbox x) = x := by decide +kernel
theorem layer_layer (f g : (Fin 5 → K) → Fin 5 → K) (h : ∀ x, f (g x) = x) (s) : layer f (layer g s) = s := by
  ext i j; exact congrFun (h (column s j)) i
theorem unround_round (r) (s : State (ZMod 2)) : unround r (round r s) = s := by
  rw [unround, round, unlin_lin, layer_layer _ _ unbox_sbox, add_assoc, add_self, add_zero]
theorem round_unround (r) (s : State (ZMod 2)) : round r (unround r s) = s := by
  rw [unround, round, add_assoc, add_self, add_zero, layer_layer _ _ sbox_unbox, lin_unlin]
theorem inverse : Inverse := fun a n => by
  induction n with
  | zero => exact fun _ => ⟨rfl, rfl⟩
  | succ n ih => exact fun s => ⟨by rw [fwd, back, unround_round, (ih s).1], by rw [fwd, back, (ih _).2, round_unround]⟩
/-- Ascon's rounds a, …, a + n − 1 as a permutation of the states of bits. -/
def rounds (a n : ℕ) : Equiv.Perm (State (ZMod 2)) :=
  ⟨fwd a n, back a n, fun s => (inverse a n s).1, fun s => (inverse a n s).2⟩
/-- P, with the twelve rounds undone as its inverse. -/
def P : Equiv.Perm (State (ZMod 2)) :=
  ⟨perm, back 0 12, fun s => by rw [perm_eq, (inverse 0 12 s).1], fun s => by rw [perm_eq, (inverse 0 12 s).2]⟩
theorem P_apply (s) : P s = perm s := rfl
theorem fwd_perm (s) : fwd 11 1 (fwd 0 11 s) = perm s := (perm_eq s).symm
theorem back_perm (s) : back 11 1 (perm s) = fwd 0 11 s := by rw [← fwd_perm, (inverse 11 1 _).1]
theorem unlin_perm (s) : unlin (perm s) = layer sbox (fwd 0 11 s + const 11) := by rw [perm_eq]; exact unlin_lin _
theorem fwd_add (a m n) (s : State K) : fwd a (m + n) s = fwd (a + m) n (fwd a m s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc, fwd, fwd, ih, add_assoc]

theorem keyed_bits (f : (Fin 5 → ZMod 2) → Fin 5 → ZMod 2) (a c) (k : Key (ZMod 2)) :
    keyed f a c k (k.1 * k.2) = layer f (c + put a k) := by
  ext i j
  have e : layer f (c + put a k) i j = layer f (c + put a (fun _ => k.1 j, fun _ => k.2 j)) i j := by
    simp only [layer]; congr 1; ext i; simp only [column, put, Pi.add_apply]; split_ifs <;> rfl
  rw [e]; simp only [keyed, Pi.mul_apply]
  generalize k.1 j = u; generalize k.2 j = v
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h01 u with rfl | rfl <;> rcases h01 v with rfl | rfl
  · simp
  · linear_combination h2 (layer f (c + put a (fun _ => 0, fun _ => 0)) i j)
  · linear_combination h2 (layer f (c + put a (fun _ => 0, fun _ => 0)) i j)
  · linear_combination 2 * h2 (layer f (c + put a (fun _ => 0, fun _ => 0)) i j) +
      h2 (layer f (c + put a (fun _ => 1, fun _ => 0)) i j) + h2 (layer f (c + put a (fun _ => 0, fun _ => 1)) i j)
theorem first_bits (h) (k : Key (ZMod 2)) : first h k (k.1 * k.2) = fwd 0 1 (h + put 1 k) := by
  rw [first, keyed_bits]; simp only [fwd, round, add_zero]; congr 2; abel
theorem last_bits (y) (k : Key (ZMod 2)) : last y k (k.1 * k.2) = back 11 1 (y + lin (put 3 k)) := by
  rw [last, keyed_bits]; simp only [back, unround, add_zero, unlin_add, unlin_lin]
theorem add_eq_zero_iff (s t : State (ZMod 2)) : s + t = 0 ↔ s = t :=
  ⟨fun h => by rw [← add_zero s, ← add_self t, ← add_assoc, h, zero_add], fun h => h ▸ add_self s⟩
theorem eq_back_iff (a n) (s t : State (ZMod 2)) : s = back a n t ↔ fwd a n s = t :=
  ⟨fun h => h ▸ (inverse a n t).2, fun h => h ▸ (inverse a n s).1.symm⟩
theorem callExact : CallExact := fun h y m k => by
  simp only [Bool.forall_bool, call, add_eq_zero_iff, eq_back_iff, first_bits, last_bits]
  have e1 : ∀ s : State (ZMod 2), fwd 4 2 (fwd 1 3 (fwd 0 1 s)) = fwd 0 6 s := fun _ => rfl
  have e2 : ∀ s : State (ZMod 2), fwd 11 1 (fwd 9 2 (fwd 6 3 (fwd 0 6 s))) = perm s := fun s => (perm_eq s).symm
  rw [e1, F, middle, ← e2]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨by rw [h, add_assoc, add_self, add_zero], rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by rw [add_assoc, add_self, add_zero]⟩
theorem meetExact : MeetExact := fun h y k => by
  have e : ∀ s : State (ZMod 2), fwd 11 1 (fwd 7 4 (fwd 1 6 (fwd 0 1 s))) = perm s := fun s => (perm_eq s).symm
  simp only [meet, add_eq_zero_iff, eq_back_iff, first_bits, last_bits, e, F]
  exact ⟨fun a => by rw [a, add_assoc, add_self, add_zero], fun a => by rw [a, add_assoc, add_self, add_zero]⟩
end Vrf.Ascon
