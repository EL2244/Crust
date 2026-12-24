import Mathlib
import Vrf.Lattice.Spec.Bytes
/-! # Integers, packed strings and lists of vectors: round trips and lengths -/
namespace Vrf.Lattice
open Common (Bytes)

@[simp] theorem le_nil : le [] = 0 := rfl
theorem le_cons (a : Fin 256) (b : Bytes) : le (a :: b) = a + 256 * le b := by simp [le, Nat.ofDigits_cons]
theorem le_append (a b : Bytes) : le (a ++ b) = le a + 256 ^ a.length * le b := by simp [le, Nat.ofDigits_append]
theorem le_lt (b : Bytes) : le b < 256 ^ b.length := by
  induction b with
  | nil => simp
  | cons a b ih => have := a.isLt; rw [le_cons, List.length_cons, pow_succ]; omega
@[simp] theorem toLE_length (n a : ℕ) : (toLE n a).length = n := List.length_ofFn
theorem toLE_succ (n a : ℕ) : toLE (n + 1) a = Fin.ofNat 256 a :: toLE n (a / 256) := by
  simp [toLE, List.ofFn_succ, pow_succ', Nat.div_div_eq_div_mul]
theorem le_toLE_mod (n a : ℕ) : le (toLE n a) = a % 256 ^ n := by
  induction n generalizing a with
  | zero => simp [toLE, Nat.mod_one]
  | succ n ih => rw [toLE_succ, le_cons, ih, pow_succ', Nat.mod_mul]; rfl
theorem le_toLE {n a : ℕ} (h : a < 256 ^ n) : le (toLE n a) = a := by rw [le_toLE_mod, Nat.mod_eq_of_lt h]
theorem toLE_le (b : Bytes) : toLE b.length (le b) = b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    have := a.isLt
    rw [List.length_cons, toLE_succ, le_cons, show (a + 256 * le b) / 256 = le b by omega, ih]
    exact congrArg (· :: b) (Fin.ext (by simp only [Fin.val_ofNat]; omega))
theorem le_inj {a b : Bytes} (hl : a.length = b.length) (h : le a = le b) : a = b := by rw [← toLE_le a, hl, h, toLE_le]
theorem toLE_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (h : toLE n a = toLE n b) : a = b := by
  rw [← le_toLE ha, h, le_toLE hb]

/-! ## Digits -/
theorem ofDigits_lt {B : ℕ} {a : List ℕ} (h : ∀ x ∈ a, x < B) : Nat.ofDigits B a < B ^ a.length := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have := ih fun y hy => h y (by simp [hy]); have := h x (by simp)
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ']; nlinarith
theorem ofDigits_digit {B : ℕ} {a : List ℕ} (hB : 0 < B) (h : ∀ x ∈ a, x < B) (i : ℕ) :
    Nat.ofDigits B a / B ^ i % B = a.getD i 0 := by
  induction a generalizing i with
  | nil => simp
  | cons x a ih =>
    have hx := h x (by simp)
    rw [Nat.ofDigits_cons]
    cases i with
    | zero => simp [Nat.mod_eq_of_lt hx]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx, zero_add,
        ih fun y hy => h y (by simp [hy])]; rfl
theorem ofDigits_ofFn (B n a : ℕ) : Nat.ofDigits B (List.ofFn fun i : Fin n => a / B ^ i.val % B) = a % B ^ n := by
  induction n generalizing a with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, pow_succ', Nat.mod_mul, ← ih]
    simp [pow_succ', Nat.div_div_eq_div_mul]

/-! ## Packing -/
@[simp] theorem pack_length (L : ℕ) (a : List ℕ) : (pack L a).length = a.length * L / 8 := toLE_length ..
theorem unpack_lt (L : ℕ) (b : Bytes) (i : ℕ) : unpack L b i < 2 ^ L := Nat.mod_lt _ (by positivity)
theorem pow_256 (n : ℕ) : 256 ^ n = 2 ^ (8 * n) := by rw [pow_mul]; rfl
theorem le_pack {L : ℕ} {a : List ℕ} (h8 : 8 ∣ a.length * L) (h : ∀ x ∈ a, x < 2 ^ L) :
    le (pack L a) = Nat.ofDigits (2 ^ L) a :=
  le_toLE (by rw [pow_256, Nat.mul_div_cancel' h8, mul_comm, pow_mul]; exact ofDigits_lt h)
theorem unpack_pack {L : ℕ} {a : List ℕ} (h8 : 8 ∣ a.length * L) (h : ∀ x ∈ a, x < 2 ^ L) (i : ℕ) :
    unpack L (pack L a) i = a.getD i 0 := by
  rw [unpack, le_pack h8 h, pow_mul, ofDigits_digit (by positivity) h]
/-- An entry that lies inside a string does not depend on what follows. -/
theorem unpack_append {L i : ℕ} {b : Bytes} (h : L * (i + 1) ≤ 8 * b.length) (r : Bytes) :
    unpack L (b ++ r) i = unpack L b i := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
  rw [unpack, unpack, le_append, pow_256, he, mul_add, mul_one, pow_add, pow_add, mul_assoc, mul_assoc,
    Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
theorem pack_unpack {L n : ℕ} {b : Bytes} (h : n * L = 8 * b.length) :
    pack L (List.ofFn fun i : Fin n => unpack L b i) = b := by
  simp only [pack, unpack, pow_mul, ofDigits_ofFn, List.length_ofFn, h]
  rw [← pow_mul, mul_comm L, h, ← pow_256, Nat.mod_eq_of_lt (le_lt b), Nat.mul_div_cancel_left _ (by norm_num), toLE_le]
theorem pack_inj {L : ℕ} {a a' : List ℕ} (hl : a.length = a'.length) (h8 : 8 ∣ a.length * L) (h : ∀ x ∈ a, x < 2 ^ L)
    (h' : ∀ x ∈ a', x < 2 ^ L) (e : pack L a = pack L a') : a = a' :=
  List.ext_getElem hl fun i h₁ h₂ => by
    rw [← List.getD_eq_getElem _ 0 h₁, ← List.getD_eq_getElem _ 0 h₂, ← unpack_pack h8 h, e, unpack_pack (hl ▸ h8) h']
theorem le_two_pow_bits (M : ℕ) : M ≤ 2 ^ bits M := by have := Nat.lt_size_self (M - 1); unfold bits; omega

/-! ## Lists of rows of one length -/
section Rows
variable {α : Type} {n w : ℕ}
theorem length_rows {g : Fin n → List α} (h : ∀ i, (g i).length = w) : (List.ofFn g).flatten.length = w * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ, List.flatten_cons, List.length_append, h, ih fun i => h _]; ring
theorem getD_rows {g : Fin n → List α} (h : ∀ i, (g i).length = w) (i : Fin n) {u : ℕ} (hu : u < w) (d : α) :
    (List.ofFn g).flatten.getD (w * i + u) d = (g i).getD u d := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine i.cases ?_ fun i => ?_
    · rw [Fin.val_zero, mul_zero, zero_add, List.getD_append _ _ _ _ (by rwa [h])]
    · rw [List.getD_append_right _ _ _ _ (by rw [h, Fin.val_succ]; nlinarith), h, ← ih fun i => h _]
      congr 1; rw [Fin.val_succ, mul_add]; omega
theorem rows_inj {g g' : Fin n → List α} (h : ∀ i, (g i).length = (g' i).length)
    (e : (List.ofFn g).flatten = (List.ofFn g').flatten) : g = g' := by
  induction n with
  | zero => exact Subsingleton.elim ..
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatten_cons] at e
    obtain ⟨e₁, e₂⟩ := List.append_inj e (h 0)
    exact funext (Fin.cases e₁ (congrFun (ih (fun i => h _) e₂)))
theorem flatMap_length {β : Type} {f : β → List α} (h : ∀ b, (f b).length = w) (l : List β) :
    (l.flatMap f).length = w * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons]; ring
theorem flatMap_inj {β : Type} {f f' : β → List α} (h : ∀ b b', (f b).length = (f' b').length) {l l' : List β}
    (hl : l.length = l'.length) (e : l.flatMap f = l'.flatMap f') : l.map f = l'.map f' := by
  induction l generalizing l' with
  | nil => cases l' with | nil => rfl | cons => simp at hl
  | cons b l ih =>
    cases l' with
    | nil => simp at hl
    | cons b' l' =>
      obtain ⟨e₁, e₂⟩ := List.append_inj (by simpa only [List.flatMap_cons] using e) (h b b')
      rw [List.map_cons, List.map_cons, e₁, ih (by simpa using hl) e₂]
theorem rows_range (f : ℕ → α) (w n : ℕ) :
    (List.ofFn fun i : Fin n => (List.range w).map fun u => f (w * i + u)).flatten = (List.range (w * n)).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ_last, List.flatten_append, mul_add, mul_one, List.range_add, List.map_append, ← ih]
    simp [Function.comp_def]
end Rows

/-! ## Vectors and blocks as lists -/
variable {r n : ℕ}
@[simp] theorem Vec.of_apply (f : ℕ → ℤ) (k : ℕ) (i : Fin n) (u : Fin 256) : Vec.of n f k i u = f (k + 256 * i + u) := rfl
@[simp] theorem Blocks.of_apply (f : ℕ → ℤ) (k : ℕ) (a : Fin r) (i : Fin n) (u : Fin 256) :
    Blocks.of r n f k a i u = f (k + 256 * n * a + 256 * i + u) := rfl
@[simp] theorem Vec.list_length (v : Vec n) : v.list.length = 256 * n := length_rows fun _ => List.length_ofFn
@[simp] theorem Blocks.list_length (v : Blocks r n) : v.list.length = 256 * n * r := length_rows fun _ => Vec.list_length _
theorem Vec.list_getD (v : Vec n) (i : Fin n) (u : Fin 256) (d : ℤ) : v.list.getD (256 * i + u) d = v i u := by
  refine (getD_rows (g := fun i => List.ofFn fun u : Fin 256 => v i u) (fun _ => List.length_ofFn) i u.isLt d).trans ?_
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact u.isLt), List.getElem_ofFn]
theorem Blocks.list_getD (v : Blocks r n) (a : Fin r) (i : Fin n) (u : Fin 256) (d : ℤ) :
    v.list.getD (256 * n * a + 256 * i + u) d = v a i u := by
  rw [Blocks.list, add_assoc, getD_rows (fun _ => Vec.list_length _) a (by omega), Vec.list_getD]
theorem Vec.mem_list {v : Vec n} {x : ℤ} : x ∈ v.list ↔ ∃ i u, v i u = x := by
  simp only [Vec.list, List.mem_flatten, List.mem_ofFn]
  exact ⟨fun ⟨_, ⟨i, hi⟩, h⟩ => ⟨i, List.mem_ofFn.1 (hi ▸ h)⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, List.mem_ofFn.2 h⟩⟩
theorem Blocks.mem_list {v : Blocks r n} {x : ℤ} : x ∈ v.list ↔ ∃ a i u, v a i u = x := by
  simp only [Blocks.list, List.mem_flatten, List.mem_ofFn]
  exact ⟨fun ⟨_, ⟨i, hi⟩, h⟩ => ⟨i, Vec.mem_list.1 (hi ▸ h)⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, Vec.mem_list.2 h⟩⟩
theorem Vec.of_list (v : Vec n) : Vec.of n (v.list.getD · 0) = v :=
  funext fun i => funext fun u => by simpa using v.list_getD i u 0
theorem Blocks.of_list (v : Blocks r n) : Blocks.of r n (v.list.getD · 0) = v :=
  funext fun a => funext fun i => funext fun u => by simpa using v.list_getD a i u 0
theorem Vec.list_inj {v v' : Vec n} (h : v.list = v'.list) : v = v' := by rw [← v.of_list, h, v'.of_list]
theorem Blocks.list_inj {v v' : Blocks r n} (h : v.list = v'.list) : v = v' := by rw [← v.of_list, h, v'.of_list]
theorem Vec.list_of (f : ℕ → ℤ) (k : ℕ) : (Vec.of n f k).list = (List.range (256 * n)).map fun j => f (k + j) := by
  rw [← rows_range, Vec.list]
  refine congrArg (List.flatten <| List.ofFn ·) (funext fun i => ?_)
  show (List.ofFn fun u : Fin 256 => f (k + 256 * i + u)) = _
  exact List.ext_getElem (by rw [List.length_ofFn, List.length_map, List.length_range]) fun u _ _ => by
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, ← add_assoc]
theorem Blocks.list_of (f : ℕ → ℤ) (k : ℕ) : (Blocks.of r n f k).list = (List.range (256 * n * r)).map fun j => f (k + j) := by
  rw [← rows_range, Blocks.list]
  exact congrArg (List.flatten <| List.ofFn ·) (funext fun a => by simp only [Blocks.of, Vec.list_of, add_assoc])
theorem Vec.of_congr {f g : ℕ → ℤ} {k k' : ℕ} (h : ∀ j < 256 * n, f (k + j) = g (k' + j)) : Vec.of n f k = Vec.of n g k' :=
  Vec.list_inj (by rw [Vec.list_of, Vec.list_of]; exact List.map_congr_left fun j hj => h j (List.mem_range.1 hj))
theorem Blocks.of_congr {f g : ℕ → ℤ} {k k' : ℕ} (h : ∀ j < 256 * n * r, f (k + j) = g (k' + j)) :
    Blocks.of r n f k = Blocks.of r n g k' :=
  Blocks.list_inj (by rw [Blocks.list_of, Blocks.list_of]; exact List.map_congr_left fun j hj => h j (List.mem_range.1 hj))
end Vrf.Lattice
