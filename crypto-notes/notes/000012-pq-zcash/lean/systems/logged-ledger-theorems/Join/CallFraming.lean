import Mathlib
/-! Framing of calls as byte strings: fields, zero fill, a 7-byte word i + 2^51 t. The fill is any function of the
length; the function that reads the strings is arbitrary. -/
namespace LoggedLedger.Frame
abbrev Byte := Fin 256
abbrev Str := List Byte
/-- Words of n bytes. -/
abbrev Wd (n : ℕ) := {s : Str // s.length = n}
/-- The low k bytes of n, least first. -/
def le : ℕ → ℕ → Str
  | 0, _ => []
  | k + 1, n => Fin.ofNat 256 n :: le k (n / 256)
@[simp] theorem le_len : ∀ k n, (le k n).length = k
  | 0, _ => rfl
  | k + 1, _ => congrArg (· + 1) (le_len k _)
theorem le_inj : ∀ {k a b}, a < 256 ^ k → b < 256 ^ k → le k a = le k b → a = b
  | 0, _, _, ha, hb, _ => by omega
  | k + 1, a, b, ha, hb, e => by
    obtain ⟨e1, e2⟩ := List.cons.inj e
    have := le_inj (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at ha)) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hb)) e2
    have : a % 256 = b % 256 := congrArg Fin.val e1
    omega
theorem le_iff {k a b} (ha : a < 256 ^ k) (hb : b < 256 ^ k) : le k a = le k b ↔ a = b := ⟨le_inj ha hb, congrArg _⟩
def zero (n : ℕ) : Str := List.replicate n 0
@[simp] theorem zero_len (n) : (zero n).length = n := List.length_replicate
@[simp] theorem wd_len {n} (w : Wd n) : w.1.length = n := w.2

/-- A call before framing: tag, number, fields. -/
structure Fr where
  t : ℕ
  i : ℕ
  fs : List Str
def Fr.OK (c : Fr) : Prop := c.t < 32 ∧ c.i < 2 ^ 51
def Fr.str (fill : ℕ → ℕ) (c : Fr) : Str := c.fs.flatten ++ zero (fill c.fs.flatten.length) ++ le 7 (c.i + 2 ^ 51 * c.t)
variable {fill : ℕ → ℕ} {c c' : Fr}
theorem Fr.word (r : c.OK) (r' : c'.OK) (e : c.str fill = c'.str fill) : (c.t = c'.t ∧ c.i = c'.i) ∧
    c.fs.flatten ++ zero (fill c.fs.flatten.length) = c'.fs.flatten ++ zero (fill c'.fs.flatten.length) := by
  obtain ⟨a, b⟩ := List.append_inj' e (by simp)
  obtain ⟨_, _⟩ := r; obtain ⟨_, _⟩ := r'
  have := le_inj (by omega) (by omega) b
  exact ⟨by omega, a⟩
/-- Equal strings and equal total lengths give equal data; equal widths give equal fields. -/
theorem Fr.data (r : c.OK) (r' : c'.OK) (e : c.str fill = c'.str fill) (l : c.fs.flatten.length = c'.fs.flatten.length) :
    c.fs.flatten = c'.fs.flatten := (List.append_inj (word r r' e).2 l).1
theorem Fr.fields (r : c.OK) (r' : c'.OK) (e : c.str fill = c'.str fill) (w : c.fs.map List.length = c'.fs.map List.length) :
    c.fs = c'.fs :=
  List.eq_iff_flatten_eq.2 ⟨data r r' e (by rw [List.length_flatten, List.length_flatten, w]), w⟩
/-- A prefix of fixed widths is read off whatever follows. -/
theorem pre_inj {L L' : List Str} {r r' : Str} (w : L.map List.length = L'.map List.length)
    (e : L.flatten ++ r = L'.flatten ++ r') : L = L' ∧ r = r' :=
  (List.append_inj e (by rw [List.length_flatten, List.length_flatten, w])).imp_left fun a => List.eq_iff_flatten_eq.2 ⟨a, w⟩
theorem widths {α : Type} (f : α → Str) (k : ℕ) (h : ∀ a, (f a).length = k) (l : List α) :
    (l.map f).map List.length = List.replicate l.length k := by
  rw [List.map_map, List.eq_replicate_iff]
  exact ⟨List.length_map _, fun b hb => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hb; exact h a⟩
theorem map_le_inj {k : ℕ} : ∀ {l l' : List ℕ}, (∀ a ∈ l, a < 256 ^ k) → (∀ a ∈ l', a < 256 ^ k) →
    l.map (le k) = l'.map (le k) → l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e => nomatch e
  | _ :: _, [], _, _, e => nomatch e
  | _ :: _, _ :: _, h, h', e => by
    rw [List.forall_mem_cons] at h h'
    rw [le_inj h.1 h'.1 (List.cons.inj e).1, map_le_inj h.2 h'.2 (List.cons.inj e).2]
/-- A string as an integer, least byte first. -/
def val : Str → ℕ
  | [] => 0
  | b :: s => b + 256 * val s
theorem val_lt : ∀ s : Str, val s < 256 ^ s.length
  | [] => Nat.one_pos
  | b :: s => by have := val_lt s; have := b.2; rw [val, List.length_cons, pow_succ]; omega
theorem le_val : ∀ s : Str, le s.length (val s) = s
  | [] => rfl
  | b :: s => by
    have := b.2
    rw [val, List.length_cons, le, show (b + 256 * val s) / 256 = val s by omega, le_val s]
    exact congrArg (· :: s) (Fin.ext (by show (b + 256 * val s) % 256 = b; omega))
theorem le_zero : ∀ k, le k 0 = zero k
  | 0 => rfl
  | k + 1 => congrArg (0 :: ·) (le_zero k)
end LoggedLedger.Frame
