import Garbling.Common.Queries
import Garbling.Definitions.Scheme
import Shared.Probability.Basic

/-! # Writing and reading strings -/

noncomputable section
namespace Garbling.Separation
open Classical

variable {k m n : ℕ}

/-- Cut a string, or pad it with zeros. -/
def resize (w : Word k) : Word n := fun i => if h : i.val < k then w ⟨i, h⟩ else false

@[simp] theorem resize_self (w : Word n) : resize w = w := funext fun i => dite_eq_left i.2

theorem resize_resize (le : k ≤ n) (w : Word k) : resize (resize w : Word n) = w :=
  funext fun i => by simp [resize, i.2.trans_le le]

/-- The bit `b` followed by `w`, padded with zeros. -/
def tagged (b : Bool) (w : Word k) : Word n := resize (Fin.cons b w : Word (k + 1))

def tag (w : Word n) : Bool := (resize w : Word 1) 0

def untag (w : Word n) : Word k := Fin.tail (resize w : Word (k + 1))

theorem tag_tagged (lt : k < n) (b : Bool) (w : Word k) : tag (tagged b w : Word n) = b := by
  simp [tag, tagged, resize, Nat.zero_lt_of_lt lt]

theorem untag_tagged (lt : k < n) (b : Bool) (w : Word k) : untag (tagged b w : Word n) = w := by
  rw [untag, tagged, resize_resize lt, Fin.tail_cons]

/-- Read an answer as a string of `n` bits. An error is read as zeros. -/
def toWord (n : ℕ) : Answer → Word n
  | .bits v => fun i => v.getD i false
  | _ => fun _ => false

@[simp] theorem toWord_word (w : Word n) : toWord n (.word w) = w := funext fun i => by simp [toWord, Answer.word]

@[simp] theorem word_inj {v w : Word n} : Answer.word v = .word w ↔ v = w := by simp [Answer.word, List.ofFn_inj]

/-- An event that determines a uniform string of `n ≥ κ` bits has probability at most `2 ^ (-κ)`. -/
theorem pr_word_le {κ : ℕ} (le : κ ≤ n) {E : Word n → Prop} (unique : ∀ v w, E v → E w → v = w) :
    (unif (Word n)).pr E ≤ 1 / 2 ^ κ := by
  by_cases h : ∃ w, E w
  · obtain ⟨w, hw⟩ := h
    refine (Law.pr_mono _ fun v hv => unique v w hv hw).trans ?_
    exact le_of_eq_of_le (by rw [pr_unif_eq]; simp) (one_div_pow_le_one_div_pow_of_le one_le_two le)
  · rw [Law.pr_eq_zero _ fun w hw => h ⟨w, hw⟩]; positivity

/-- The point `⟨r, i⟩` that is hashed for the label of `b` on input `i`. -/
def point (r : List Bool) (i : ℕ) (b : Bool) : List Bool :=
  b :: (r ++ List.ofFn fun j : Fin (i.log2 + 1) => i.testBit j)

theorem length_point (r : List Bool) (i : ℕ) (b : Bool) : (point r i b).length = r.length + (i.log2 + 1) + 1 := by
  simp only [point, List.length_cons, List.length_append, List.length_ofFn]

theorem point_inj {r r' : Word k} {i i' : ℕ} {b b' : Bool} (h : point (List.ofFn r) i b = point (List.ofFn r') i' b') :
    r = r' ∧ i = i' ∧ b = b' := by
  obtain ⟨hb, h⟩ := List.cons.inj h
  obtain ⟨hr, hi⟩ := List.append_inj h (by simp)
  have digit (i j : ℕ) : (List.ofFn fun j : Fin (i.log2 + 1) => i.testBit j)[j]?.getD false = i.testBit j := by
    rw [List.getElem?_ofFn]
    split_ifs with lt
    · rfl
    · exact (Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))).symm
  exact ⟨List.ofFn_injective hr, Nat.eq_of_testBit_eq fun j => by rw [← digit i, hi, digit], hb⟩

/-- A garbled circuit followed by labels. -/
def flat (p : Word n × (Fin m → Word k)) : List Bool := List.ofFn p.1 ++ (List.ofFn fun i => List.ofFn (p.2 i)).flatten

theorem length_flat (p : Word n × (Fin m → Word k)) : (flat p).length = n + m * k := by simp [flat, Function.comp_def]

theorem flat_injective : Function.Injective (flat (n := n) (m := m) (k := k)) := by
  intro p p' h
  obtain ⟨circuit, labels⟩ := List.append_inj h (by simp)
  have each := List.ofFn_injective (List.eq_iff_flatten_eq.2 ⟨labels, by simp [Function.comp_def]⟩)
  exact Prod.ext (List.ofFn_injective circuit) (funext fun i => List.ofFn_injective (congrFun each i))

/-- Read a string as a garbled circuit followed by labels. -/
def parse : List Bool → Word n × (Fin m → Word k) := Function.invFun flat

@[simp] theorem parse_flat (p : Word n × (Fin m → Word k)) : parse (flat p) = p :=
  Function.leftInverse_invFun flat_injective p

theorem law_flat : law (flat (n := n) (m := m) (k := k)) = randomString (n + m * k) := by
  let read (p : Word n × (Fin m → Word k)) : Word (n + m * k) := toWord _ (.bits (flat p))
  have write (p) : List.ofFn (read p) = flat p :=
    List.ext_getElem (by rw [List.length_ofFn, length_flat]) fun i _ h => by simp [read, toWord, h]
  have bij : Function.Bijective read := (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun p p' h => flat_injective (by rw [← write, h, write]), by simp [pow_add, ← pow_mul, Nat.mul_comm]⟩
  rw [randomString, ← law_comp (law_bijective bij)]
  exact law_congr fun p => (write p).symm

/-- The beginning of a uniform string is uniform. -/
theorem law_toWord (le : k ≤ n) : (law fun w : Word n => toWord k (.word w)) = unif (Word k) := by
  have := Law.pi_map_comp (fun _ : Fin n => unif Bool) (Fin.castLE_injective le)
  rw [← unif_pi, ← unif_pi] at this
  rw [← this]
  exact law_congr fun w => funext fun i => by simp [toWord, Answer.word, i.2.trans_le le, Fin.castLE]

end Garbling.Separation
