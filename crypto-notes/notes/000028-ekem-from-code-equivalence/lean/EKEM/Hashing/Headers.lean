import EKEM.Background.Strings
import EKEM.Hashing.Reprogramming

/-! # Domain separation

Byte number 15 of an input tells which of the scheme's functions it belongs to. -/

noncomputable section
namespace EKEM

variable {a k j i : ℕ} {x y z : List Bool}

@[simp] theorem length_slice : (slice a k x).length = k := length_first

theorem slice_append_left (h : x.length = k) : slice 0 k (x ++ y) = x := by
  refine (first_eq_first.2 fun i hi => ?_).trans (first_padded h)
  rw [Nat.zero_add, padded_append, ite_eq_left (h ▸ hi)]

theorem slice_all (h : x.length = k) : slice 0 k x = x := by simpa using slice_append_left (y := []) h

theorem slice_append_right (h : x.length = a) : slice a k (x ++ y) = slice 0 k y :=
  first_eq_first.2 fun i _ => by rw [padded_append, ite_eq_right (by omega)]; congr 1; omega

theorem slice_add : slice a (k + j) x = slice a k x ++ slice (a + k) j x := by
  simp only [slice, first_add, Nat.add_assoc]

@[simp] theorem length_header : (header j y).length = 1024 := length_first

theorem padded_header (h : i < 888) : padded (header j y ++ z) (136 + i) = padded y i := by
  rw [padded_append, ite_eq_left (by rw [length_header]; omega), header, padded_first, decide_eq_true (by omega),
    Bool.true_and, padded_append, ite_eq_right (by simp [setByte])]
  simp [setByte]

theorem slice_header (h : a + k ≤ 888) : slice (136 + a) k (header j y ++ z) = slice a k y :=
  first_eq_first.2 fun i hi => by rw [Nat.add_assoc, padded_header (by omega)]

theorem pairIn_header : pairIn (header j y ++ z) = slice 0 784 y := slice_header (a := 0) (by omega)

/-- The number `j` of an input that begins with `[j, x]`. -/
def domain (x : List Bool) : ℕ := number (slice 120 8 x)

@[simp] theorem domain_header_append : domain (header j y ++ z) = j % 256 := by
  refine (congrArg number ((first_eq_first.2 fun i hi => ?_).trans (first_padded length_binary))).trans
    (number_binary_eq_mod (a := 8) (i := j))
  rw [padded_append, ite_eq_left (by rw [length_header]; omega), header, padded_first, decide_eq_true (by omega),
    Bool.true_and, List.append_assoc, padded_append, ite_eq_left (by simp; omega), padded_append, ite_eq_right (by simp)]
  simp

@[simp] theorem domain_header : domain (header j y) = j % 256 := by
  simpa only [List.append_nil] using domain_header_append (z := [])

/-! ## What each function reads -/

variable {H H' : Hash} {pk : PublicKey}

@[simp] theorem length_keyId : (keyId H pk).length = 256 := by simp [keyId, longId]

theorem tree_congr (h : ∀ x, domain x = j % 256 → H x = H' x) : tree H j = tree H' j := by
  funext x y
  simp only [tree, h _ domain_header_append]

theorem longId_congr (h : ∀ x, domain x ∈ [7, 8] → H x = H' x) : longId H = longId H' := by
  funext pk
  rw [longId, tree_congr (H' := H') fun x hx => h x (by simp [hx]), h _ (by simp), longId]

theorem keyId_congr (h : ∀ x, domain x ∈ [7, 8] → H x = H' x) : keyId H = keyId H' := by
  funext pk
  rw [keyId, longId_congr h, keyId]

theorem digest_congr (h : ∀ x, domain x ∈ [7, 8, 11, 16] → H x = H' x) : digest H = digest H' := by
  have h' (x) (hx : domain x ∈ [7, 8]) := h x (List.mem_append_left [11, 16] hx)
  funext pk ct
  rw [digest, longId_congr h', keyId_congr h', tree_congr (H' := H') fun x hx => h x (by simp [hx]),
    h _ (by simp), digest]

theorem expand_congr (h : ∀ x, domain x = 9 → H x = H' x) : expand H = expand H' := by
  funext seed
  rw [expand, h _ domain_header, expand]

end EKEM
