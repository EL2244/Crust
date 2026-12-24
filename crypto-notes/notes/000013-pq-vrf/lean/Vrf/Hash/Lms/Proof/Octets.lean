import Vrf.Hash.Lms.Statement.Standard
import Standards.Basic.Lemmas
/-! Strings of the model and strings of note 000014. -/
namespace Vrf.Hash.Lms
open Common Standards.Rfc8554
open Standards (first bytesBE bytesLE natOfBytesBE natOfBytesLE)
@[simp] theorem octets_append (x y : Bytes) : octets (x ++ y) = octets x ++ octets y := List.map_append
@[simp] theorem octets_nil : octets [] = [] := rfl
@[simp] theorem octets_cons (a) (y : Bytes) : octets (a :: y) = .ofFin a :: octets y := rfl
@[simp] theorem octets_length (x : Bytes) : (octets x).length = x.length := List.length_map _
theorem octets_inj {x y : Bytes} (h : octets x = octets y) : x = y :=
  List.map_injective_iff.2 (fun _ _ e => BitVec.ofFin.inj e) h
theorem octets_onto (y : Standards.Bytes) : ∃ x, y = octets x := ⟨y.map (·.toFin), by simp [octets, Function.comp_def]⟩
theorem octets_take (n) (x : Bytes) : (octets x).take n = octets (x.take n) := List.map_take.symm
theorem octets_drop (n) (x : Bytes) : (octets x).drop n = octets (x.drop n) := List.map_drop.symm
@[simp] theorem vec_list {n k} (x : Str n) (h : k = n) : (vec x h).toList = octets (.ofFn x) := by
  subst h; simp [vec, octets, List.map_ofFn, Function.comp_def, Vector.toList_ofFn]
theorem vec_inj {n k} {x y : Str n} {h : k = n} : vec x h = vec y h ↔ x = y :=
  ⟨fun e => List.ofFn_injective (octets_inj (by simpa using congrArg Vector.toList e)), fun e => e ▸ rfl⟩
theorem first_vec {n k} {x : Str n} {X : Standards.Bytes} {h} (e : k = n) (a : X.take n = octets (.ofFn x)) : first k X h = vec x e := by
  subst e; exact Vector.toList_inj.1 (by simpa using a)
theorem flatten_vec {n k p} (y : Fin p → Str n) (h : k = n) :
    (Vector.ofFn fun i => vec (y i) h).flatten.toList = octets (List.ofFn fun i => List.ofFn (y i)).flatten := by
  rw [octets, List.map_flatten, List.map_ofFn]
  simp [← Vector.toList_toArray, Vector.flatten, Function.comp_def, Array.toList_flatten, List.map_ofFn, -Vector.toList_toArray]
  exact congrArg (fun f => (List.ofFn f).flatten) (funext fun i => (vec_list _ h).trans (by simp [octets, List.map_ofFn, Function.comp_def]))
theorem be_length (n a) : (be n a).length = n := by simp [be]
theorem bytes_be {n} (x : BitVec (8 * n)) : (bytesBE x).toList = octets (be n x.toNat) := by
  refine List.ext_getElem (by simp [be_length]) fun i h _ => BitVec.eq_of_toNat_eq ?_
  simp [bytesBE, bytesLE, octets, be, Nat.shiftRight_eq_div_pow, pow_mul]
@[simp] theorem u32_list (a h) : (u32str a h).toList = octets (be 4 a) := bytes_be (n := 4) _
@[simp] theorem u16_list (a h) : (u16str a h).toList = octets (be 2 a) := bytes_be (n := 2) _
@[simp] theorem u8_list (a h) : (u8str a h).toList = [.ofFin (.ofNat _ a)] := (bytes_be (n := 1) _).trans (by simp [be, octets])
theorem be_four (a) : be 4 a = [.ofNat _ (a / 256 ^ 3), .ofNat _ (a / 256 ^ 2), .ofNat _ (a / 256 ^ 1), .ofNat _ (a / 256 ^ 0)] := rfl
theorem read_four (a b c d : Fin 256) {X h} (e : X.take 4 = octets [a, b, c, d]) :
    (strTou32 (first 4 X h)).val = 256 ^ 3 * a + 256 ^ 2 * b + 256 * c + d := by
  simp only [strTou32, Standards.val_mod, Standards.toList_first, e, octets, natOfBytesBE, natOfBytesLE, List.map, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.foldr, BitVec.toNat_ofFin]
  omega
theorem read_be {a : Fin (2 ^ 32)} {X h} (e : X.take 4 = octets (be 4 a)) : strTou32 (first 4 X h) = a :=
  Fin.ext ((read_four _ _ _ _ e).trans (by simp only [Fin.val_ofNat]; omega))
theorem be_read {X h} : X.take 4 = octets (be 4 (strTou32 (first 4 X h))) := by
  obtain ⟨x, rfl⟩ := octets_onto X
  obtain ⟨a, b, c, d, r, rfl⟩ : ∃ a b c d r, x = a :: b :: c :: d :: r := by
    rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩ <;> first | exact ⟨_, _, _, _, _, rfl⟩ | simp at h
  rw [read_four a b c d rfl, be_four, octets_take]
  refine congrArg octets ?_
  simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, Fin.ext_iff, Fin.val_ofNat, and_true]
  omega
theorem ix_val {a} (h : a < 2 ^ 32) : (ix a).val = a := Nat.mod_eq_of_lt h
/-- Piece i of a list of pieces of one length. -/
theorem piece {α : Type} {n} (L : List (List α)) (h : ∀ x ∈ L, x.length = n) (r) (i) (hi : i < L.length) :
    ((L.flatten ++ r).drop (n * i)).take n = L[i] := by
  induction L generalizing i with
  | nil => cases hi
  | cons x L ih =>
    have l := h x (by simp)
    cases i with
    | zero => simp [← l]
    | succ i =>
      rw [List.flatten_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' l]
      exact ih (fun y m => h y (by simp [m])) i (by simpa using hi)
theorem nodes_length (l : List Node) : (l.map List.ofFn).flatten.length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.flatten_cons, List.length_append, ih, List.length_ofFn, List.length_cons]; omega
theorem is_str {n} (X : Standards.Bytes) (h : X.length = n) : ∃ y : Str n, X = octets (.ofFn y) := by
  obtain ⟨x, rfl⟩ := octets_onto X
  obtain rfl : x.length = n := by simpa using h
  exact ⟨x.get, by simp⟩
theorem is_nodes {c} (X : Standards.Bytes) (h : X.length = 32 * c) :
    ∃ y : Fin c → Node, X = octets (List.ofFn fun i => .ofFn (y i)).flatten := by
  induction c generalizing X with
  | zero => exact ⟨nofun, by simpa using h⟩
  | succ c ih =>
    obtain ⟨a, e⟩ := is_str (n := 32) (X.take 32) (by rw [List.length_take]; omega)
    obtain ⟨y, f⟩ := ih (X.drop 32) (by rw [List.length_drop]; omega)
    exact ⟨Fin.cons a y, by
      rw [List.ofFn_succ, List.flatten_cons, octets_append]; exact (List.take_append_drop 32 X).symm.trans (by rw [e, f]; rfl)⟩
theorem cut_off {α : Type} (X : List α) (a n) : X.drop a = (X.drop a).take n ++ X.drop (a + n) := by
  rw [← List.drop_drop, List.take_append_drop]
end Vrf.Hash.Lms
