import OTCombiners.Background.Protocols
/-! # Putting several strings into one, and writing an element of a finite set as a string -/
noncomputable section
namespace OTCombiners.Converse

variable {K n : ℕ} {l : Bitstring}

/-- Cut a string, or pad it with zeros, to `n` bits. -/
def pad (n : ℕ) (l : Bitstring) : Bitstring := l.takeD n false

@[simp] theorem length_pad : (pad n l).length = n := List.takeD_length ..

theorem pad_eq_take (n : ℕ) (l : Bitstring) : pad n l = l.take n ++ List.replicate (n - l.length) false := by
  induction l generalizing n with
  | nil => simp [pad]
  | cons b l ih => cases n <;> simp_all [pad]

theorem pad_of_le (h : l.length ≤ n) : pad n l = l ++ List.replicate (n - l.length) false := by
  rw [pad_eq_take, List.take_of_length_le h]

theorem pad_of_eq (h : l.length = n) : pad n l = l := by simp [pad_of_le h.le, h]

theorem ofFn_fit : List.ofFn (fit l : Tape n) = pad n l := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [pad_eq_take, fit, List.getElem_ofFn]
  grind

theorem fit_pad {k : ℕ} (h : k ≤ n) : (fit (pad n l) : Tape k) = fit l := by
  funext i
  simp [← ofFn_fit, fit, i.2.trans_le h]

/-- One string for each run, in `n` bits each. -/
def join (n : ℕ) (f : Fin K → Bitstring) : Bitstring := (List.ofFn fun r => pad n (f r)).flatten

def piece (n r : ℕ) (l : Bitstring) : Bitstring := (l.drop (r * n)).take n

theorem join_succ (f : Fin (K + 1) → Bitstring) : join n f = pad n (f 0) ++ join n fun r : Fin K => f r.succ := by
  simp only [join, List.ofFn_succ, List.flatten_cons]

@[simp] theorem length_join (f : Fin K → Bitstring) : (join n f).length = K * n := by
  induction K with
  | zero => simp [join]
  | succ K ih => rw [join_succ, List.length_append, ih, length_pad, Nat.succ_mul, Nat.add_comm]

theorem piece_join_append (f : Fin K → Bitstring) (r : Fin K) : piece n r (join n f ++ l) = pad n (f r) := by
  induction K with
  | zero => exact r.elim0
  | succ K ih =>
    rw [join_succ, List.append_assoc]
    cases r using Fin.cases with
    | zero => simp [piece]
    | succ r =>
      rw [piece, Fin.val_succ, Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' length_pad]
      exact ih _ r

theorem piece_join (f : Fin K → Bitstring) (r : Fin K) : piece n r (join n f) = pad n (f r) := by
  simpa using piece_join_append (n := n) (l := []) f r

theorem piece_pad_join {L : ℕ} (h : K * n ≤ L) (f : Fin K → Bitstring) (r : Fin K) :
    piece n r (pad L (join n f)) = pad n (f r) := by
  rw [pad_of_le (by rwa [length_join]), piece_join_append]

variable {X : Type} [Fintype X]

/-- One bit for each element of `X`, of which only that of `x` is set. -/
def marker (x : X) : Tape (Fintype.card X) := fun i => i = Fintype.equivFin X x

def write (x : X) : Bitstring := List.ofFn (marker x)

def read [Nonempty X] (l : Bitstring) : X := Function.invFun marker (fit l)

theorem read_pad_write [Nonempty X] (h : Fintype.card X ≤ n) (x : X) : read (pad n (write x)) = x := by
  rw [read, fit_pad h, write, fit_ofFn]
  exact Function.leftInverse_invFun (fun x y e => by simpa [marker] using congrFun e (Fintype.equivFin X x)) x

end OTCombiners.Converse
