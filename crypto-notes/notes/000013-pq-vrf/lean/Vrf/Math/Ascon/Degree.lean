import Vrf.Math.Ascon.Main
import Vrf.Math.Sumcheck
/-! Degrees of Ascon's rounds along a curve of states, and the test vector. -/
namespace Vrf.Ascon
variable {K : Type} [CommRing K]

/-- Each entry is a polynomial of degree at most d in the parameter. -/
def Deg (d : ℕ) (s : K → State K) : Prop := ∀ i j, Math.Sumcheck.IsPoly d fun t => s t i j
def DegLane (d : ℕ) (s : K → Lane K) : Prop := ∀ j, Math.Sumcheck.IsPoly d fun t => s t j
variable {d e : ℕ} {s s' : K → State K}
theorem Deg.mono (h : Deg d s) (hd : d ≤ e) : Deg e s := fun i j => (h i j).mono hd
theorem Deg.const (d) (c : State K) : Deg d fun _ => c := fun _ _ => Math.Sumcheck.IsPoly.const _ _
theorem Deg.add (h : Deg d s) (h' : Deg d s') : Deg d fun t => s t + s' t := fun i j => (h i j).add (h' i j)
theorem Deg.spread (h : Deg d s) (e) : Deg d fun t => spread e (s t) := fun i _ => ((h i _).add (h i _)).add (h i _)
theorem Deg.lin (h : Deg d s) : Deg d fun t => lin (s t) := h.spread 1
theorem Deg.unlin (h : Deg d s) : Deg d fun t => unlin (s t) := (((((h.spread _).spread _).spread _).spread _).spread _).spread _
theorem Deg.sbox (h : Deg d s) : Deg (2 * d) fun t => layer sbox (s t) := fun i j => by
  have h1 : ∀ a, Math.Sumcheck.IsPoly (2 * d) fun t => s t a j := fun a => (h a j).mono (by omega)
  have h2 : ∀ a b, Math.Sumcheck.IsPoly (2 * d) fun t => s t a j * s t b j := fun a b => ((h a j).mul (h b j)).mono (by omega)
  fin_cases i <;> simp only [layer, Ascon.sbox, column, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] <;> repeat' first | exact h2 _ _ | exact h1 _ | exact Math.Sumcheck.IsPoly.const _ _ | apply Math.Sumcheck.IsPoly.add
theorem Deg.unbox (h : Deg d s) : Deg (3 * d) fun t => layer unbox (s t) := fun i j => by
  have h1 : ∀ a, Math.Sumcheck.IsPoly (3 * d) fun t => s t a j := fun a => (h a j).mono (by omega)
  have h2 : ∀ a b, Math.Sumcheck.IsPoly (3 * d) fun t => s t a j * s t b j := fun a b => ((h a j).mul (h b j)).mono (by omega)
  have h3 : ∀ a b c, Math.Sumcheck.IsPoly (3 * d) fun t => s t a j * s t b j * s t c j :=
    fun a b c => (((h a j).mul (h b j)).mul (h c j)).mono (by omega)
  fin_cases i <;> simp only [layer, Ascon.unbox, column, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] <;>
    repeat' first | apply Math.Sumcheck.IsPoly.add | exact h3 _ _ _ | exact h2 _ _ | exact h1 _ | exact Math.Sumcheck.IsPoly.const _ _
theorem Deg.round (h : Deg d s) (r) : Deg (2 * d) fun t => round r (s t) := (h.add (Deg.const _ _)).sbox.lin
theorem Deg.unround (h : Deg d s) (r) : Deg (3 * d) fun t => unround r (s t) := h.unlin.unbox.add (Deg.const _ _)
theorem Deg.fwd (h : Deg d s) (a n) : Deg (2 ^ n * d) fun t => fwd a n (s t) := by
  induction n with
  | zero => exact h.mono (by omega)
  | succ n ih => exact (ih.round _).mono (by rw [pow_succ]; nlinarith)
theorem Deg.back (h : Deg d s) (a n) : Deg (3 ^ n * d) fun t => back a n (s t) := by
  induction n generalizing s d with
  | zero => exact h.mono (by omega)
  | succ n ih => exact (ih (h.unround _)).mono (by rw [pow_succ]; nlinarith)
variable {k : K → Key K} {z : K → Lane K}
theorem Deg.put (a) (h1 : DegLane d fun t => (k t).1) (h2 : DegLane d fun t => (k t).2) : Deg d fun t => put a (k t) :=
  fun i j => by
    simp only [Ascon.put]; split_ifs
    exacts [h1 j, h2 j, Math.Sumcheck.IsPoly.const _ _]
theorem Deg.keyed (f a) (c : State K) (h1 : DegLane d fun t => (k t).1) (h2 : DegLane d fun t => (k t).2) (h3 : DegLane d z) :
    Deg d fun t => keyed f a c (k t) (z t) :=
  fun _ j => (((Math.Sumcheck.IsPoly.const _ _).add ((h1 j).smul _)).add ((h2 j).smul _)).add ((h3 j).smul _)
theorem Deg.first (c : State K) (h1 : DegLane d fun t => (k t).1) (h2 : DegLane d fun t => (k t).2) (h3 : DegLane d z) :
    Deg d fun t => first c (k t) (z t) := (Deg.keyed _ _ _ h1 h2 h3).lin
theorem Deg.last (c : State K) (h1 : DegLane d fun t => (k t).1) (h2 : DegLane d fun t => (k t).2) (h3 : DegLane d z) :
    Deg d fun t => last c (k t) (z t) := (Deg.keyed _ _ _ h1 h2 h3).add (Deg.const _ _)
/-- The constraints of a call have degree 9. -/
theorem Deg.call (h y : State K) (h1 : DegLane d fun t => (k t).1) (h2 : DegLane d fun t => (k t).2) (h3 : DegLane d z)
    (hm : Deg d s) (b) : Deg (9 * d) fun t => call h y (k t) (z t) (s t) b := by
  cases b
  · exact (((Deg.first h h1 h2 h3).fwd 1 3).mono (by omega)).add (hm.back 4 2)
  · exact ((hm.fwd 6 3).mono (by omega)).add ((Deg.last y h1 h2 h3).back 9 2)
theorem Deg.meet (h y : State K) (h1 : DegLane d fun t => (k t).1) (h2 : DegLane d fun t => (k t).2) (h3 : DegLane d z) :
    Deg (81 * d) fun t => meet h y (k t) (z t) :=
  (((Deg.first h h1 h2 h3).fwd 1 6).mono (by omega)).add ((Deg.last y h1 h2 h3).back 7 4)

/-! ## The vector, through 64-bit words -/
def words (x : Fin 5 → BitVec 64) : State (ZMod 2) := fun i => lane (x i)
def roundW (r : ℕ) (x : Fin 5 → BitVec 64) : Fin 5 → BitVec 64 :=
  let (a, b, c, d, e) := (x 0, x 1, x 2 ^^^ rc r, x 3, x 4)
  let f := fun (y : BitVec 64) (m n : ℕ) => y ^^^ y.rotateRight m ^^^ y.rotateRight n
  ![f (a ^^^ b ^^^ (a &&& b) ^^^ c ^^^ (b &&& c) ^^^ d ^^^ (b &&& e)) 19 28,
    f (a ^^^ b ^^^ c ^^^ (b &&& c) ^^^ d ^^^ (b &&& d) ^^^ (c &&& d) ^^^ e) 61 39,
    f (BitVec.allOnes 64 ^^^ b ^^^ c ^^^ e ^^^ (d &&& e)) 1 6,
    f (a ^^^ b ^^^ c ^^^ d ^^^ (a &&& d) ^^^ e ^^^ (a &&& e)) 10 17,
    f (b ^^^ (a &&& b) ^^^ d ^^^ e ^^^ (b &&& e)) 7 41]
theorem words_round (r x) : words (roundW r x) = round r (words x) := by
  have c : ∀ i, i ≠ 2 → (const r i : Lane (ZMod 2)) = 0 := fun i h => by ext j; simp [const, h]
  ext i j
  fin_cases i <;>
    simp [words, roundW, round, lin, spread, layer, column, sbox, turns, lane_xor, lane_and, lane_ones, lane_rot, lane_const, c]
def fwdW : ℕ → (Fin 5 → BitVec 64) → List (BitVec 64)
  | 0, x => List.ofFn x
  | n + 1, x => (fun l => List.ofFn (roundW n fun i => l.getD i 0)) (fwdW n x)
theorem words_fwd (n x) : words (fun i => (fwdW n x).getD i 0) = fwd 0 n (words x) := by
  have : ∀ y : Fin 5 → BitVec 64, (fun i : Fin 5 => (List.ofFn y).getD i 0) = y := fun y => by
    ext1 i; fin_cases i <;> rfl
  induction n with
  | zero => rw [fwdW, this]; rfl
  | succ n ih => rw [fwdW, this, words_round, ih, fwd, zero_add]
theorem vector : Vector := by
  have h : fwdW 12 ![0x0000080100cc0002, 0, 0, 0, 0] =
    [0x9b1e5494e934d681, 0x4bc3a01e333751d2, 0xae65396c6b34b81a, 0x3c7fd4a4d56a4db3, 0x1a5c464906c5976d] := by decide +kernel
  have := words_fwd 12 ![0x0000080100cc0002, 0, 0, 0, 0]
  rw [h] at this
  have e : ∀ a b c d e, words ![a, b, c, d, e] = ![lane a, lane b, lane c, lane d, lane e] := fun _ _ _ _ _ => by
    ext1 i; fin_cases i <;> rfl
  rw [Vector, perm_eq, ← e, ← e, ← this]
  congr 1; ext1 i; fin_cases i <;> rfl
end Vrf.Ascon
