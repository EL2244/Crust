import Vrf.Lattice.Spec.Keys
/-! # Executable forms: stored vectors, long integers, and products in R as products of integers -/
namespace Vrf.Lattice.Exec
open Common (Bytes)

/-! ## Stored vectors. A function of the model is stored once and then read through its view. -/
abbrev TP := Vector ℤ 256
abbrev TV (n : ℕ) := Vector TP n
abbrev TB (r n : ℕ) := Vector (TV n) r
def tabP (a : R) : TP := Vector.ofFn a
def tabV {n : ℕ} (v : Vec n) : TV n := Vector.ofFn fun i => tabP (v i)
def tabB {r n : ℕ} (v : Blocks r n) : TB r n := Vector.ofFn fun a => tabV (v a)
def viewP (a : TP) : R := .of fun u => a[u]
def viewV {n : ℕ} (v : TV n) : Vec n := fun i => viewP v[i]
def viewB {r n : ℕ} (v : TB r n) : Blocks r n := fun a => viewV v[a]
@[simp] theorem view_tabP (a : R) : viewP (tabP a) = a := Digest.Poly.ext fun u => Vector.getElem_ofFn u.isLt
@[simp] theorem view_tabV {n : ℕ} (v : Vec n) : viewV (tabV v) = v := by funext i; simp [viewV, tabV]
@[simp] theorem view_tabB {r n : ℕ} (v : Blocks r n) : viewB (tabB v) = v := by funext i; simp [viewB, tabB]
/-- An array, with 0 past its end. -/
def viewN (a : Array ℕ) (i : ℕ) : ℤ := (a.getD i 0 : ℕ)

/-! ## Long integers, by halving -/
/-- Appends the first `n` digits of `x` in base 2^w. -/
def splitInto (w : ℕ) : (n x : ℕ) → Array ℕ → Array ℕ
  | 0, _, a => a
  | 1, x, a => a.push (x &&& (1 <<< w - 1))
  | n + 2, x, a => let h := n / 2 + 1
    splitInto w (n + 2 - h) (x >>> (w * h)) (splitInto w h (x &&& (1 <<< (w * h) - 1)) a)
  termination_by n => n
  decreasing_by all_goals omega
def split (w n x : ℕ) : Array ℕ := splitInto w n x (.emptyWithCapacity n)
/-- The sum of f (k + i)·2^(wi) over i < n. -/
def join (w : ℕ) (f : ℕ → ℤ) (k : ℕ) : (n : ℕ) → ℤ
  | 0 => 0
  | 1 => f k
  | n + 2 => let h := n / 2 + 1; join w f k h + join w f (k + h) (n + 2 - h) <<< (w * h)
  termination_by n => n
  decreasing_by all_goals omega
def ofDigits (w : ℕ) (a : Array ℕ) : ℕ := (join w (viewN a) 0 a.size).toNat
def le (b : Bytes) : ℕ := ofDigits 8 (b.toArray.map Fin.val)
def toLE (n a : ℕ) : Bytes := (split 8 n a).toList.map (Fin.ofNat 256)
def pack (L : ℕ) (a : List ℕ) : Bytes := toLE (a.length * L / 8) (ofDigits L a.toArray)

/-! ## Products -/
/-- The value at X = 2^w. -/
def value (w : ℕ) (a : R) : ℤ := join w (at' a) 0 256
/-- The element with coefficients below 2^(w - 1) in size whose value is N modulo M = 2^(256w) + 1. Here O has all digits 2^(w - 1). -/
def unvalue (w : ℕ) (M O N : ℤ) : TP :=
  let d := split w 256 ((N + O) % M).toNat; let h : ℤ := 2 ^ (w - 1); Vector.ofFn fun u => viewN d u - h
def Every (p : ℤ → Prop) (a : R) : Prop := ∀ u, p (a u)
instance (p : ℤ → Prop) [h : DecidablePred p] (a : R) : Decidable (Every p a) := @Nat.decidableForallFin _ _ fun u => h (a u)
abbrev Small (b : ℤ) (a : R) : Prop := Every (fun x => -b ≤ x ∧ x ≤ b) a
/-- A layer with the values of its elements, for factors c and z up to `b` in size. -/
structure Fast (r n n' : ℕ) where
  K : Layer r n n'
  (w : ℕ) (q b M O : ℤ) (ok : Bool) (t : Vector (Vector ℤ n) r) (A : Vector (Vector (Vector ℤ n') n) r)
  hM : M = 2 ^ (256 * w) + 1
  hO : O = join w (fun _ => 2 ^ (w - 1)) 0 256
  ht : t = .ofFn fun a => .ofFn fun i => value w (K.t a i)
  hA : A = .ofFn fun a => .ofFn fun i => .ofFn fun l => value w (K.A a i l)
  hok : ok → (∀ a i, Small q (K.t a i) ∧ ∀ l, Small q (K.A a i l)) ∧ 256 * (n' + 1) * q * b < 2 ^ (w - 1) ∧ 0 < w
def Fast.make {r n n' : ℕ} (q b : ℕ) (K : Layer r n n') : Fast r n n' :=
  let w := (256 * (n' + 1) * q * b).log2 + 2
  ⟨K, w, q, b, _, _, decide ((∀ a i, Small q (K.t a i) ∧ ∀ l, Small q (K.A a i l)) ∧ 256 * (n' + 1) * (q : ℤ) * b < 2 ^ (w - 1) ∧ 0 < w),
    _, _, rfl, rfl, rfl, rfl, of_decide_eq_true⟩
/-- c·t + A·z. -/
def Fast.phase {r n n' : ℕ} (F : Fast r n n') (c : R) (z : Vec n') : TB r n :=
  if F.ok ∧ Small F.b c ∧ ∀ l, Small F.b (z l) then
    let vc := value F.w c; let vz : Vector ℤ n' := .ofFn fun l => value F.w (z l)
    .ofFn fun a => .ofFn fun i => unvalue F.w F.M F.O (Fin.foldl n' (fun s l => s + F.A[a][i][l] * vz[l]) (vc * F.t[a][i]))
  else tabB (F.K.phase c z)
/-- X^j·f. -/
def shift (j : ℕ) (f : R) : R := .of fun u =>
  if j < 256 then if j ≤ u then at' f (u - j) else -at' f (256 + u - j) else (X ^ j * f) u
end Vrf.Lattice.Exec
