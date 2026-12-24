import Reads
import ConcreteFields
/-! Runs V and V' with the BLAKE3 compression function on signatures from the Rust signer and hints from the circuit. -/
open Finset BigOperators Polynomial
namespace AesLineSignature
open Line Line.Par OracleChains

/-! V' in a form that runs: values at ω in place of polynomials -/
section values
variable {E : Type} [Field E] [Algebra B E] [CharP E 2]
def sqr : ℕ → E → E
  | 0, a => a
  | n + 1, a => sqr n (a * a)
lemma sqr_eq (n) (a : E) : sqr n a = a ^ 2 ^ n := by
  induction n generalizing a with
  | zero => simp [sqr]
  | succ n ih => rw [sqr, ih, ← sq, ← pow_mul, pow_succ']
def basisAt (n : ℕ) (ω : E) (k : ℕ) : E := ∏ j ∈ (range n).erase k, (nd k - nd j)⁻¹ * (ω - nd j)
lemma basis_eval (n) (ω : E) (k) : (Lagrange.basis (range n) nd k).eval ω = basisAt n ω k := by
  simp [Lagrange.basis, Lagrange.basisDivisor, eval_prod, basisAt]
variable (be : Fin 16 → E) (ψ Δ χ ω : E)
def HcAt (o' : E) (o : Fin 4 → E) (y : ℕ → E) : E := ∑ k ∈ range 19, (if k = 0 then
  o' + ∑ i : Fin 4, χ ^ (i.1 + 1) * o i + ∑ r : Fin 9, (ψ ^ 2 ^ 4) ^ (r.1 + 1) * y (r.1 + 1) else y k) * basisAt 19 ω k
lemma Hc_eval [Finite E] (o' o y) : (Hc ψ χ o' o y).eval ω = HcAt ψ χ ω o' o y := by
  simp only [Hc, HcAt, Lagrange.interpolate_apply, eval_finset_sum, eval_mul, eval_C, basis_eval]
def HsAt (q : I → E) : E :=
  let l := Vector.ofFn fun r : Fin 10 => basisAt 10 ω r
  let S := Vector.ofFn fun j : Fin 16 => ∑ r : Fin 10, q (false, r, j) * l[r]
  let T := Vector.ofFn fun j : Fin 16 => ∑ r : Fin 10, q (true, r, j) * l[r]
  let H (i : Fin 5) : E :=
    let Λ := ∑ r : Fin 10, (ψi ψ i / ψ ^ 2 ^ 4) ^ r.1 * l[r]
    let n (c : Fin 5 → B) (j : Fin 16) := sqr (128 - i) (be j * algebraMap B E (c i))
    (Λ + l[0]) * (∑ j, n Nc j * ∑ d, algebraMap B E (IM d) * S[rot j d]) +
      ψi ψ i ^ 10 * (l[0] * ∑ j, n Nc j * S[j]) + ψi ψ i * (Λ * ∑ j, n Mc j * T[SR j])
  (ψ ^ 2 ^ 4) ^ 10 * ∑ j, be j * (S[j] * T[j]) + Δ / ψ ^ 2 ^ 4 * H 0 + ∑ i : Fin 4, χ ^ (i.1 + 1) * H i.succ
lemma Hs_eval [Fintype E] (c : Fintype.card E = 2 ^ 128) (q) : (Hs be ψ Δ q χ).eval ω = HsAt be ψ Δ χ ω q := by
  have r : ∀ (i : Fin 5) (a : E), rt i a = sqr (128 - i) a := fun i a => frob_inj i <| by
    beta_reduce
    rw [rt_pow, sqr_eq, ← pow_mul, ← pow_add, Nat.sub_add_cancel (by omega), ← c, FiniteField.pow_card]
  simp only [Hs, HsAt, Hi, fJ, fI, fL, bS, bT, bΛ, itp, lam, sR, tR, r, eval_add, eval_mul, eval_smul, eval_finset_sum,
    basis_eval, smul_eq_mul, Fin.getElem_fin, Vector.getElem_ofFn]
  rfl
end values

variable (h : Point K → Out K) (κ : Fin 10 → E) (ak : Out K) (m : Fin 4 → K) (σ : Sig K) (a : Env.Hint E K)
def run3 (z : E) : Bool := decide (((Env.ch2 h ak m σ).2.2.1 % 2 ^ 6 = 0 ∧ env.ψ h ak m σ ≠ 0) ∧
  bytes (env.ch3 h ak m σ z).1 = (σ.x, 0) ∧ (env.ch3 h ak m σ z).2.1.1 % 2 ^ 4 = 0 ∧ σ.x ≠ 0)
def runV : Bool := run3 h ak m σ (env.Zv h κ ak m σ)
def runV' : Bool :=
  let ψ := env.ψ h ak m σ; let c4 := env.ch4 h κ ak m σ a; let c5 := env.ch5 h κ ak m σ a
  let χ := env.pr c4.1; let ω := sqr 32 (env.pr c5.1)
  run3 h ak m σ (env.Zh h κ ak m σ a) && decide (c4.2.2.1 % 2 ^ 5 = 0 ∧ c5.2.2.1 % 2 ^ 7 = 0 ∧
    HcAt ψ χ ω a.o' (fun i => env.pair (pad a.o) (2 * i)) (fun k => env.pair (pad a.y) (2 * (k - 1))) =
      HsAt beta ψ (env.Δ σ) χ ω (env.S.mB (env.conts σ)))
/-- If a table T agrees with h at the points that V lists, running V on T decides V on h. -/
theorem runV_iff (T) (q : (env.reads T κ ak m σ).all fun p => T p = h p) :
    runV T κ ak m σ ↔ env.V h κ ak m σ :=
  decide_eq_true_iff.trans (env.V_congr κ ak m σ (by simpa using q))
theorem runV'_iff (T) (q : (env.reads' T κ ak m σ a).all fun p => T p = h p) :
    runV' T κ ak m σ a ↔ env.V' h κ ak m σ a := by
  rw [← env.V'_congr κ ak m σ a (by simpa using q), runV', Env.V', Bool.and_eq_true, decide_eq_true_iff, sqr_eq]
  dsimp only
  rw [Hc_eval, Hs_eval _ _ _ _ _ (by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd _ _), Fintype.card_prod, card_K, ← pow_add])]
  exact and_congr decide_eq_true_iff .rfl

/-- one BLAKE3 compression with length 64 and flags 27, at the address of Section A -/
def blake (z : Point K) : Out K := Id.run do
  let t := 13 * 2 ^ 54 + z.1.1.1.1 * 2 ^ 50 + z.1.1.2.1.1 * 2 ^ 46 + z.1.1.2.2.1 * 2 ^ 38 + z.1.2.1
  let w := ((List.ofFn z.2).flatMap fun a => [a.1.toUInt32, (a.1 / 2 ^ 32).toUInt32]).toArray
  let mut v := w.extract 0 8 ++
    #[0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, t.toUInt32, (t / 2 ^ 32).toUInt32, 64, 27]
  let mut b := w.extract 8 24
  let ror (x k : UInt32) := x >>> k ||| x <<< (32 - k)
  for _ in [:7] do
    for (i, j, k, l, n) in [(0, 4, 8, 12, 0), (1, 5, 9, 13, 2), (2, 6, 10, 14, 4), (3, 7, 11, 15, 6),
        (0, 5, 10, 15, 8), (1, 6, 11, 12, 10), (2, 7, 8, 13, 12), (3, 4, 9, 14, 14)] do
      for (x, r, s) in [(b[n]!, 16, 12), (b[n + 1]!, 8, 7)] do
        v := v.set! i (v[i]! + v[j]! + x)
        v := v.set! l (ror (v[l]! ^^^ v[i]!) r)
        v := v.set! k (v[k]! + v[l]!)
        v := v.set! j (ror (v[j]! ^^^ v[k]!) s)
    b := #[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8].map (b[·]!)
  let o (i : ℕ) := K.of ((v[2 * i]! ^^^ v[2 * i + 8]!).toNat + 2 ^ 32 * (v[2 * i + 1]! ^^^ v[2 * i + 9]!).toNat)
  return ((o 0, o 1), o 2, o 3)

/-! A table holds one output for each address, so that no call is computed twice. -/
def slot (z : Point K) : ℕ := 4096 * z.1.1.1.1 + 256 * z.1.1.2.1.1 + z.1.1.2.2.1
def tabH (T : Array (Out K)) (z : Point K) : Out K := T.getD (slot z) 0
def fill (T : Array (Out K)) (n : ℕ) (f : (Point K → Out K) → List (Point K)) : Array (Out K) :=
  (List.range n).foldl (fun T i => ((f (tabH T))[i]?).elim T fun z => T.set! (slot z) (blake z)) T

def test (name : String) (w : Array ℕ) (y : Array ℕ) : IO Unit := do
  let g (i : ℕ) := K.of w[i]!
  let gid := blake (((10, 15, 0), 0), fun j => .of ([1, 2, 3, 4, 1, 0, 15, 0x07050c06].getD j 0))
  let ak := top gid (chain blake 0 0 gid (fun n => if n < 20 then g (4 + n) else 0) 3)
  let κ (r : Fin 10) := env.pair g (4 + 2 * r)
  let m (j : Fin 4) := g j
  let σ : Sig K := ⟨fun e k => g (24 + 91 * e + k), fun e k => g (76 + 91 * e + k),
    fun e l k => let p := 79 + 91 * e.1 + 9 * l.1 + 3 * k.1; ((g p, g (p + 1)), g (p + 2)),
    fun k => g (1389 + k), fun k => g (1393 + k), g 1401, g 1402, fun e => β w[1403 + e.1]!, .ofNat _ w[1418]!⟩
  let a : Env.Hint E K := ⟨env.pair (K.of y[·]!) 0, fun k => .of y[2 + k.1]!, fun k => .of y[11 + k.1]!, .ofNat _ y[10]!⟩
  let T := fill (.replicate 65536 0) 158 fun h => Env.paths h σ ++ env.chains h ak m σ 0
  let z := env.Zv (tabH T) κ ak m σ
  let T1 := fill T 7 fun h => (env.chains h ak m σ z).drop 8
  let T2 := fill T 13 fun h => (env.chains' h κ ak m σ a).drop 8
  IO.println s!"{name}: tables agree {(env.reads (tabH T1) κ ak m σ).all fun p => tabH T1 p = blake p} {
    (env.reads' (tabH T2) κ ak m σ a).all fun p => tabH T2 p = blake p}, V {runV (tabH T1) κ ak m σ}, V' {
    runV' (tabH T2) κ ak m σ a}"
#print axioms runV_iff
#print axioms runV'_iff
end AesLineSignature

/-- arguments: line_vectors.txt and line_hints.txt; with none, their lines are read from standard input -/
def main (files : List String) : IO Unit := do
  let l ← if files.isEmpty then (← IO.getStdin).lines else (·.flatten) <$> files.toArray.mapM fun f => IO.FS.lines ⟨f⟩
  let num (s : String) (k : ℕ) := (l.filter (·.startsWith s)).map fun x => ((x.splitOn " ").drop k).toArray.map (·.toNat!)
  for (w, y) in (num "Four" 2).zip (num "Hints" 1) do
    AesLineSignature.test "honest" w y
    AesLineSignature.test "message changed" (w.modify 0 (· ^^^ 1)) y
    AesLineSignature.test "hint y changed" w (y.modify 46 (· ^^^ 1))
