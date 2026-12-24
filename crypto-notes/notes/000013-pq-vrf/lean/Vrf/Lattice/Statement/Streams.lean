import Vrf.Lattice.Spec.Walk
import Vrf.Math.Streams.Statement
/-! # The laws of the draws of SPEC.md section 2, on a uniform stream -/
noncomputable section
namespace Vrf.Lattice.Streams
open Classical Common Vrf.Streams Finset
variable {L : ℕ}

/-- The law of `size` uniform bytes, as an integer. -/
def anyWord (size : ℕ) : PMF ℕ := (unif (Fin (256 ^ size))).map Fin.val
/-- The bytes that one try of Uniform(M) reads, and the number of tries from `start` on. -/
abbrev width (M : ℕ) : ℕ := (bits M + 7) / 8
abbrev room (L start M : ℕ) : ℕ := (L - start) / width M
/-- Fewer than `n` tries of Uniform(M) succeed. -/
def RunsOut (s : Stream L) (start M n : ℕ) : Prop := ((tries s start M).filter (· < M)).length < n
def runOut (L start M n : ℕ) : ENNReal := (unif (Stream L)).toOuterMeasure {s | RunsOut s start M n}
/-- Writes `x j` as word number `j` of `size` bytes from `start` on, for each whole word in the stream. -/
def putWords (s : Stream L) (start size : ℕ) (x : ℕ → ℕ) : Stream L := fun k =>
  if start ≤ k ∧ (k - start) / size < (L - start) / size then Fin.ofNat 256 (x ((k - start) / size) / 256 ^ ((k - start) % size))
  else s k
/-- Overwrites the kept bits of the tries of Uniform(M) by `t`. -/
def putTries (s : Stream L) (start M : ℕ) (t : List ℕ) : Stream L := putWords s start (width M) fun j =>
  word s (start + width M * j) (width M) / 2 ^ bits M * 2 ^ bits M + t.getD j 0
/-- Overwrites the kept bits of the first `n` tries that succeed by `v`. -/
def fill {M n : ℕ} (s : Stream L) (start : ℕ) (v : Fin n → Fin M) : Stream L :=
  putTries s start M (refill (· < M) (tries s start M) (List.ofFn fun i => (v i).val))
/-- Overwrites the first `k` bytes. -/
def overBytes {k : ℕ} (s : Stream L) (u : Fin k → Fin 256) : Stream L := fun i => if h : i.val < k then u ⟨i, h⟩ else s i
/-- Overwrites the first `T` bits. -/
def overBits {T : ℕ} (s : Stream L) (c : Fin T → Bool) : Stream L := fun i => Fin.ofNat 256
  (∑ b : Fin 8, 2 ^ b.val * if h : 8 * i.val + b < T then (c ⟨_, h⟩).toNat else (s i).val / 2 ^ b.val % 2)
/-- The law of `f s a` for a uniform stream `s` and a uniform `a`. -/
abbrev filled {A : Type} [Fintype A] [Nonempty A] (f : Stream L → A → Stream L) : PMF (Stream L) :=
  (unif (Stream L)).bind fun s => (unif A).map (f s)
/-- `read` has the law `law`, independently of `φ`, up to the statistical distance `ε`. -/
def Near {α γ : Type} (read : Stream L → α) (φ : Stream L → γ) (law : PMF α) (ε : ℝ) : Prop :=
  statDist ((unif (Stream L)).map fun s => (read s, φ s)) (both law ((unif (Stream L)).map φ)) ≤ ε

/-- A stream of `L` bytes leaves room for `n` draws with the margin `t`. -/
def Room (L start M n t : ℕ) : Prop :=
  (t + n) * 2 ^ bits M + 2 * (2 ^ bits M - M) * room L start M ≤ (room L start M + 1) * 2 ^ bits M

/-! ## The draws of the scheme -/
variable (P : Params)
/-- The number of ternary draws of a key. -/
def ternaries : ℕ := 256 * (P.n1 + 4 * P.n2 + P.n6 + P.L1.ℓ * P.n1 + P.L2.ℓ * P.n2 + 12 * P.n2 + P.r6 * P.n6 + P.bind)
/-- Each use of Uniform(M), as (start, M, draws): A_1 to A_7, b and the ternaries of the key. -/
def uses : List (ℕ × ℕ × ℕ) := [(0, P.L1.q, 256 * P.n0 * P.n1 * P.L1.ℓ), (0, P.L2.q, 256 * P.n1 * P.n2 * P.L2.ℓ),
  (0, P.q, 256 * P.n2 * P.n2 * 4), (0, P.q, 256 * P.n2 * P.n6 * P.r6), (0, P.q, 256 * P.n6 * P.bind * 1), (0, P.Q, 256 * P.n6),
  (P.afterWeight, 255, ternaries P)]
/-- The streams of the model are long enough for every draw. -/
def Long : Prop := (∀ u ∈ uses P, Room P.stream u.1 u.2.1 u.2.2 3000) ∧ P.afterWeight ≤ P.stream ∧ P.weight ≤ 256 * P.n0 ∧
  P.coin * (P.draws + P.T) ≤ P.stream ∧ P.T ≤ 8 * P.stream ∧ 32 ≤ P.stream ∧ 0 < P.q
/-- Vectors and blocks with independent coefficients of law `p`. -/
def vecLaw (p : PMF ℤ) (n : ℕ) : PMF (Vec n) := each n fun _ => each 256 fun _ => p
def blocksLaw (p : PMF ℤ) (r n : ℕ) : PMF (Blocks r n) := each r fun _ => vecLaw p n
/-- The secrets as the proofs take them. -/
def idealSecrets : PMF (Secrets P) := do
  let s0 ← weighted (256 * P.n0) P.weight
  let s1 ← vecLaw tern _; let s2 ← vecLaw tern _; let s3 ← vecLaw tern _; let s4 ← vecLaw tern _; let s5 ← vecLaw tern _
  let k ← vecLaw tern _
  let e1 ← blocksLaw tern _ _; let e2 ← blocksLaw tern _ _; let e3 ← blocksLaw tern _ _; let e4 ← blocksLaw tern _ _
  let e5 ← blocksLaw tern _ _; let e6 ← blocksLaw tern _ _; let e7 ← blocksLaw tern _ _
  pure ⟨.of _ fun i => if h : i < 256 * P.n0 then s0 ⟨i, h⟩ else 0, s1, s2, s3, s4, s5, k, e1, e2, e3, e4, e5, e6, e7⟩
/-- The representatives in [0, q) of a vector and of a matrix modulo q. -/
def liftVec {q n : ℕ} (b : Fin n → Digest.Poly 256 (ZMod q)) : Vec n := fun l => .of fun u => (b l u).val
def liftMat {q r n n' : ℕ} (A : Fin r → Fin n → Fin n' → Digest.Poly 256 (ZMod q)) : Mat r n n' := fun a i => liftVec (A a i)
/-- Writes a vector or a matrix modulo q into a stream, in the order of section 1. -/
def plantVec {q n : ℕ} [NeZero q] (s : Stream L) (b : Fin n → Digest.Poly 256 (ZMod q)) : Stream L :=
  fill s 0 fun j : Fin (256 * n) => ⟨(b ⟨j / 256, by omega⟩ ⟨j % 256, by omega⟩).val, ZMod.val_lt _⟩
def plantMat {q r n n' : ℕ} [NeZero q] (s : Stream L) (A : Fin r → Fin n → Fin n' → Digest.Poly 256 (ZMod q)) : Stream L :=
  plantVec s fun j : Fin (r * n * n') => A j.divNat.divNat j.divNat.modNat j.modNat

/-- A uniform vector or matrix can be planted in a stream: the result is uniform, and it is read back unless the stream runs
out. So the vector or matrix that a stream gives is uniform within that chance. -/
def Plant : Prop := ∀ (L q r n n' : ℕ) [NeZero q],
  (filled (fun s (b : Fin n → Digest.Poly 256 (ZMod q)) => plantVec (L := L) s b) = unif _ ∧
    (∀ (s : Stream L) (b : Fin n → Digest.Poly 256 (ZMod q)), ¬ RunsOut s 0 q (256 * n) →
      Vec.of n (uniform (plantVec s b) 0 q) = liftVec b) ∧
    statDist ((unif (Stream L)).map fun s => Vec.of n (uniform s 0 q)) ((unif (Fin n → Digest.Poly 256 (ZMod q))).map liftVec) ≤
      (runOut L 0 q (256 * n)).toReal) ∧
  filled (fun s (A : Fin r → Fin n → Fin n' → Digest.Poly 256 (ZMod q)) => plantMat (L := L) s A) = unif _ ∧
    (∀ (s : Stream L) (A : Fin r → Fin n → Fin n' → Digest.Poly 256 (ZMod q)), ¬ RunsOut s 0 q (256 * n' * n * r) →
      Mat.draw r n n' q (plantMat s A) = liftMat A) ∧
    statDist ((unif (Stream L)).map (Mat.draw r n n' q))
      ((unif (Fin r → Fin n → Fin n' → Digest.Poly 256 (ZMod q))).map liftMat) ≤ (runOut L 0 q (256 * n' * n * r)).toReal
/-- The secrets of a key are close to ideal, and independent of the pattern of repeats that may be shown. -/
def Key : Prop := ∀ P, Long P → Near (Secrets.draw P) (Secrets.repeats P) (idealSecrets P) (256 * P.n0 / 2 ^ 191 + 2⁻¹ ^ 3000)
/-- The coins of an attempt are independent and uniform; so are the bits of a challenge and the bytes of an output. -/
def Coins : Prop := ∀ P, Long P →
  ((unif P.Stream).map fun s (i : Fin (P.draws + P.T)) => coin P s i) = each _ (fun _ => anyWord P.coin) ∧
  (unif P.Stream).map challenge = (unif (Fin P.T → Bool)).map (fun c j => ((c j).toNat : ℤ)) ∧
  (unif P.Stream).map output = unif Output
/-- The four sets have long streams, and each use runs out with chance at most 2^-3000. -/
def Sets : Prop := (∀ P ∈ [cat1, cat3, cat5, tight], Long P) ∧
  ∀ P, Long P → ∀ u ∈ uses P, runOut P.stream u.1 u.2.1 u.2.2 ≤ 2⁻¹ ^ 3000
end Vrf.Lattice.Streams
