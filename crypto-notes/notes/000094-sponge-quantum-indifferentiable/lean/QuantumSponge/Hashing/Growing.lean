import QuantumSponge.Hashing.Scheme
import QuantumSponge.Simulator

/-! # The simulator for a hash function (Lemma 10.2 and Appendix B)

It is the algorithm of Section 8.2 on the infinite tree of all paths. Beside its inner part, each path has a register for the
bits that the random oracle does not provide. That register is written in the Hadamard basis, so that it starts as zero.
After `t` calls the registers that are not blank lie in a tree with at most `t` vertices, and the memory is finite. -/

noncomputable section
namespace QuantumSponge
open Matrix Shared.Quantum
open scoped Kronecker

/-- The Hadamard transform on one bit. -/
def hadamardBit : Op Bit := of fun x y => (((√2)⁻¹ : ℝ) : ℂ) * if x = 1 ∧ y = 1 then -1 else 1

def hadamardWord (b : ℕ) : Op (Word b) := tensorPi fun _ => hadamardBit

/-- Unpacks the second register by `U`, adds its value `v` to the first, and packs it again. -/
def readOp {R K : Type} [Fintype R] [DecidableEq R] [Add R] [Fintype K] [DecidableEq K] (U : Op K) (v : K → R) : Op (R × K) :=
  (1 : Op R) ⊗ₖ U * basisMap (fun x : R × K => (x.1 + v x.2, x.2)) * (1 : Op R) ⊗ₖ U

/-- The two registers of every path, and the private database. -/
abbrev Records (M Ω G : Type) (b : ℕ) : Type := (List M → Word b × Option G) × Finset (Ω × Word b)

variable {Φ Z M Ω G Msg R A : Type} {b : ℕ}

open Classical in
/-- `B` on a register `R` and the registers of the path `p`. -/
def atPath (p : List M) (B : Op (R × Word b × Option G)) : Op (R × Records M Ω G b) :=
  of fun x' x => if x'.2.2 = x.2.2 ∧ ∀ p', p' ≠ p → x'.2.1 p' = x.2.1 p' then B (x'.1, x'.2.1 p) (x.1, x.2.1 p) else 0

open Classical in
/-- `B` on a register `R` and the private database. -/
def atDatabase (B : Op (R × Finset (Ω × Word b))) : Op (R × Records M Ω G b) :=
  of fun x' x => if x'.2.1 = x.2.1 then B (x'.1, x'.2.2) (x.1, x.2.2) else 0

open Classical in
/-- Adds a constant to the register `R`. -/
def addConstant [Add R] (v : R) : Op (R × Records M Ω G b) := of fun x' x => if x' = (x.1 + v, x.2) then 1 else 0

namespace Scheme
variable (C : Scheme Φ Z M Ω G Msg b)

/-- |T(ω)| + |U| ≤ t. -/
def Fits (t : ℕ) (μ : Records M Ω G b) : Prop :=
  C.prim.IsDatabase μ.2 ∧ ∃ T, C.IsTree T ∧ (∀ p, p ∉ T → μ.1 p = (0, none)) ∧ T.card + μ.2.card ≤ t

/-- The memory after `t` calls. -/
abbrev Memory (t : ℕ) : Type := {μ : Records M Ω G b // C.Fits t μ}

theorem Fits.blank {C : Scheme Φ Z M Ω G Msg b} [Finite M] {t L : ℕ} {μ : Records M Ω G b} (h : C.Fits t μ) (le : t ≤ L)
    {p : List M} (hp : p ∉ C.pathsUpTo L) : μ.1 p = (0, none) := by
  obtain ⟨-, T, tree, blank, small⟩ := h
  exact blank p fun mem => hp (tree.mem_pathsUpTo mem (by omega))

theorem memory_ext [Finite M] {t L : ℕ} (le : t ≤ L) {μ ν : C.Memory t} (cells : ∀ p : C.pathsUpTo L, μ.val.1 p = ν.val.1 p)
    (entries : μ.val.2 = ν.val.2) : μ = ν := by
  refine Subtype.ext (Prod.ext (funext fun p => ?_) entries)
  by_cases hp : p ∈ C.pathsUpTo L
  exacts [cells ⟨p, hp⟩, (μ.2.blank le hp).trans (ν.2.blank le hp).symm]

instance (priority := high) [Finite M] [Fintype Ω] [Fintype G] (t : ℕ) : Fintype (C.Memory t) :=
  have := Finite.of_injective (fun μ : C.Memory t => (fun p : C.pathsUpTo t => μ.val.1 p, μ.val.2)) fun _ _ e =>
    C.memory_ext le_rfl (congrFun (Prod.mk.inj e).1) (Prod.mk.inj e).2
  Fintype.ofFinite _

instance (priority := high) (t : ℕ) : DecidableEq (C.Memory t) := Classical.decEq _

/-- Step 1: the path that holds the inner part of the query. -/
def found (z : Z) (μ : Records M Ω G b) : Option (List M) := C.search (C.prim.point z) fun p => (μ.1 p).2

/-- The edge for which the query asks, if the path found has the value `y`. -/
def edgeOf (z : Z) (y : Word b) (μ : Records M Ω G b) : Option (List M × M) :=
  (C.found z μ).bind fun p => C.edgeAt {q | ¬C.Terminal q.dropLast} (C.prim.point z) p (C.stateAt p y (C.sought (C.prim.point z)))

variable [Fintype Ω] [DecidableEq Ω] [Fintype G] [DecidableEq G] [Inhabited G] [Fintype A] [DecidableEq A] [AddCommGroup A]

/-- Steps 2 and 4: add the value of the path found to a work register. The empty path needs none. -/
def fetch (H : Hash Msg) : Option (List M) → Op (Word b × Records M Ω G b)
  | some (a :: p) => atPath (a :: p) (readOp (hadamardWord b ⊗ₖ 1) fun c => C.value H (a :: p) c.1)
  | _ => addConstant 0

open Classical in
/-- Step 3: add the answer to the response. It comes from the private database, or from one end of the edge. -/
def respond (shown : Word b → A) (H : Hash Msg) (z : Z) : Option (List M × M) → Op (A × Records M Ω G b)
  | none => atDatabase (readOp (C.prim.compress z) fun U => (C.prim.lookup z U).elim 0 shown)
  | some edge =>
    let p := Iteration.source (C.prim.point z) edge
    let answer s := shown (C.reply C.prim.back (C.prim.point z) edge s)
    if p = [] then addConstant (answer C.iv) else
      atPath p (readOp (hadamardWord b ⊗ₖ compression G) fun c => answer (C.stateAt p (C.value H p c.1) (c.2.getD default)))

variable [Finite M] [Fintype Z] [DecidableEq Z]

/-- `fetch`, on the query, the work register and the memory. -/
def fetchStep (H : Hash Msg) (t : ℕ) : Op (((Z × A) × Word b) × C.Memory t) :=
  of fun x' x => if x'.1.1 = x.1.1 then C.fetch H (C.found x.1.1.1 x.2) (x'.1.2, x'.2) (x.1.2, x.2) else 0

/-- `respond`, on the same registers. -/
def respondStep (shown : Word b → A) (H : Hash Msg) (t : ℕ) :
    Matrix (((Z × A) × Word b) × C.Memory (t + 1)) (((Z × A) × Word b) × C.Memory t) ℂ :=
  of fun x' x => if x'.1.1.1 = x.1.1.1 ∧ x'.1.2 = x.1.2 then
    C.respond shown H x.1.1.1 (C.edgeOf x.1.1.1 x.1.2 x.2) (x'.1.1.2, x'.2) (x.1.1.2, x.2) else 0

/-- The work register is zero. -/
def clean {t : ℕ} (x : (Z × A) × C.Memory t) : ((Z × A) × Word b) × C.Memory t := ((x.1, 0), x.2)

/-- One call. That it leaves the work register clean is `steps_mul_clean`. -/
def call (shown : Word b → A) (H : Hash Msg) (t : ℕ) : Matrix ((Z × A) × C.Memory (t + 1)) ((Z × A) × C.Memory t) ℂ :=
  (C.fetchStep H (t + 1) * C.respondStep shown H t * C.fetchStep H t).submatrix C.clean C.clean

omit [Fintype Ω] [DecidableEq Ω] [Fintype G] [DecidableEq G] [Inhabited G] [Finite M] [Fintype Z] [DecidableEq Z] in
theorem fits_blank [Nonempty Φ] : C.Fits 0 (fun _ => (0, none), ∅) :=
  ⟨⟨Classical.arbitrary Φ, fun _ h => by simp at h⟩, ∅, ⟨by simp, by simp, by simp⟩, fun _ _ => rfl, by simp⟩

@[reducible] def party [Nonempty Φ] (shown : Word b → A) : Party (Hash Msg) (Z × A) where
  Memory := C.Memory
  start := ⟨_, C.fits_blank⟩
  call := C.call shown

end Scheme

end QuantumSponge
