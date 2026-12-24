import KeysThatCompose.Background.Groups

/-!
# A tuple of blocks as one block

Write `k` blocks side by side. A key of the cipher encrypts each of them, and a permutation of the `k` places moves them
about. The two commute, so together they are the keys of a new cipher, which is efficient if the old one is.
-/

noncomputable section
namespace KeysThatCompose.Cipher
open Complexity Cryptography

section
variable {G : Type} [Group G] (C : Cipher G) (k : ℕ)

/-- The strings that consist of `k` blocks. -/
def rows : Set (Str (k * C.length)) := {x | ∀ i, (fun j => x (finProdFinEquiv (i, j))) ∈ C.blocks}

/-- Such a string is the same thing as a tuple of blocks. -/
def cut : C.rows k ≃ (Fin k → C.Block) where
  toFun x i := ⟨fun j => x.1 (finProdFinEquiv (i, j)), x.2 i⟩
  invFun Y := ⟨fun m => (Y (finProdFinEquiv.symm m).1).1 (finProdFinEquiv.symm m).2, fun i => by
    simpa only [Equiv.symm_apply_apply] using (Y i).2⟩
  left_inv x := by simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv Y := by simp only [Equiv.symm_apply_apply]

/-- The key `(g, s)` encrypts every block under `g`, and moves the block in place `i` to place `s i`. -/
def tuples : Cipher (G × Key k) where
  length := k * C.length
  blocks := C.rows k
  action :=
    let encrypt (g : G × Key k) (x : C.rows k) := (C.cut k).symm fun i => g.1 • C.cut k x (g.2⁻¹ i)
    { smul := encrypt
      one_smul x := show encrypt 1 x = x by simp [encrypt, Equiv.Perm.one_def]
      mul_smul g h x := show encrypt (g * h) x = encrypt g (encrypt h x) by
        simp [encrypt, mul_smul, Equiv.Perm.mul_def] }

variable {C k}

/-- Write the blocks side by side. -/
def join : (Fin k → C.Block) ≃ (C.tuples k).Block := (C.cut k).symm

theorem smul_join (g : G × Key k) (Y : Fin k → C.Block) : g • join Y = join fun i => g.1 • Y (g.2⁻¹ i) :=
  congrArg (fun Y : Fin k → C.Block => join fun i => g.1 • Y (g.2⁻¹ i)) ((C.cut k).apply_symm_apply Y)

/-- A circuit needs no gates for this. -/
@[fun_prop] theorem isProj_join : IsProj fun Y : Fin k → C.Block => join Y := fun m =>
  .inl ⟨⟨(finProdFinEquiv.symm m.1).1, (finProdFinEquiv.symm m.1).2, m.2⟩, rfl⟩

end

namespace IsEfficient
variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Coded (G n)] {C : ∀ n, Cipher (G n)} {k : ℕ}
  {α : Type} {e : α → Tree} {n : α → ℕ}

theorem ptime_join {Y : ∀ a, Fin k → (C (n a)).Block} (h : IsEfficient C) (hn : PTime e n) (hY : PTime e Y) :
    PTime e fun a => join (Y a) := by
  have := h.length.ptime.pull n hn
  show PTime e fun a (m : Fin (k * (C (n a)).length)) => (Y a (finProdFinEquiv.symm m).1).1 (finProdFinEquiv.symm m).2
  ptime

theorem ptime_join_symm {x : ∀ a, ((C (n a)).tuples k).Block} (h : IsEfficient C) (hn : PTime e n) (hx : PTime e x) :
    PTime e fun a => join.symm (x a) := by
  have := h.length.ptime.pull n hn
  have pieces {s : ∀ a, Str (k * (C (n a)).length)} (hs : PTime e s) :
      PTime (ext e fun _ => Fin k) fun p j => s p.1 (finProdFinEquiv (p.2, j)) := by ptime
  exact .lam (by ptime) (pieces (s := fun a => (x a).1) hx)

theorem tuples (h : IsEfficient C) (k : ℕ) : IsEfficient fun n => (C n).tuples k := by
  have := h.length.ptime
  have := h.paction PTime.self
  refine ⟨PTime.polyTime (f := fun n => k * (C n).length) (by ptime), efficient_iff.2 ?_⟩
  show PTime (ext enc fun n => (G n × Key k) × ((C n).tuples k).Block) fun p =>
    join fun i => p.2.1.1 • join.symm p.2.2 (p.2.1.2⁻¹ i)
  ptime [h.ptime_join, h.ptime_join_symm]

end IsEfficient
end KeysThatCompose.Cipher
