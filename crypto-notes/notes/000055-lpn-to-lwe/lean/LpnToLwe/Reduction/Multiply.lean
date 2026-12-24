import LpnToLwe.Basic.Addition
import LpnToLwe.Basic.Indistinguishable

/-!
# Multiplying the matrix by the secret

One step of the reduction is not affine: it computes `U x + e` from `U`, `x` and `e`. We pay for it here.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Matrix

variable {Q N : ℕ} [NeZero Q] {ι κ : Type} [Fintype ι] [Fintype κ] {ε : ℝ}

theorem AffIndist.multiply {μ ν : Law (((κ → ZMod Q) × (ι → ZMod Q)) × Matrix ι κ (ZMod Q))} (h : μ ≋[N ^ 6, ε] ν)
    (hι : Fintype.card ι ≤ N) (hκ : Fintype.card κ ≤ N) (hQ : Q ≤ N) (hN : 20 ≤ N) :
    (μ.map fun o => (o.2, o.2 *ᵥ o.1.1 + o.1.2)) ≋[N, ε] ν.map fun o => (o.2, o.2 *ᵥ o.1.1 + o.1.2) := by
  have grow (i : ℕ) : 20 * N ^ i ≤ N ^ (i + 1) := by rw [pow_succ']; gcongr
  have := And.intro (grow 1) <| And.intro (grow 2) <| And.intro (grow 3) <| And.intro (grow 4) (grow 5)
  norm_num only [pow_one] at this
  have vector {G : Type} [AddCommGroup G] [Bits G] {s : ℕ} (add : AddsIn G s) (I : Type) [Fintype I]
      (hI : Fintype.card I ≤ N) : AddsIn (I → G) (N * s) := (HasCirc.pi_const fun i =>
    HasCirc.comp_proj (f := fun p : (I → G) × (I → G) => (p.1 i, p.2 i)) add (by fun_prop)).mono (by gcongr)
  have row := vector (addsIn_zmod hQ) κ hκ
  have plain := h.indist (HasCirc.mono ((row.prod (vector (addsIn_zmod hQ) ι hι)).prod (vector row ι hι))
    (by ring_nf; omega))
  -- The result is a sum of terms that each depend on two residues.
  let Ω := ((κ → ZMod Q) × (ι → ZMod Q)) × Matrix ι κ (ZMod Q)
  let pair : ι × κ ⊕ ι → Ω → ZMod Q × ZMod Q :=
    Sum.elim (fun i o => (o.2 i.1 i.2, o.1.1 i.2)) fun r o => (o.1.2 r, o.1.2 r)
  let test (i : (ι × κ ⊕ ι) × ZMod Q × ZMod Q) (o : Ω) : F2 := if pair i.1 o = i.2 then 1 else 0
  have proj (i) : IsProj (pair i) := by
    rcases i with ⟨r, c⟩ | r <;> rintro (j | j) <;> left
    exacts [⟨.inr ⟨r, c, j⟩, rfl⟩, ⟨.inl (.inl ⟨c, j⟩), rfl⟩, ⟨.inl (.inr ⟨r, j⟩), rfl⟩, ⟨.inl (.inr ⟨r, j⟩), rfl⟩]
  have term (i) (f : ZMod Q × ZMod Q → ZMod Q) : (fun o => f (pair i o)) ∈ affineIn (Set.range test) (ZMod Q) := by
    simpa [test] using affineIn.sum Finset.univ fun a _ =>
      affineIn.of_bit (B := Set.range test) ⟨(i, a), rfl⟩ fun β => if β = 1 then f a else 0
  refine .of_indist plain (b := test) (fun i => (hasCirc_eq_const i.2).comp_proj (proj i.1)) (affineIn.prodMk
    (affineIn.pi (A := fun _ : ι => κ → ZMod Q) fun r => affineIn.pi fun c => term (.inl (r, c)) (·.1))
    (affineIn.pi fun r => add_mem (affineIn.sum Finset.univ fun c _ => term (.inl (r, c)) fun a => a.1 * a.2)
      (term (.inr r) (·.1)))) ?_
  have digits : Nat.clog 2 Q ≤ N := (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans hQ
  simp only [Fintype.card_prod, Fintype.card_sum, ZMod.card, len_prod, len_zmod]
  calc _ ≤ N + (N * N + N) * (N * N) * (N + N + N + 4) := by gcongr
    _ ≤ _ := by ring_nf; omega

end LpnToLwe
