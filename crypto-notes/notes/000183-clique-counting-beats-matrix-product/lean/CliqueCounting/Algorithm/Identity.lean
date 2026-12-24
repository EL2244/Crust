import CliqueCounting.Batching

/-!
# A main term and a correction (Section 4.1)

The clique sum is one triangle count for each pair `(u, v)`. The main term makes one count for a whole batch of pairs, and so
picks up cross terms. Each cross term joins `x` to only two vertices, and these form a kept pair. So the error is a sum over the
kept pairs alone.
-/

noncomputable section

namespace CliqueCounting

open Finset
open scoped Classical

variable {R U X Y Z L : Type} [CommRing R] [Fintype U] [Fintype X] [Fintype Y] [Fintype Z] [Fintype L]

/-- **Overcount, then subtract.** The diagonal of any table `t` on pairs is found from its sums over the batches and from the
terms `t (u, v') (u', v)` in which `(u, v)` is kept. -/
theorem Batching.sum_diagonal (P : Batching U L) (t : U × U → U × U → R) :
    ∑ p, t p p = ∑ ℓ, ∑ p with P.In ℓ p, ∑ q with P.In ℓ q, t p q -
      ∑ s with P.Kept s, (∑ s' : U × U with P.Together (s.1, s'.2) (s'.1, s.2), t (s.1, s'.2) (s'.1, s.2) - t s s) := by
  have expand : ∑ ℓ, ∑ p with P.In ℓ p, ∑ q with P.In ℓ q, t p q =
      ∑ p with ¬P.Kept p, t p p + ∑ p, ∑ q with P.Together p q, t p q := by
    simp only [sum_filter (P.In _) fun p => ∑ _ ∈ _, _, sum_filter (¬P.Kept ·)]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases kept : P.Kept p
    · simp [In, Together, kept]
    · rw [Fintype.sum_eq_single (P.label p) fun ℓ ne => ite_eq_right fun h => ne h.2.symm, ite_eq_left ⟨kept, rfl⟩, ite_eq_left kept,
        ← sum_insert (s := {q | P.Together p q}) fun h => (mem_filter.1 h).2.2.2.2 rfl]
      exact sum_congr (by ext q; simp only [mem_insert, mem_filter, mem_univ, In, Together]; grind) fun _ _ => rfl
  have regroup : ∑ p, ∑ q with P.Together p q, t p q =
      ∑ s with P.Kept s, ∑ s' : U × U with P.Together (s.1, s'.2) (s'.1, s.2), t (s.1, s'.2) (s'.1, s.2) := by
    rw [sum_sigma', sum_sigma']
    let swap (c : Σ _ : U × U, U × U) : Σ _ : U × U, U × U := ⟨(c.1.1, c.2.2), (c.2.1, c.1.2)⟩
    refine sum_nbij' swap swap (fun c hc => ?_) (by simp +contextual [swap]) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
    have together : P.Together c.1 c.2 := by simpa using hc
    simp [swap, together, together.induced_matching.2.2]
  rw [expand, regroup, sum_sub_distrib, ← sum_filter_add_sum_filter_not univ P.Kept]
  ring

/-- The weights of a clique `(u, v, x, y, z)`. In the paper's notation, `x` is `[x]`, `ux` is `[u, x]`, and so on. -/
structure Weights (R U X Y Z : Type) where
  x : X → R
  y : Y → R
  z : Z → R
  xy : X → Y → R
  xz : X → Z → R
  yz : Y → Z → R
  uv : U → U → R
  (ux vx : U → X → R)
  (uy vy : U → Y → R)
  (uz vz : U → Z → R)

namespace Weights

variable (W : Weights R U X Y Z) (P : Batching U L)

/-- The weight of the triangle `(x, y, z)`. -/
def T (x : X) (y : Y) (z : Z) : R := W.x x * W.y y * W.z z * W.xy x y * W.xz x z * W.yz y z

/-- The triangle count `⟨A, B⟩`. -/
def triangles (A : X → Y → R) (B : X → Z → R) : R := ∑ x, ∑ y, ∑ z, W.T x y z * A x y * B x z

/-- The first half of the test that the pair `p = (u, v)` completes a triangle: `u` against `x`, and both against `y`. -/
def A (p : U × U) (x : X) (y : Y) : R := W.ux p.1 x * W.uy p.1 y * W.vy p.2 y

/-- The second half: `v` against `x`, and both against `z` and each other. -/
def B (p : U × U) (x : X) (z : Z) : R := W.vx p.2 x * W.uz p.1 z * W.vz p.2 z * W.uv p.1 p.2

/-- The clique sum, in the form (4.1). -/
def Φ : R := ∑ p, W.triangles (W.A p) (W.B p)

/-- The main term: one triangle count for each batch. -/
def mainTerm : R := ∑ ℓ, W.triangles (∑ p with P.In ℓ p, W.A p) (∑ p with P.In ℓ p, W.B p)

/-- (4.2): the factors that all the terms in the row `s = (u, v)` share. -/
def G (s : U × U) (x : X) (y : Y) (z : Z) : R := W.T x y z * (W.ux s.1 x * W.vx s.2 x * W.uy s.1 y * W.vz s.2 z)

/-- (4.3): the other factors, summed over the cross terms in the row `s`, less those of the pair `s` itself. There is no `x` here. -/
def Q (s : U × U) (y : Y) (z : Z) : R :=
  ∑ s' : U × U with P.Together (s.1, s'.2) (s'.1, s.2), W.uv s'.1 s.2 * W.vy s'.2 y * W.uz s'.1 z -
    W.uv s.1 s.2 * W.vy s.2 y * W.uz s.1 z

/-- (4.4): the correction. -/
def correction : R := ∑ s with P.Kept s, ∑ x, ∑ y, ∑ z, W.G s x y z * W.Q P s y z

omit [Fintype U] in
private theorem sum_inside {ι : Type} (S : Finset ι) (f : ι → X → Y → Z → R) :
    ∑ i ∈ S, ∑ x, ∑ y, ∑ z, f i x y z = ∑ x, ∑ y, ∑ z, ∑ i ∈ S, f i x y z := by
  simp only [sum_comm (s := S)]

omit [Fintype U] in
/-- The triangle count is bilinear. -/
theorem triangles_sum {ι : Type} (S : Finset ι) (A : ι → X → Y → R) (B : ι → X → Z → R) :
    W.triangles (∑ i ∈ S, A i) (∑ j ∈ S, B j) = ∑ i ∈ S, ∑ j ∈ S, W.triangles (A i) (B j) := by
  simp only [triangles, sum_inside S, Finset.sum_apply, ← mul_sum, ← sum_mul]

omit [Fintype U] in
/-- A triangle count is one matrix product, with the inner index `y`, and one sum. -/
theorem triangles_eq (A : X → Y → R) (B : X → Z → R) : W.triangles A B =
    ∑ p : X × Z, W.x p.1 * W.z p.2 * W.xz p.1 p.2 * B p.1 p.2 * ∑ y, W.xy p.1 y * A p.1 y * (W.y y * W.yz y p.2) := by
  simp only [triangles, T, Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun x _ => sum_comm.trans (sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring)

/-- **Lemma 4.2.** -/
theorem Φ_eq : W.Φ = W.mainTerm P - W.correction P := by
  rw [Φ, P.sum_diagonal fun p q => W.triangles (W.A p) (W.B q)]
  refine congrArg₂ _ (sum_congr rfl fun ℓ _ => (W.triangles_sum ..).symm) (sum_congr rfl fun s _ => ?_)
  have factor (s' : U × U) (x y z) : W.T x y z * W.A (s.1, s'.2) x y * W.B (s'.1, s.2) x z =
      W.G s x y z * (W.uv s'.1 s.2 * W.vy s'.2 y * W.uz s'.1 z) := by
    simp only [A, B, G]
    ring
  simp only [triangles, factor, factor s, Q, mul_sub, mul_sum, sum_sub_distrib]
  rw [sum_inside]

end Weights

end CliqueCounting
