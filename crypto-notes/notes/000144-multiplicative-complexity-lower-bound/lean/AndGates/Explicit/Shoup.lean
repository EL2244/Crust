import AndGates.Explicit.Berlekamp
import AndGates.Explicit.Subfield

/-!
# Irreducible polynomials in deterministic polynomial time

This is Shoup's theorem (Mathematics of Computation 54, 1990) for the field `𝔽₂` and an odd degree `n`, which is all that we
need. The algorithm has three steps.

1. `exists_primitive`: factor `X ^ n - 1`, to find the field of a primitive `n`-th root of unity.
2. `exists_multiple`: while the degree `D` of the field is not a multiple of `n`, adjoin a `t`-th root of its generator, for
   `t = n / gcd(D, n)`. The degree never exceeds `n²`, and the order of the generator at least doubles, so `n²`
   rounds suffice.
3. `exists_subfield`: descend to the subfield of degree `n`.
-/

noncomputable section

namespace AndGates.Shoup

open Complexity Polynomial

variable {α : Type} {e : α → Tree} {n : α → ℕ}

/-- The minimal polynomial of a primitive `n`-th root of unity can be computed. -/
theorem exists_primitive (hn : PTime e n) (odd : ∀ a, Odd (n a)) :
    ∃ f : α → 𝔽₂[X], PTime e f ∧ ∀ a, Irreducible (f a) ∧ order (f a) = n a := by
  let smaller (a) : List 𝔽₂[X] := (List.range (n a - 1)).map fun d => X ^ (d + 1) - 1
  have primitive (a f) : order f = n a ↔ f ∣ X ^ n a - 1 ∧ ∀ g ∈ smaller a, ¬f ∣ g := by
    simp only [smaller, List.forall_mem_map, List.mem_range, ← order_dvd_iff]
    refine ⟨fun h => ⟨h.dvd, fun d hd => Nat.not_dvd_of_pos_of_lt d.succ_pos (by omega)⟩, fun ⟨dvd, least⟩ => ?_⟩
    have := Nat.pos_of_dvd_of_pos dvd (odd a).pos
    have := Nat.le_of_dvd (odd a).pos dvd
    by_contra
    exact least (order f - 1) (by omega) (Eq.dvd (by omega))
  simp only [primitive]
  exact exists_irreducible_factor (ptime_X_pow_sub_one hn) (by polytime [ptime_X_pow_sub_one])
    (fun a => squarefree_of_odd (odd a)) fun a => by simpa only [primitive] using exists_order_eq (odd a)

/-- What stays true while roots are adjoined. The number `M` is a multiple of `n` that bounds the degree. -/
structure Stage (n M : ℕ) (f : 𝔽₂[X]) : Prop where
  irreducible : Irreducible f
  odd : Odd (order f)
  roots : n ∣ order f
  degree : f.natDegree ∣ M

/-- One round. The field grows or stays the same, and the order doubles unless the degree was a multiple of `n` already. -/
theorem Stage.next {n M : ℕ} {f p : 𝔽₂[X]} (h : Stage n M f) (hM : n ∣ M) (hp : Irreducible p)
    (dvd : p ∣ f.comp (X ^ (n / f.natDegree.gcd n))) :
    Stage n M p ∧ f.natDegree ∣ p.natDegree ∧ (n ∣ f.natDegree ∨ 2 * order f ≤ order p) := by
  have gcd := Nat.gcd_dvd_right f.natDegree n
  have ht := (Nat.div_dvd_of_dvd gcd).trans h.roots
  have eq := order_of_dvd_comp h.irreducible hp dvd ht
  obtain ⟨lower, upper⟩ := natDegree_of_order_eq h.irreducible hp h.odd.pos ht eq
  rw [← Nat.mul_div_assoc _ gcd] at upper
  refine ⟨⟨hp, eq ▸ (h.odd.of_dvd_nat ht).mul h.odd, eq ▸ h.roots.mul_left _, upper.trans (Nat.lcm_dvd h.degree hM)⟩,
    lower, ?_⟩
  obtain one | two : n / f.natDegree.gcd n = 1 ∨ 2 ≤ n / f.natDegree.gcd n := by have := (h.odd.of_dvd_nat ht).pos; omega
  · exact .inl (Nat.eq_of_dvd_of_div_eq_one gcd one ▸ Nat.gcd_dvd_left ..)
  · exact .inr (eq ▸ Nat.mul_le_mul_right _ two)

/-- An irreducible polynomial whose degree is a multiple of `n` can be computed. -/
theorem exists_multiple (hn : PTime e n) (odd : ∀ a, Odd (n a)) : ∃ f : α → 𝔽₂[X], PTime e f ∧
    ∀ a, Irreducible (f a) ∧ 0 < order (f a) ∧ n a ∣ order (f a) ∧ n a ∣ (f a).natDegree := by
  obtain ⟨f, hf, primitive⟩ := exists_primitive hn odd
  let M (a) := (f a).natDegree * n a
  have hM : PTime e M := by polytime
  have small (a g) (h : Stage (n a) (M a) g) : g.natDegree ≤ M a :=
    Nat.le_of_dvd (Nat.mul_pos (primitive a).1.natDegree_pos (odd a).pos) h.degree
  let start (a) : {g // Stage (n a) (M a) g} :=
    ⟨f a, (primitive a).1, (primitive a).2 ▸ odd a, (primitive a).2.symm.dvd, dvd_mul_right ..⟩
  -- A round is one call of Berlekamp's algorithm.
  have exponent (s : Σ a, {g // Stage (n a) (M a) g}) : n s.1 / s.2.1.natDegree.gcd (n s.1) ∣ order s.2.1 :=
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..)).trans s.2.2.roots
  obtain ⟨p, hp, factor⟩ := exists_irreducible_factor (e := ext e fun a => {g // Stage (n a) (M a) g})
    (f := fun s => s.2.1.comp (X ^ (n s.1 / s.2.1.natDegree.gcd (n s.1)))) (by polytime) (.const [])
    (fun s => squarefree_comp s.2.2.odd (exponent s)) fun s =>
      (exists_monic_irreducible_factor _ <| not_isUnit_of_natDegree_pos _ <| by
        rw [natDegree_comp, natDegree_X_pow]
        exact Nat.mul_pos s.2.2.irreducible.natDegree_pos (s.2.2.odd.of_dvd_nat (exponent s)).pos).imp
          fun _ h => ⟨h.2.1, h.2.2, nofun⟩
  have next (a) (g : {g // Stage (n a) (M a) g}) := g.2.next (dvd_mul_left ..) (factor ⟨a, g⟩).1 (factor ⟨a, g⟩).2.1
  let round (a) (g : {g // Stage (n a) (M a) g}) : {g // Stage (n a) (M a) g} := ⟨p ⟨a, g⟩, (next a g).1⟩
  refine ⟨fun a => ((round a)^[M a] (start a)).1,
    PTime.iterate (f := round) (x := start) (bounded_of_natDegree_le hM small) hp hM hf, fun a => ?_⟩
  have progress (i : ℕ) : n a ∣ ((round a)^[i] (start a)).1.natDegree ∨ 2 ^ i ≤ order ((round a)^[i] (start a)).1 := by
    induction i with
    | zero => exact .inr (start a).2.odd.pos
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      generalize (round a)^[i] (start a) = g at ih
      obtain ⟨-, grows, doubles⟩ := next a g
      by_cases finished : n a ∣ g.1.natDegree
      · exact .inl (finished.trans grows)
      · exact .inr (le_trans (by have := ih.resolve_left finished; omega) (doubles.resolve_left finished))
  have last := ((round a)^[M a] (start a)).2
  exact ⟨last.irreducible, last.odd.pos, last.roots, (progress _).resolve_right <| not_le.2 <|
    (order_lt_two_pow last.irreducible last.odd.pos).trans_le (Nat.pow_le_pow_right two_pos (small a _ last))⟩

/-- **Shoup's theorem**, for odd degrees over `𝔽₂`. -/
theorem exists_irreducible (hn : PTime e n) (odd : ∀ a, Odd (n a)) :
    ∃ f : α → 𝔽₂[X], PTime e f ∧ ∀ a, Irreducible (f a) ∧ (f a).natDegree = n a :=
  let ⟨_, hf, h⟩ := exists_multiple hn odd
  exists_subfield hn hf h

end AndGates.Shoup
