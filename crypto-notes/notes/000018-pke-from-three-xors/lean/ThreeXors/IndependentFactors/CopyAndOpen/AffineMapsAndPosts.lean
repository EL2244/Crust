import ThreeXors.IndependentFactors.CopyAndOpen.CopiesAndOpenings
import Foundations.Bits.DegreeSmul
import Foundations.Circuit.Degree

/-! # Affine maps, aggregates and families that look uniform

Small facts for the tools Copy and Open. Affine maps over the ring of tables are closed under the usual operations. An
aggregate splits into the posts of one owner and a foreign part (`Board.total_eq`). The last section states hybrid
arguments of Lemmas 12.19 and 12.21 for families of tables. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Classical

/-- A sum over the pairs with a given first entry is a sum over the second entry. -/
theorem sum_filter_fst {O Comp M : Type} [Fintype O] [DecidableEq O] [Fintype Comp] [AddCommMonoid M]
    (f : O × Comp → M) (o : O) : ∑ i with i.1 = o, f i = ∑ c, f (o, c) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single o] <;> simp +contextual

namespace TableAffine
variable {X M M' M'' : Type} [AddCommGroup M] [Module (Table X) M] [AddCommGroup M'] [Module (Table X) M']
  [AddCommGroup M''] [Module (Table X) M''] {f g : M → M'}

theorem const (c : M') : TableAffine X fun _ : M => c := ⟨0, by simp⟩

/-- A linear map is affine. -/
theorem linear (L : M →ₗ[Table X] M') : TableAffine X L := ⟨L, by simp⟩

theorem add (hf : TableAffine X f) (hg : TableAffine X g) : TableAffine X fun v => f v + g v := by
  obtain ⟨⟨L, hL⟩, L', hL'⟩ := And.intro hf hg
  exact ⟨L + L', fun v => by beta_reduce; rw [hL v, hL' v, LinearMap.add_apply]; abel⟩

theorem comp {h : M' → M''} (hh : TableAffine X h) (hf : TableAffine X f) : TableAffine X fun v => h (f v) := by
  obtain ⟨⟨L, hL⟩, L', hL'⟩ := And.intro hf hh
  exact ⟨L' ∘ₗ L, fun v => by
    beta_reduce
    rw [hL' (f v), hL' (f 0), hL v, map_add, LinearMap.comp_apply, add_assoc]⟩

theorem sum {ι : Type} (S : Finset ι) {f : ι → M → M'} (h : ∀ i ∈ S, TableAffine X (f i)) :
    TableAffine X fun v => ∑ i ∈ S, f i v := by
  choose! L hL using h
  exact ⟨∑ i ∈ S, L i, fun v => by
    rw [LinearMap.sum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => hL i hi v⟩

theorem pi {ι : Type} {N : ι → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module (Table X) (N i)] {f : M → ∀ i, N i}
    (h : ∀ i, TableAffine X fun v => f v i) : TableAffine X f := by
  choose L hL using h
  exact ⟨.pi L, fun v => funext fun i => hL i v⟩

theorem apply {ι : Type} {N : ι → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module (Table X) (N i)] {f : M → ∀ i, N i}
    (h : TableAffine X f) (i : ι) : TableAffine X fun v => f v i :=
  (linear (.proj i)).comp h

theorem const_mul (c : Table X) {f : M → Table X} (h : TableAffine X f) : TableAffine X fun v => c * f v :=
  (linear (.mulLeft _ c)).comp h

theorem mul_const (c : Table X) {f : M → Table X} (h : TableAffine X f) : TableAffine X fun v => f v * c :=
  (linear (.mulRight _ c)).comp h

theorem id : TableAffine X fun v : M => v := linear .id

/-- A map that is affine over the ring of tables is affine over the bits. -/
theorem isAffine [Bits M] [LinearBits M] [Bits M'] [LinearBits M'] (h : TableAffine X f) : IsAffine f := by
  obtain ⟨L, hL⟩ := h
  rw [funext hL]
  exact (IsAffine.of_additive L.map_add).add (.const _)

end TableAffine

namespace Board
variable {X I : Type} (b : Board X I)

/-- The space of the foreign part of an aggregate. -/
def foreignSpace (o : I) (l : b.L) : Keys.Sub X := ⨆ (o') (_ : o' ≠ o) (i) (_ : b.letter o' i = l), Bl (b.win o' i)

variable [Fintype I]

/-- The foreign part of the aggregate `l`, which the owners other than `o` have posted. -/
noncomputable def foreign (po : b.Posts) (o : I) (l : b.L) : Table X :=
  ∑ o' with o' ≠ o, ∑ i with b.letter o' i = l, po o' i

variable {b} {po : b.Posts}

/-- An aggregate consists of the posts of one owner and the foreign part. -/
theorem total_eq (po : b.Posts) (o : I) (l : b.L) :
    b.total po l = ∑ i with b.letter o i = l, po o i + b.foreign po o l := by
  rw [foreign, Finset.filter_ne']
  exact (Finset.add_sum_erase _ (fun o => ∑ i with b.letter o i = l, po o i) (Finset.mem_univ o)).symm

/-- In a valid posting, the foreign part lies in its space. -/
theorem Valid.foreign_mem (h : b.Valid po) (o : I) (l : b.L) : b.foreign po o l ∈ b.foreignSpace o l :=
  sum_mem fun o' ho => sum_mem fun i hi =>
    (le_iSup₂_of_le o' (Finset.mem_filter.1 ho).2 (le_iSup₂_of_le i (Finset.mem_filter.1 hi).2 le_rfl) :
      _ ≤ b.foreignSpace o l) (h o' i)

/-- In a valid posting, each aggregate lies in its space. -/
theorem Valid.total_mem (h : b.Valid po) (l : b.L) : b.total po l ∈ b.space l :=
  sum_mem fun o _ => sum_mem fun i hi =>
    (le_iSup_of_le o (le_iSup₂_of_le i (Finset.mem_filter.1 hi).2 le_rfl) : _ ≤ b.space l) (h o i)

theorem tableAffine_foreign (o : I) (l : b.L) : TableAffine X fun po => b.foreign po o l :=
  .sum _ fun o' _ => .sum _ fun i _ => (TableAffine.id.apply o').apply i

theorem tableAffine_total (l : b.L) : TableAffine X fun po => b.total po l :=
  .sum _ fun o' _ => .sum _ fun i _ => (TableAffine.id.apply o').apply i

end Board

section Uniform
variable {X I J K K' : Type} [Fintype X] [Finite I] [Finite J] [Finite K] [Nonempty K] [Finite K'] [Nonempty K']
  {s : ℕ} {ε δ : ℝ}

/-- **Lemma 12.19(g).** If the second entry of a pair is close to one distribution for every value of the first entry's
coins, then the two entries look independent. -/
theorem indist_law_pair {α β : Type} [Bits α] [Bits β] [Finite β] {f : K → α} {g : K → K' → β} {ν : Law α}
    {ν' : Law β} (hf : law f ≈[s, ε] ν) (hg : ∀ k, law (g k) ≈[s, δ] ν') :
    (law fun p : K × K' => (f p.1, g p.1 p.2)) ≈[s, ε + δ] ν.prod ν' := by
  rw [law_prod]
  have := Indist.pair (unif K) (X := f) hf hg
  simpa only [law_map] using this

/-- Independent uniform tables from the spaces `V i`. -/
noncomputable abbrev unifIn (V : I → Keys.Sub X) : Law (I → Table X) := law fun (u : ∀ i, V i) i => (u i : Table X)

/-- A family that looks uniform still does so when fixed tables from the same spaces are added to it. -/
theorem indist_unifIn_add {V : I → Keys.Sub X} {f : K → I → Table X} (h : law f ≈[s, ε] unifIn V) {v : I → Table X}
    (hv : ∀ i, v i ∈ V i) : (law fun k i => f k i + v i) ≈[s, ε] unifIn V := by
  have := h.map_shift (f := fun u => u + v) (by fun_prop)
  simp only [law_map] at this
  rwa [show (law fun u : ∀ i, V i => (fun i => (u i : Table X)) + v) = unifIn V from
    law_comp (law_add_right fun i => (⟨v i, hv i⟩ : V i)) fun u i => (u i : Table X)] at this

/-- Two families look jointly uniform if the first looks uniform and the second does so for every value of the first
one's coins. -/
theorem indist_unifIn_sum {V : I ⊕ J → Keys.Sub X} {f : K → I → Table X} {g : K → K' → J → Table X}
    (hf : law f ≈[s, ε] unifIn fun i => V (.inl i)) (hg : ∀ k, law (g k) ≈[s, δ] unifIn fun j => V (.inr j)) :
    (law fun p : K × K' => Sum.elim (f p.1) (g p.1 p.2)) ≈[s, ε + δ] unifIn V := by
  have := (indist_law_pair hf hg).map_proj (f := fun p => Sum.elim p.1 p.2) (by fun_prop)
  rw [← law_pair, law_map, law_map] at this
  rw [unifIn, ← law_equiv (Equiv.sumPiEquivProdPi fun o => V o).symm]
  refine (this.trans (.of_eq (law_congr fun p => ?_))).mono le_rfl (add_zero _).le
  funext o
  cases o <;> rfl

/-- **Lemma 12.21,** triangular replacement. Let each entry depend only on its own key and on keys of lower rank. If
each looks uniform when the other keys are fixed, then they look jointly uniform. -/
theorem indist_unifIn_triangular {ι : Type} [Fintype ι] [DecidableEq ι] {C N : ι → Type} [∀ t, Finite (C t)]
    [∀ t, Nonempty (C t)] [∀ t, Finite (N t)] (rk : ι → ℕ) {V : (Σ t, N t) → Keys.Sub X}
    {f : (∀ t, C t) → ∀ t, N t → Table X}
    (hdep : ∀ t k k', k t = k' t → (∀ j, rk j < rk t → k j = k' j) → f k t = f k' t)
    (h : ∀ t k, (law fun c => f (Function.update k t c) t) ≈[s, ε] unifIn fun i => V ⟨t, i⟩) :
    (law fun k (x : Σ t, N t) => f k x.1 x.2) ≈[s, Fintype.card ι * ε] unifIn V := fun D hD => by
  rw [unifIn, ← law_equiv (Equiv.piCurry fun t i => V ⟨t, i⟩).symm]
  simp only [Law.pr_eq]
  have := abs_ex_triangular_sub_le rk (P := f) (Y := fun t (u : ∀ i, V ⟨t, i⟩) i => (u i : Table X)) (e := fun _ => ε)
    (fun w => if D (fun x => w x.1 x.2) = 1 then 1 else 0) hdep fun t k w => by
      simpa only [Law.pr_eq, Law.ex_map] using
        (h t k).map_proj (f := fun a (x : Σ t, N t) => Function.update w t a x.1 x.2) (by fun_prop) D hD
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  exact this

end Uniform

end Pke.IndependentFactors
