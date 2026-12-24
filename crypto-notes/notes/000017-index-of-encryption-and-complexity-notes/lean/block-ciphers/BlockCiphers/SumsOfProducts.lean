import BlockCiphers.Statements.NormalForm
import BlockCiphers.SumsOfProducts.NormalForm.OneTerm
import BlockCiphers.SumsOfProducts.Translation

/-! # The two theorems

The details are in the folder of the same name: `NormalForm` has the protocol for players who see parities, and
`NumberOnTheForehead` passes from those players to polylogarithmically many blocks. The exposing maps are in
`BilinearMasks` and `ThreeXors.Pads.TwoPartDecomposition`. -/

open scoped Classical

namespace BlockCiphers.SumsOfProducts
open Filter Pke

theorem normal_form : Statements.NormalForm := by
  intro r A
  obtain ⟨e, K₀, pos, form⟩ := Pke.OneTerm.oneTermStatement r A
  refine ⟨e, K₀, pos, fun K large n lower upper => ?_⟩
  obtain ⟨σ, small, views, spec⟩ := form K large (Fin n) (by simpa using lower) (by simpa using upper)
  exact ⟨σ, by simpa using small, views.window, fun p short f layered => spec (Fin p) (by simpa using short) f layered⟩

theorem sums_of_products : Statements.ShallowFunctionsAreShortSums := by
  intro d
  obtain ⟨a, k, -, pos, form⟩ := Pke.Keys.Forehead.hasForm_of_formula (4 * d)
  obtain ⟨N, large⟩ := eventually_atTop.1 (form.and ((le_root pos).and (eventually_ge_atTop 4)))
  refine ⟨2 * a, k, N, fun n hn => ⟨root k n, root_le k n, fun T many φ shallow block => ?_⟩⟩
  obtain ⟨form, enough, four⟩ := large n hn
  have players : Nat.clog 2 n ^ a ≤ Fintype.card (Fin T) := by
    have two : 2 ≤ n.log2 := (Nat.le_log2 (by omega)).2 four
    have ceiling : Nat.clog 2 n ≤ n.log2 + 1 := Nat.clog_le_of_le_pow (Nat.lt_log2_self (n := n)).le
    rw [Fintype.card_fin]
    refine Nat.le_trans ?_ many
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _
  let B (v : Fin T) : Finset (Fin n) := Finset.univ.filter fun i => block i = some v
  have disjoint : Pairwise (Function.onFun Disjoint B) := fun v w ne => Finset.disjoint_left.2 fun i hv hw =>
    ne (Option.some.inj ((Finset.mem_filter.1 hv).2.symm.trans (Finset.mem_filter.1 hw).2))
  obtain ⟨ψ, same⟩ := full φ _ shallow id
  obtain ⟨g, blind, -, total⟩ := form (Fin n) (by simp) (Fin T) players B disjoint (root k n) enough
    Empty (by simp) n 2 _ ψ (size_le d (by omega)) (fun p => p.1) (IsProj.id.fst.isAffine)
  let q : Fin (2 ^ root k n) ≃ (Fin (root k n) → F2) := Fintype.equivOfCardEq (by simp)
  refine ⟨fun j v => g (q j) v 0, fun j v x x' agree => ?_, fun x => ?_⟩
  · exact blind (q j) v 0 x x' fun i out => agree i fun e => out (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)
  · exact (same x).symm.trans ((congrFun (total 0) x).trans (sum_prod_apply q (fun i v => g i v 0) x).symm)

end BlockCiphers.SumsOfProducts
