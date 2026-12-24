import LearningDnf.ManyKeys.Levels
import ThreeXors.Background.Probability.HybridOverSubspaces

/-! # Random vectors that hide a subspace

A random vector hides a subspace if adding a member of the subspace goes unnoticed. Both the garbled circuit and the masks
are sums of independent pieces, where each piece would hide a subspace were it not for a remainder that depends on its own
key. This does no harm if the remainder lies in the subspaces that earlier pieces hide. -/

noncomputable section
namespace LearningDnf.ManyKeys
open Pke Pke.Keys Finset

variable {α F Ω : Type} [AddCommGroup F] [Module F2 F] [Finite F] [Finite Ω] [Nonempty Ω] {W N : Submodule F2 F}
  {P : Ω → α} {G R : Ω → F} {L L' k : ℕ}

/-- The law of the side information P, and of G plus an independent uniform member of W. -/
def blur (W : Submodule F2 F) (P : Ω → α) (G : Ω → F) : Law (α × F) := law fun p : Ω × W => (P p.1, G p.1 + p.2.1)

theorem blur_bot : blur ⊥ P G = law fun ω => (P ω, G ω) :=
  (law_congr fun p => by rw [(Submodule.mem_bot F2).1 p.2.2, add_zero]).trans
    (law_fst (Ξ := (⊥ : Submodule F2 F)) fun ω => (P ω, G ω))

theorem blur_eq : blur W P G = (unif Ω).bind fun ω => (unifOn W).map fun u => (P ω, G ω + u) := law_prod _

/-- After blurring, a change by members of W is invisible, even if it depends on the coins. -/
theorem blur_congr (h : ∀ ω, R ω - G ω ∈ W) : blur W P R = blur W P G := by
  rw [blur_eq, blur_eq]
  refine Law.bind_congr _ fun ω => ?_
  conv_rhs => rw [← unifOn_map_add (h ω), Law.map_map]
  exact congrArg _ (funext fun u => congrArg _ (by abel))

variable [Bits α] [Bits F]

/-- Given P, nobody notices if a fixed member of W is added to G. -/
def Hides (L : ℕ) (W : Submodule F2 F) (P : Ω → α) (G : Ω → F) : Prop :=
  ∀ Δ ∈ W, Alike L (law fun ω => (P ω, G ω + Δ)) (law fun ω => (P ω, G ω))

variable [LinearBits F]

/-- Blurring by N removes the remainder, and what is left hides W. -/
theorem Hides.blur_sup (h : Hides L W P G) (remainder : ∀ ω, R ω - G ω ∈ N) : Alike L (blur N P R) (blur (N ⊔ W) P R) := by
  have draw_first (W : Submodule F2 F) : blur W P G = (unifOn W).bind fun u => law fun ω => (P ω, G ω + u) := law_prod' _
  rw [blur_congr remainder, blur_congr fun ω => Submodule.mem_sup_left (remainder ω), draw_first, draw_first, unifOn_sup,
    Law.bind_bind]
  refine Indist.bind _ fun u => ?_
  rw [← Law.bind_const (unif W) (law fun ω => (P ω, G ω + u))]
  refine Indist.bind (unif W) (g := fun w => law fun ω => (P ω, G ω + (u + w.1))) fun w => ?_
  simpa only [law_map, add_assoc, add_comm u] using
    (Indist.map_shift (h w.1 w.2) (f := fun p => (p.1, p.2 + u)) (by fun_prop)).symm

/-- **Independent pieces, each of which hides the remainders of the later ones.** Piece i is G i, which hides W i, plus a
remainder in M and the spaces of smaller rank. If the sum of the pieces is blurred by M, it looks blurred by all the W i. -/
theorem blur_triangular {I : Type} [Fintype I] (rank : I → ℕ) {M : Submodule F2 F} {W : I → Submodule F2 F} {G R : I → Ω → F}
    (hides : ∀ i, Hides L' (W i) P (G i)) (remainder : ∀ i ω, R i ω - G i ω ∈ M ⊔ ⨆ (j) (_ : rank j < rank i), W j)
    (few : Fintype.card I ≤ 2 ^ k) (le : L + k ≤ L') :
    Alike L (blur M (fun (ω : I → Ω) i => P (ω i)) fun ω => ∑ i, R i (ω i))
      (blur (M ⊔ ⨆ i, W i) (fun (ω : I → Ω) i => P (ω i)) fun ω => ∑ i, R i (ω i)) := by
  classical
  -- In the hybrid for U, the pieces outside U have been treated.
  let N (U : Finset I) : Submodule F2 F := M ⊔ ⨆ (j) (_ : j ∉ U), W j
  let H (N : Submodule F2 F) := blur N (fun (ω : I → Ω) i => P (ω i)) fun ω => ∑ i, R i (ω i)
  have fix_others (a : I) (N : Submodule F2 F) : H N = (unif (I → Ω)).bind fun ω => (blur N P (R a)).map fun p =>
      (fun i => if i = a then p.1 else P (ω i), p.2 + ∑ i ∈ univ.erase a, R i (ω i)) := by
    refine blur_eq.trans ((unif_bind_update a _).trans (Law.bind_congr _ fun ω => ?_))
    rw [blur_eq, Law.bind_map]
    refine Law.bind_congr _ fun c => congrArg (unifOn N).map (funext fun u => Prod.ext (funext fun i => ?_) ?_)
    · by_cases e : i = a <;> simp [e]
    · show ∑ i, R i (Function.update ω a c i) + u = R a c + u + _
      rw [← add_sum_erase _ _ (mem_univ a), Function.update_self, add_right_comm]
      exact congrArg _ (sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)])
  have step (a : I) (U : Finset I) (_ : a ∉ U) (least : ∀ j ∈ U, univ.sup rank - rank j ≤ univ.sup rank - rank a) :
      Alike L' (H (N (insert a U))) (H (N U)) := by
    have earlier : (M ⊔ ⨆ (j) (_ : rank j < rank a), W j) ≤ N (insert a U) :=
      sup_le_sup_left (biSup_mono fun j lt => by
        rw [mem_insert]
        rintro (rfl | hU)
        · omega
        · have := least j hU
          have := le_sup (f := rank) (mem_univ a)
          omega) _
    have split : N U = N (insert a U) ⊔ W a := by
      have : ∀ j, j ∉ U ↔ j ∉ insert a U ∨ j = a := fun j => by grind
      simp only [N, this, iSup_or, iSup_sup_eq, iSup_iSup_eq_left, sup_assoc]
    rw [split, fix_others a, fix_others a]
    exact Indist.bind _ fun ω => Indist.map_shift ((hides a).blur_sup fun c => earlier (remainder a c)) (by fun_prop)
  have all := Indist.chain_insert (H := fun U => H (N U)) (e := fun _ => 1 / 2 ^ L')
    (fun i => univ.sup rank - rank i) step univ
  rw [show N univ = M by simp [N], show N ∅ = M ⊔ ⨆ i, W i by simp [N], sum_const, card_univ, nsmul_eq_mul] at all
  exact .of_hybrid all few le

end LearningDnf.ManyKeys
