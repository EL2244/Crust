import Foundations.Program.Nodes
import Foundations.Program.PathSum

/-! Parity branching programs as path sums with affine labels, and universality. -/

noncomputable section

namespace Pke

open Submodule

variable {α : Type} [Bits α] {S n : ℕ}

/-- `p 0, ..., p n` lists the nodes of a program in their order. -/
private def NodeChain (p : ℕ → α → F2) (n : ℕ) : Prop :=
  p 0 = 1 ∧ ∀ v, 0 < v → v ≤ n → p v ∈ nextNodes (inputs α) (p '' Set.Iio v)

private theorem NodeChain.extend {p : ℕ → α → F2} {g : α → F2} (h : NodeChain p n)
    (hg : g ∈ nextNodes (inputs α) (p '' Set.Iio (n + 1))) : NodeChain (Function.update p (n + 1) g) (n + 1) := by
  refine ⟨by simpa using h.1, fun v h0 hv => ?_⟩
  have him : Function.update p (n + 1) g '' Set.Iio v = p '' Set.Iio v :=
    Set.image_congr fun u hu => Function.update_of_ne (by have : u < v := hu; omega) _ _
  rw [him]
  rcases hv.eq_or_lt with rfl | hv
  · simpa using hg
  · rw [Function.update_of_ne hv.ne]
    exact h.2 v h0 (by omega)

private theorem Nodes.exists_chain {N : Set (α → F2)} (h : Nodes (inputs α) n N) :
    ∃ p, NodeChain p n ∧ N ⊆ p '' Set.Iio (n + 1) := by
  induction h with
  | start => exact ⟨fun _ => 1, ⟨rfl, fun v _ _ => by omega⟩, fun q hq => ⟨0, by simp, hq.symm⟩⟩
  | @node n N g _ hg ih =>
    obtain ⟨p, hp, hN⟩ := ih
    refine ⟨_, hp.extend (nextNodes_mono (hN.trans subset_span) hg), Set.insert_subset ⟨n + 1, by simp, by simp⟩ ?_⟩
    intro q hq
    obtain ⟨u, hu, rfl⟩ := hN hq
    have : u < n + 1 := hu
    exact ⟨u, by simp; omega, Function.update_of_ne this.ne _ _⟩

/-- By repeated copying, the desired node becomes node number `S`, the last one. -/
private theorem HasProg.exists_chain {f : α → F2} (h : HasProg f S) : ∃ p, NodeChain p S ∧ p S = f := by
  obtain ⟨n, hn, N, hN, hf⟩ := h
  obtain ⟨p, hp, hsub⟩ := hN.exists_chain
  obtain ⟨u, hu, rfl⟩ := hsub hf
  have hu : u < n + 1 := hu
  have huS : u ≤ S := by omega
  clear hn
  induction S, huS using Nat.le_induction with
  | base => exact ⟨p, ⟨hp.1, fun v h0 hv => hp.2 v h0 (by omega)⟩, rfl⟩
  | succ S _ ih =>
    obtain ⟨q, hq, e⟩ := ih
    exact ⟨_, hq.extend (span_le_nextNodes (subset_span ⟨S, by simp, e⟩)), by simp⟩

theorem hasProg_pathSum_affine {A : Fin (S + 1) → Fin (S + 1) → α → F2} (hA : ∀ u v, IsAffine (A u v)) :
    HasProg (fun x => pathSum fun u v => A u v x) S := by
  have key : ∀ v : Fin (S + 1), ∃ N, Nodes (inputs α) v N ∧
      ∀ u ≤ v, (fun x => nodeSum (fun u v => A u v x) u) ∈ N := by
    intro v
    induction v using Fin.induction with
    | zero => exact ⟨_, .start, fun u hu => by ext x; simp [Fin.le_zero_iff.1 hu]⟩
    | succ i ih =>
      obtain ⟨N, hN, h⟩ := ih
      have hnew : (fun x => nodeSum (fun u v => A u v x) i.succ) ∈ nextNodes (inputs α) N := by
        have : (fun x => nodeSum (fun u v => A u v x) i.succ) =
            ∑ u ∈ Finset.Iio i.succ, (fun x => nodeSum (fun u v => A u v x) u) * A u i.succ := by
          ext x
          simp [nodeSum_of_ne _ (Fin.succ_ne_zero i)]
        rw [this]
        exact sum_mem fun u hu => (hA u _).mul_mem_nextNodes
          (subset_span (h u (Fin.le_castSucc_iff.2 (Finset.mem_Iio.1 hu))))
      refine ⟨_, hN.node hnew, fun u hu => ?_⟩
      rcases hu.eq_or_lt with rfl | hu
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (h u (Fin.le_castSucc_iff.2 hu))
  obtain ⟨N, hN, h⟩ := key (Fin.last S)
  exact ⟨S, le_rfl, N, hN, h _ le_rfl⟩

theorem hasProg_iff_pathSum {f : α → F2} : HasProg f S ↔
    ∃ A : Fin (S + 1) → Fin (S + 1) → α → F2, (∀ u v, IsAffine (A u v)) ∧ ∀ x, f x = pathSum fun u v => A u v x := by
  refine ⟨fun h => ?_, fun ⟨A, hA, e⟩ => funext e ▸ hasProg_pathSum_affine hA⟩
  obtain ⟨p, hp, rfl⟩ := h.exists_chain
  have labels : ∀ v : Fin (S + 1), ∃ a : Fin (S + 1) → α → F2, (∀ u, IsAffine (a u)) ∧
      (v ≠ 0 → p v = ∑ u ∈ Finset.Iio v, p u * a u) := by
    intro v
    by_cases hv : v = 0
    · exact ⟨fun _ _ => 0, fun _ => IsAffine.const _, fun h => absurd hv h⟩
    have hsub : p '' Set.Iio (v : ℕ) ⊆ (fun u : Fin (S + 1) => p u) '' (Finset.Iio v) := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨⟨u, lt_trans hu v.2⟩, Finset.mem_coe.2 (Finset.mem_Iio.2 hu), rfl⟩
    obtain ⟨a, ha, e⟩ := exists_eq_sum_affine
      (nextNodes_mono (hsub.trans subset_span) (hp.2 v (Fin.pos_iff_ne_zero.2 hv) (Nat.lt_succ_iff.1 v.2)))
    exact ⟨a, ha, fun _ => e⟩
  choose a ha e using labels
  refine ⟨fun u v => a v u, fun u v => ha v u, fun x => ?_⟩
  rw [pathSum, nodeSum_unique (fun u v => a v u x) (fun u => p u x) (by simp [hp.1])
    fun v hv => by simp [e v hv]]
  simp

/-- An affine form is rewritten over letters among which all its variables occur, by collecting coefficients. -/
theorem affForm_eq_of_letters {J I : Type} [Fintype J] [Fintype I] [DecidableEq I] {pos : J → I} {y : J → F2}
    {z : I → F2} (hz : ∀ j, z (pos j) = y j) (c : Option J → F2) :
    affForm c y = affForm (fun i => ∑ j with j.map pos = i, c j) z := by
  rw [affForm, affForm, ← Finset.sum_fiberwise _ (Option.map pos)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain rfl : j.map pos = i := (Finset.mem_filter.1 hj).2
  cases j <;> simp [hz]

/-- Universality with respect to a list of letters that includes every input bit. -/
theorem HasProg.exists_univ {I : Type} [Fintype I] {f : α → F2} (h : HasProg f S) (z : α → I → F2)
    (hz : ∀ j : Idx α, ∃ i, ∀ x, z x i = bit j x) : ∃ a : WIdx S I → F2, ∀ x, f x = univProg S a (z x) := by
  classical
  obtain ⟨A, hA, e⟩ := hasProg_iff_pathSum.1 h
  choose c ec using fun u v => (hA u v).exists_affForm
  choose pos hpos using hz
  refine ⟨fun w => ∑ j with j.map pos = w.2.2, c w.1 w.2.1 j, fun x => (e x).trans (congrArg Pke.pathSum ?_)⟩
  funext u v
  rw [ec, univLabel, affForm_eq_of_letters (y := bits x) (hpos · x)]

/-- At a given position of the wiring on the letters, the coefficient of a key bit (or of the constant 1). -/
def wireCoef {L : Type} (c : WIdx S (Idx α ⊕ L) → F2) : Option (Idx α) → WIdx S L → F2
  | none, x => c (x.1, x.2.1, x.2.2.map Sum.inr)
  | some p, x => x.2.2.elim (c (x.1, x.2.1, some (Sum.inl p))) fun _ => 0

/-- The wiring on the letters obtained by fixing the key. -/
noncomputable def wireAt {L : Type} (c : WIdx S (Idx α ⊕ L) → F2) (k : α) : WIdx S L → F2 :=
  fun x => affForm (wireCoef c · x) (bits k)

theorem univProg_wireAt {L : Type} [Fintype L] (c : WIdx S (Idx α ⊕ L) → F2) (k : α) (z : L → F2) :
    univProg S (wireAt c k) z = univProg S c (Sum.elim (bits k) z) := by
  refine congrArg pathSum (funext₂ fun u v => ?_)
  simp [univLabel, wireAt, wireCoef, affForm_eq, Fintype.sum_sum_type, add_assoc]

theorem isAffine_wireAt {L : Type} [Finite L] (c : WIdx S (Idx α ⊕ L) → F2) : IsAffine (wireAt c : α → _) :=
  .pi fun _ => IsProj.id.bits.isAffine.affForm _

/-- Any program in a key and an address equals the universal program in the address, under a wiring that is
an affine function of the key. -/
theorem HasProg.exists_affine_wiring {I : Type} [Fintype I] {f : α × (I → F2) → F2} (h : HasProg f S) :
    ∃ a : α → WIdx S I → F2, IsAffine a ∧ ∀ k z, f (k, z) = univProg S (a k) z :=
  let ⟨c, e⟩ := h.exists_univ (fun p => Sum.elim (bits p.1) p.2) fun j => match j with
    | .inl i => ⟨.inl i, fun _ => rfl⟩
    | .inr i => ⟨.inr i.1, fun _ => rfl⟩
  ⟨wireAt c, isAffine_wireAt c, fun k z => (e (k, z)).trans (univProg_wireAt c k z).symm⟩

/-- For a fixed wiring and affine letters, the universal program is a program of size `S`. -/
theorem hasProg_univProg_affine {I : Type} [Fintype I] (a : WIdx S I → F2) {z : α → I → F2} (hz : IsAffine z) :
    HasProg (fun x => univProg S a (z x)) S :=
  hasProg_pathSum_affine (A := fun u v x => univLabel a (z x) u v) fun _ _ => hz.affForm _

/-- Universality: `f` has a program of size `S` exactly when it is the universal program on the input bits
under some wiring. -/
theorem hasProg_iff_univ {f : α → F2} :
    HasProg f S ↔ ∃ a : WIdx S (Idx α) → F2, ∀ x, f x = univProg S a (bits x) :=
  ⟨fun h => h.exists_univ bits fun j => ⟨j, fun _ => rfl⟩,
    fun ⟨a, e⟩ => funext e ▸ hasProg_univProg_affine a IsProj.id.bits.isAffine⟩

theorem hasProg_iff_univ_fun {I : Type} [Fintype I] {f : (I → F2) → F2} :
    HasProg f S ↔ ∃ a : WIdx S I → F2, f = univProg S a :=
  ⟨fun h => let ⟨a, e⟩ := h.exists_univ id fun j => ⟨j.1, fun _ => rfl⟩; ⟨a, funext e⟩,
    fun ⟨a, e⟩ => e ▸ hasProg_univProg_affine a IsAffine.id⟩

end Pke
