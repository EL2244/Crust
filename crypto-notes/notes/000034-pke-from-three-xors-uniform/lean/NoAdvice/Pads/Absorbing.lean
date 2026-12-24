import NoAdvice.Pads.PadsAtNode
import NoAdvice.Pads.Notions
import ThreeXors.Pads.Tree.PadsFromSplitNodes

/-! # From the nodes to the tree

The remainder of a node lies in the spaces of its children. So the pads are replaced by uniform arrays from the leaves
upwards, and each uniform array absorbs the remainders above it. The reduction computes all the other pads from keys
that it has drawn itself. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Unif Finset

variable {α : Type} [HasInput α] {e : α → Unif.Tree}

omit [HasInput α] in
private theorem uSpan_sup {X : α → Type} [∀ a, AddCommGroup (X a)] [∀ a, Module F2 (X a)] [∀ a, Coded (X a)]
    {U W : ∀ a, Submodule F2 (X a)} (hU : USpan e U) (hW : USpan e W) : USpan e fun a => U a ⊔ W a := by
  obtain ⟨l, hl, left⟩ := hU
  obtain ⟨r, hr, right⟩ := hW
  refine ⟨fun a => l a ++ r a, by ptime, fun a => ?_⟩
  dsimp only
  rw [← left, ← right, ← Submodule.span_union]
  exact congrArg _ (Set.ext fun _ => List.mem_append)

/-- Let `G i` look uniform in the space `W i`, and let `R i` differ from it by an element of M and the spaces of higher
rank. Then a uniform element of M plus all the `R i` looks uniform in the sum of all the spaces. -/
theorem Secure.absorb {X ι K : α → Type} [∀ a, AddCommGroup (X a)] [∀ a, Module F2 (X a)] [∀ a, Finite (X a)]
    [∀ a, Coded (X a)] [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, Coded (K a)] [∀ a, Finite (K a)]
    [∀ a, Nonempty (K a)] (rk : ∀ a, ι a → ℕ) {M : ∀ a, Submodule F2 (X a)} {W : ∀ a, ι a → Submodule F2 (X a)}
    {G R : ∀ a, ι a → K a → X a} (h : Secure (ext e ι) (fun p => law (G p.1 p.2)) fun p => unifOn (W p.1 p.2))
    (rest : ∀ a i k, R a i k - G a i k ∈ M a ⊔ ⨆ (j) (_ : rk a i < rk a j), W a j) (hrk : PTime e rk) (hX : PAdd e X)
    (hK : Coins e K) (hR : PTime (ext (ext e ι) fun p => K p.1) fun q => R q.1.1 q.1.2 q.2)
    (spans : USpan (ext e fun a => Finset (ι a)) fun p => M p.1 ⊔ ⨆ j : {j // j ∉ p.2}, W p.1 j) :
    Secure e (fun a => law fun p : (ι a → K a) × M a => p.2.1 + ∑ i, R a i (p.1 i))
      fun a => unifOn (M a ⊔ ⨆ i, W a i) := by
  classical
  have hι := hrk.listed
  -- In the hybrid for the set U, the summands in U are real, and the mask ranges over all the other spaces.
  obtain ⟨N, hN, eq⟩ : ∃ N : ∀ a, Finset (ι a) → Submodule F2 (X a),
      USpan (ext e fun a => Finset (ι a)) (fun p => N p.1 p.2) ∧ ∀ a U, N a U = M a ⊔ ⨆ j : {j // j ∉ U}, W a j :=
    ⟨fun a U => M a ⊔ ⨆ j : {j // j ∉ U}, W a j, spans, fun _ _ => rfl⟩
  have le (a U) (P : Submodule F2 (X a)) : N a U ≤ P ↔ M a ≤ P ∧ ∀ j ∉ U, W a j ≤ P := by
    simp only [eq, sup_le_iff, iSup_le_iff, Subtype.forall]
  have swap (a) (P : Submodule F2 (X a)) (U : Finset (ι a)) :
    (law fun p : (ι a → K a) × P => p.2.1 + ∑ i ∈ U, R a i (p.1 i)) =
    (unif (ι a → K a)).bind fun k => (unifOn P).map (· + ∑ i ∈ U, R a i (k i)) := Pke.law_prod _
  refine (Secure.chain_insert rk
    (fun a U => law fun p : (ι a → K a) × N a U => p.2.1 + ∑ i ∈ U, R a i (p.1 i)) ?_).congr (fun a => ?_) fun a => ?_
  rotate_left
  · rw [swap, swap, show N a univ = M a from eq_of_forall_ge_iff fun P => by simp [le]]
  · rw [← show N a ∅ = M a ⊔ ⨆ i, W a i from eq_of_forall_ge_iff fun P => by simp [le]]
    simp only [sum_empty, add_zero]
    exact (law_snd _).symm
  refine (Secure.step (e := ext e fun a => ι a × Finset (ι a)) (X := fun p => G p.1 p.2.1)
    (Y := fun p (w : W p.1 p.2.1) => w.1) (h.pull fun p : Σ a, ι a × Finset (ι a) => ⟨p.1, p.2.1⟩)
    fun p (ξ : (ι p.1 → K p.1) × N p.1 (insert p.2.1 p.2.2)) x =>
      ξ.2.1 + x + ∑ i ∈ p.2.2, R p.1 i (ξ.1 i)).restrict.congr ?_ ?_ <;>
    rintro ⟨⟨a, i, U⟩, new, last⟩ <;> dsimp only at new last ⊢
  · have all := (le a (insert i U) _).1 le_rfl
    have mem (c) : R a i c - G a i c ∈ N a (insert i U) :=
      (sup_le all.1 (iSup₂_le fun j (lt : rk a i < rk a j) => all.2 j fun mem =>
        (mem_insert.1 mem).elim (fun same => (same ▸ lt).false) fun mem => (last j mem).not_gt lt)) (rest a i c)
    -- The key at i is drawn again, and the mask takes up the remainder.
    let move : ((ι a → K a) × N a (insert i U)) × K a ≃ ((ι a → K a) × N a (insert i U)) × K a :=
      ⟨fun q => ((q.1.1, q.1.2 + ⟨_, mem q.2⟩), q.2), fun q => ((q.1.1, q.1.2 - ⟨_, mem q.2⟩), q.2),
        fun _ => by simp, fun _ => by simp⟩
    have again := law_comp ((isPart_update (K := fun _ => K a) i).fst (Ξ := N a (insert i U))).law_set
      fun p => p.2.1 + ∑ j ∈ insert i U, R a j (p.1 j)
    have moved := law_equiv move fun q => q.1.2.1 + G a i q.2 + ∑ j ∈ U, R a j (q.1.1 j)
    refine again.symm.trans (Eq.trans (law_congr fun q => ?_) moved)
    dsimp only
    show _ = q.1.2.1 + (R a i q.2 - G a i q.2) + G a i q.2 + ∑ j ∈ U, R a j (q.1.1 j)
    rw [sum_insert new, Function.update_self, sum_congr rfl fun j mem => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem mem new)]]
    abel
  · rw [swap, show N a U = N a (insert i U) ⊔ W a i from eq_of_forall_ge_iff fun P => by
      simp only [sup_le_iff, le, mem_insert]; grind, unifOn_sup, Pke.law_prod, ← law_id (Ω := _ × _), Pke.law_prod]
    rfl

variable {n w d lam : α → ℕ} {Nd J : α → Type} [∀ a, Coded (Nd a)] [∀ a, Fintype (Nd a)] [∀ a, Coded (J a)]
  [∀ a, Fintype (J a)] {C : α → Codes} [∀ a, (C a).IsCoded] {σ : ∀ a, Keys.System (Nd a) (C a) (Fin (n a))}

/-- The tables that the children of ν can absorb, once the coordinates on its path are set to zero. -/
def remainders {Nd : Type} {C : Codes} {n : ℕ} (σ : Keys.System Nd C (Fin n)) (ν : Nd) : Submodule F2 (Table (Fin n)) :=
  ⨆ (W : Finset (Fin n)) (_ : ∃ ν', σ.depth ν' = σ.depth ν + 1 ∧ σ.path ν' ⊆ σ.path ν ∪ W), Bl W

/-- **The reduction of Proposition 10.3.** Pseudorandom arrays that split at the inner nodes give the pads of the tree,
for one window D and one choice S of cuts. -/
theorem exists_tree_pads {J₀ : Type} [Coded J₀] [Fintype J₀] [DecidableEq J₀] [∀ a, DecidableEq (J a)]
    {D : ∀ a, Finset (Fin (n a))} {S : ∀ a, (σ a).Inner (d a) × J a → Finset (Fin (n a))} {cut : ∀ a, J₀ ↪ J a}
    {F : ∀ p : Σ a, (σ a).Inner (d a), V (lam p.1) → (V (w p.1) × V (w p.1)) × V (n p.1) → F2} {len : α → ℕ}
    (hσ : USystem e σ) (hn : LogSize e n) (hw : LogSize e w) (hd : PTime e d) (hlam : PTime e lam) (hJ : Listed e J)
    (hD : PTime e D) (hcut : PTime e fun a => ⇑(cut a)) (long : ∀ a, len a = Nat.card ((σ a).Inner (d a)) * lam a)
    (secure : LooksUniform (ext e fun a => (σ a).Inner (d a)) F)
    (splits : Splits (ext (ext e fun a => (σ a).Inner (d a)) fun p => V (lam p.1)) (fun q => (σ q.1.1).below q.1.2)
      (fun q j => S q.1.1 (q.1.2, cut q.1.1 j)) (fun q => remainders (σ q.1.1) q.1.2) fun q => F q.1 q.2) :
    ∃ P Q : ∀ a, V (len a) → (σ a).Inner (d a) × J a → V (w a) → Table (Fin (n a)),
      PTime (ext e fun a => V (len a)) (fun p => P p.1 p.2) ∧ PTime (ext e fun a => V (len a)) (fun p => Q p.1 p.2) ∧
      (∀ a k y i, P a k y i ∈ Bl (D a ∪ ((σ a).la y.1 \ S a y))) ∧
      (∀ a k y i, Q a k y i ∈ Bl (D a ∪ ((σ a).la y.1 ∩ S a y))) ∧
      Secure e (fun a => law fun (ω : V (len a) × (V (w a) × V (w a) →
            ↥(⨆ ν : {ν // (σ a).depth ν = d a}, Bl (D a ∪ (σ a).path ν)))) (i : V (w a) × V (w a)) =>
          (ω.2 i : Table (Fin (n a))) + ∑ y, P a ω.1 y i.1 * Q a ω.1 y i.2)
        fun a => law fun (t : V (w a) × V (w a) → Bl (D a)) i => (t i : Table (Fin (n a))) := by
  obtain ⟨P, Q, hP, hQ, left, right, rest⟩ := splits
  have ⟨_, _, _, _⟩ := hn
  have := hw.cube
  have := hσ.path
  have nodes := hσ.depth.listed
  have := hσ.depth
  have inner : Listed e fun a => (σ a).Inner (d a) := by ptime
  obtain ⟨slot, hslot⟩ := (inner.prod (.fin hlam)).exists_embedding (κ := fun a => Fin (len a))
    (.fin (by rw [funext long]; ptime)) fun a => by rw [Nat.card_prod, long]; simp
  -- A factor is read with the window and the path set to zero. The unused cuts get the factor 0.
  let lift (P : ∀ q : Σ p : Σ a, (σ a).Inner (d a), V (lam p.1), J₀ → V (w q.1.1) → Table (Fin (n q.1.1))) (a o k)
      (j : J a) (i : V (w a)) : Table (Fin (n a)) :=
    fun x => ∑ j₀, if cut a j₀ = j then P ⟨⟨a, o⟩, k⟩ j₀ i (zeroOn (D a ∪ (σ a).path o) x) else 0
  have time {P} (hP : PTime (ext (ext e fun a => (σ a).Inner (d a)) fun p => V (lam p.1)) P) :
      PTime (ext (ext e fun a => (σ a).Inner (d a)) fun p => V (lam p.1)) fun q => lift P q.1.1 q.1.2 q.2 := by
    unfold lift zeroOn Finset.piecewise
    ptime
  have blind {P : ∀ q : Σ p : Σ a, (σ a).Inner (d a), V (lam p.1), J₀ → V (w q.1.1) → Table (Fin (n q.1.1))} {a}
      {o : (σ a).Inner (d a)} {k j i} {W : Finset (Fin (n a))} (h : ∀ j₀, cut a j₀ = j → P ⟨⟨a, o⟩, k⟩ j₀ i ∈ Bl W) :
      lift P a o k j i ∈ Bl (D a ∪ (σ a).path o ∪ W) := fun x x' same =>
    sum_congr rfl fun j₀ _ => ite_congr rfl (fun eq => Bl.comp_zeroOn (h j₀ eq) _ x x' same) fun _ => rfl
  have product (a) (o : (σ a).Inner (d a)) (k i i') : ∑ j, lift P a o k j i * lift Q a o k j i' =
      fun x => (∑ j, P ⟨⟨a, o⟩, k⟩ j i * Q ⟨⟨a, o⟩, k⟩ j i') (zeroOn (D a ∪ (σ a).path o) x) := by
    funext x
    simp only [Finset.sum_apply, Pi.mul_apply, lift]
    refine (Fintype.sum_of_injective _ (cut a).injective _ _ (fun j unused => ?_) fun j => by simp).symm
    simp [show ∀ j₀, ¬cut a j₀ = j from fun j₀ eq => unused ⟨j₀, eq⟩]
  have memP (a) (o : (σ a).Inner (d a)) (k j i) : lift P a o k j i ∈ Bl (D a ∪ ((σ a).la o \ S a (o, j))) :=
    Bl.mono (blind (W := (σ a).below o \ S a (o, j)) fun j₀ eq => eq ▸ left ⟨⟨a, o⟩, k⟩ j₀ i) (by grind [System.la])
  have memQ (a) (o : (σ a).Inner (d a)) (k j i) : lift Q a o k j i ∈ Bl (D a ∪ ((σ a).la o ∩ S a (o, j))) :=
    Bl.mono (blind (W := (σ a).below o ∩ S a (o, j)) fun j₀ eq => eq ▸ right ⟨⟨a, o⟩, k⟩ j₀ i) (by grind [System.la])
  replace hP := time hP
  replace hQ := time hQ
  generalize lift P = P', lift Q = Q' at *
  clear time blind lift
  refine ⟨fun a k y => P' a y.1 (fun i => k (slot a (y.1, i))) y.2,
    fun a k y => Q' a y.1 (fun i => k (slot a (y.1, i))) y.2,
    by ptime, by ptime, fun _ _ _ _ => memP _ _ _ _ _, fun _ _ _ _ => memQ _ _ _ _ _, ?_⟩
  -- The mask ranges over the spaces of the leaves. The array of a node looks uniform in its own space, and its
  -- remainder lies in the spaces of deeper nodes.
  let M (a) := ⨆ ν : {ν // (σ a).depth ν = d a}, Bl (D a ∪ (σ a).path ν)
  have span : USpan (ext e Nd) fun p => Bl (D p.1 ∪ (σ p.1).path p.2) :=
    uSpan_Bl (by ptime) (by simp only [Fintype.card_fin]; ptime) (by ptime)
  have spans : USpan (ext e fun a => Finset ((σ a).Inner (d a)))
      fun p => M p.1 ⊔ ⨆ o : {o // o ∉ p.2}, Bl (D p.1 ∪ (σ p.1).path o.1) :=
    uSpan_sup (.iSup (by ptime) (by ptime)) (.iSup (by ptime) (by ptime))
  refine (Secure.absorb (K := fun a => V (lam a)) (fun a (o : (σ a).Inner (d a)) => (σ a).depth o)
    (M := fun a => .pi Set.univ fun _ : V (w a) × V (w a) => M a)
    (W := fun a o => .pi Set.univ fun _ => Bl (D a ∪ (σ a).path o))
    (G := fun a o k i x => F ⟨a, o⟩ k (i, zeroOn (D a ∪ (σ a).path o) x))
    (R := fun a o k i => ∑ j, P' a o k j i.1 * Q' a o k j i.2) ?_ (fun a o k => ?_) (by ptime) (by ptime) (by ptime)
    (by ptime) (by simp only [← pi_iSup, ← pi_sup]; exact .pi (by ptime) (by ptime) (spans.pull _ ptree_ext))).congr
    (fun a => ?_) fun a => ?_
  · refine (Secure.map secure (fun p T i x => T (i, zeroOn (D p.1 ∪ (σ p.1).path p.2) x))
      (by unfold zeroOn Finset.piecewise; ptime)).congr (fun _ => rfl) fun p => Eq.symm ?_
    refine law_eq_unifOn (AddMonoidHom.mk'
      (fun (T : (V (w p.1) × V (w p.1)) × V (n p.1) → F2) i x => T (i, zeroOn (D p.1 ∪ (σ p.1).path p.2) x))
      fun _ _ => rfl) fun T => ⟨fun mem =>
        ⟨fun q => T q.1 q.2, funext₂ fun i x => mem i trivial _ _ fun _ out => piecewise_eq_of_notMem _ _ _ out⟩, ?_⟩
    rintro ⟨T, rfl⟩ i - x x' same
    exact congrArg (fun x => T (i, x)) (funext fun c => ite_congr rfl (fun _ => rfl) (same c))
  · simp only [← pi_iSup, ← pi_sup]
    have next : remainders (σ a) o ≤
        (M a ⊔ ⨆ (o' : (σ a).Inner (d a)) (_ : (σ a).depth o < (σ a).depth o'), Bl (D a ∪ (σ a).path o')).comap
        (LinearMap.funLeft F2 F2 (zeroOn (D a ∪ (σ a).path o))) := iSup₂_le fun W ⟨ν, deeper, sub⟩ T mem => by
        have mem : _ ∈ Bl (D a ∪ (σ a).path ν) := Bl.mono (Bl.comp_zeroOn mem (D a ∪ (σ a).path o))
          ((union_subset_union subset_rfl sub).trans (union_assoc ..).ge)
        by_cases lt : (σ a).depth ν < d a
        · exact Submodule.mem_sup_right
            (Submodule.mem_iSup_of_mem ⟨ν, lt⟩ (Submodule.mem_iSup_of_mem (deeper ▸ Nat.lt_succ_self _) mem))
        · exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨ν, by have := o.2; omega⟩ mem)
    intro i _
    convert next (rest ⟨⟨a, o⟩, k⟩ i.1 i.2) using 0
    refine iff_of_eq (congrArg (· ∈ _) (funext fun x => ?_))
    simp only [Pi.sub_apply, product, CharTwo.sub_eq_add]
    exact add_comm ..
  · have keys : (law fun (k : V (len a)) o i => k (slot a (o, i))) = unif _ :=
      (law_comp (law_restrict (slot a).injective) (Equiv.curry _ _ F2)).trans (law_bijective (Equiv.curry ..).bijective)
    rw [law_prod, law_prod, ← keys, law_bind]
    refine Law.bind_congr _ fun k => (law_comp_congr (unifOn_pi fun _ : V (w a) × V (w a) => M a) fun u i => u i +
      ∑ y : (σ a).Inner (d a) × J a, P' a y.1 (fun i => k (slot a (y.1, i))) y.2 i.1 *
        Q' a y.1 (fun i => k (slot a (y.1, i))) y.2 i.2).trans (law_congr fun u => funext fun i => ?_)
    simp [Fintype.sum_prod_type]
  · rw [unifOn_pi, ← pi_iSup, ← pi_sup]
    refine congrArg (fun W : Keys.Sub (Fin (n a)) => unifOn (.pi Set.univ fun _ : V (w a) × V (w a) => W))
      (le_antisymm ?_
        (sup_le (iSup_le fun _ => Bl_antitone subset_union_left) (iSup_le fun _ => Bl_antitone subset_union_left)))
    have root : Bl (D a) ≤ Bl (D a ∪ (σ a).path (σ a).root) := by rw [(σ a).path_root, union_empty]
    rcases (d a).eq_zero_or_pos with zero | pos
    · exact le_sup_of_le_left (le_iSup_of_le ⟨(σ a).root, (σ a).depth_root.trans zero.symm⟩ root)
    · exact le_sup_of_le_right (le_iSup_of_le ⟨(σ a).root, (σ a).depth_root.trans_lt pos⟩ root)

end NoAdvice
