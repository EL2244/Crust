import ShannonKEM.DecryptionFailures.NoiseWeight.Coarse.OnePass
/-! This file proves `chained`, which carries the bound of `split` on the distribution of the noise
weight over to every key that passes the overlap test, under numerical conditions on the parameters.
The proof shows that each such key has a set of positions on which its secret vectors have disjoint
supports, consisting of exactly `a` ones of each vector and `e` positions in which all the vectors
are zero. It then separates this set from the remaining positions and applies `split`. -/
noncomputable section
namespace ShannonKEM.NoiseLaw
open Classical Counting Basic Sum Scheme
variable {κ : Type} [Fintype κ]
/-- A set has subsets of every smaller size. -/
theorem subset {p : κ → Prop} {r : ℕ} (h : r ≤ cn p) : ∃ q : κ → Prop, (∀ x, q x → p x) ∧ cn q = r := by
  obtain ⟨s, inside, size⟩ :=
    Finset.exists_subset_card_eq (h.trans_eq (card_filter_eq_card_subtype p).symm)
  exact ⟨(· ∈ s), fun x hx => (Finset.mem_filter.1 (inside hx)).2, (Nat.card_eq_finsetCard s).trans size⟩
omit [Fintype κ] in
/-- Counting within the set `Y`. -/
theorem cn_sub (Y p : κ → Prop) : (cn fun x : {x // Y x} => p x.1) = cn fun x => Y x ∧ p x :=
  Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter Y p)
/-- Fewer than two elements with a property means that any two of them are equal. -/
theorem alone {p : κ → Prop} (h : ¬ 2 ≤ cn p) {i j : κ} (a : p i) (b : p j) : j = i := byContradiction fun n => by
  have := cn_split p (· = i)
  have := cn_pos (p := fun x => x = i ∧ p x) ⟨rfl, a⟩
  have := cn_pos (p := fun x => ¬ x = i ∧ p x) ⟨n, b⟩
  omega
/-- The conditions `Chain` bound the noise weight for every key within the limits. Each vector has
`a` ones that it shares with no other. With `e` empty positions these form the outside, and the rest
is the zone. -/
theorem chained : Chained := fun l a e o cc Q t C z s P φ W co c2 ct ht ok κ _ hn u hu pa => by
  have m := sum_mu hu
  simp only [Passes, onesAt_eq_mu] at pa
  obtain ⟨O, hO⟩ := axiomOfChoice fun i => subset (p := fun x => ¬ 2 ≤ mu u x ∧ u i x = 1) (r := a) (by
    have := cn_split (fun x => u i x = 1) fun x => 2 ≤ mu u x
    have : (cn fun x => 2 ≤ mu u x ∧ u i x = 1) ≤ C.B2 := Nat.le_trans (Nat.le_of_eq (cn_congr fun _ => And.comm)) (pa.2.1 i)
    have := hu i
    omega)
  obtain ⟨E, hE, cE⟩ := subset (p := fun x => mu u x = 0) (r := e) (Rat.natCast_le_natCast.1 (by
    have : ∑ _ : κ, 1 ≤ ∑ x, (ind (mu u x = 0) + mu u x) :=
      Finset.sum_le_sum fun x _ => by cases mu u x <;> simp [ind]
    rw [← cast_card_eq_sum, hn, Finset.sum_add_distrib, m, ← cn_eq] at this
    simp only [Rat.natCast_add, Rat.natCast_mul] at this
    keep this; lin))
  obtain ⟨Y, hY⟩ : ∃ Y : κ → Prop, ∀ x, Y x ↔ E x ∨ ∃ i, O i x := ⟨_, fun _ => Iff.rfl⟩
  have y1 (x : {x // Y x}) : ind (E x.1) + mu u x.1 = 1 ∧ mu u x.1 ≤ 1 := by
    rcases (hY _).1 x.2 with q | ⟨i, q⟩
    · rw [ind_pos q, hE _ q]; decide +kernel
    · have r := (hO i).1 _ q
      have : 0 < mu u x.1 := cn_pos (p := fun i => u i x.1 = 1) r.2
      rw [ind_neg fun s => by have := hE _ s; omega, show mu u x.1 = 1 by omega]; decide +kernel
  have y2 (i) : (cn fun x => Y x ∧ u i x = 1) = a := (cn_congr fun x => ⟨fun q => ((hY x).1 q.1).elim (fun r => absurd (hE x r) (Nat.ne_of_gt (cn_pos (p := fun i => u i x = 1) q.2)))
    fun ⟨j, r⟩ => alone (p := fun i => u i x = 1) ((hO j).1 x r).1 q.2 ((hO j).1 x r).2 ▸ r, fun q => ⟨(hY x).2 (.inr ⟨i, q⟩), ((hO i).1 x q).2⟩⟩).trans (hO i).2
  have m' : (∑ x : {x // Y x}, (mu u x.1 : ℚ)) = l * a := sum_mu (u := fun i (x : {x // Y x}) => u i x.1) fun i => (cn_sub Y fun x => u i x = 1).trans (y2 i)
  have hN : Nat.card {x // Y x} = l * a + e := Rat.natCast_inj.1 (by
    rw [cast_card_eq_sum, ← Fintype.sum_congr _ _ fun x => (y1 x).1, Finset.sum_add_distrib, m', ← cn_eq, cn_sub, cn_congr (q := E) fun x => ⟨And.right, fun q => ⟨(hY x).2 (.inl q), q⟩⟩, cE, Rat.natCast_add, Rat.natCast_mul, Rat.add_comm])
  let ε : {x // ¬ Y x} ⊕ {x // Y x} ≃ κ := (Equiv.sumComm _ _).trans (Equiv.sumCompl Y)
  refine Rat.le_trans (le_of_eq ?_) (split l a e o cc Q t z s P φ W _ _ (fun i x => u i (ε x)) ((cn_not Y).trans (by rw [hn, show cn Y = _ from hN, Nat.add_sub_cancel])) hN
    (fun i => ⟨(cn_sub (fun x => ¬ Y x) fun x => u i x = 1).trans (by have := cn_split (fun x => u i x = 1) Y; have := hu i; have := y2 i; omega), (cn_sub Y fun x => u i x = 1).trans (y2 i)⟩) (fun x => (y1 x).2) ?_
    (fun i k q => Nat.le_trans (Nat.le_of_eq (cn_sub (fun x => ¬ Y x) fun x => u i x = 1 ∧ u k x = 1)) (by
      have := cn_split (fun x => u i x = 1 ∧ u k x = 1) Y
      have : (cn fun x => u i x = 1 ∧ u k x = 1) ≤ C.B3 := pa.2.2 i k q
      omega)) ht ok)
  · rw [sum_word fun f => φ (noiseWeight u f), sum_word fun f => φ (noiseWeight (fun i x => u i (ε x)) f)]
    refine Finset.sum_equiv (ε.symm.arrowCongr (.refl Bit)) (by simp) fun f _ => ?_
    have weight : (cn fun x => f (ε x) = 1) = cn fun x => f x = 1 :=
      Nat.card_congr (ε.subtypeEquiv fun _ => Iff.rfl)
    have noise : noiseWeight (fun i x => u i (ε x)) (fun x => f (ε x)) = noiseWeight u f :=
      cn_congr fun i => Eq.congr_left (ε.sum_comp fun x => u i x * f x)
    rw [← weight, ← noise]; rfl
  · have whole := pa.1
    rw [← ε.sum_comp, Fintype.sum_sum_type] at whole
    have disjoint : ∑ x : {x // Y x}, ((mu u x.1 : ℚ) + 1) ≤ ∑ x, (2 : ℚ) ^ mu u (ε (inr x)) :=
      Finset.sum_le_sum fun x _ => mod_cast (mu u x.1).lt_two_pow_self
    rw [Finset.sum_add_distrib, m', ← cast_card_eq_sum, hN] at disjoint
    have bound := Rat.natCast_le_natCast.2 ct
    push_cast at disjoint bound
    show ∑ x, (2 : ℚ) ^ mu u (ε (inl x)) ≤ _
    linarith only [whole, disjoint, bound]
end ShannonKEM.NoiseLaw
