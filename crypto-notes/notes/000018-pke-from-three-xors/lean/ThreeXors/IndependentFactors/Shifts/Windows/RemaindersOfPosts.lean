import ThreeXors.IndependentFactors.Shifts.Reduction.CombiningSelectors
import ThreeXors.IndependentFactors.Shifts.Windows.WindowsOfPostedFactors

/-! # The remainders of the posts

Lemma 26.58 and the middle part of Lemma 26.62. The factors of all bins are posted in the same aggregates and planted in
the same noise products, so left and right factors of different bins get multiplied. Different bins have different
names, whose opposite halves overlap. Hence these products are sums on preliminary triples (`rekey_preliminary`,
`cross_preliminary`). -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

namespace Engine
variable {S : Engine} {u : S.Us}

/-- **Lemma 26.58.** A left and a right key window of different bins give a remainder pair. Both contain the term
ζ(z, z', K, K'). -/
theorem remainderPair_of_keyWin {ty} {y y' : S.Tgs u} (ne : y ≠ y') {W W' G : Finset S.X}
    (h : S.KeyWin u.1 ty false y.1 W) (h' : S.KeyWin u.1 ty true y'.1 W') (hG : S.Last u.1 G) :
    S.RemainderPair u.1 (W ∩ W') G := by
  obtain ⟨⟨K, hK, rfl⟩, K', hK', rfl⟩ := And.intro h h'
  have fresh := World.fresh_zeta₂ u.2.pass hK.core hK'.core (enc₂_name_ne ty y.2 y'.2 (Subtype.coe_ne_coe.2 ne))
  refine remainderPair_of_bins y.2 y'.2 ⟨fresh.noClash, fresh.card_le, fun l hl => (fresh.mem l hl).imp_right
    fun e => ⟨e, fun zero => ?_⟩⟩ ((S.good.graded.wB_succ _).trans' (by simp only [Setting.p]; omega))
    (union_subset (inter_subset_inter subset_union_left subset_union_left)
      (World.meet_zeta₂_subset.trans (inter_subset_inter subset_union_right subset_union_right)))
    (hG.mono subset_union_right)
  -- At pass 0 this term has no late literal: the cores are key cores, and the piece comes from a holder of the batch.
  obtain hl | hl := mem_union.1 hl
  · exact (mem_union.1 hl).elim (hK.early zero l) (hK'.early zero l)
  · refine (currentLit_of_batchHolder (.inr (.inl rfl)) ?_).2 zero
    obtain rfl | rfl : l = _ ∨ l = _ := (mem_insert.1 hl).imp_right mem_singleton.1 <;> rfl

/-- So a product of planted roots of different bins is a sum on preliminary triples. -/
private theorem keys_mul_keys_preliminary (ty e e') {y y' : S.Tgs u} (ne : y ≠ y') :
    S.keys u ty e false y * S.keys u ty e' true y' ∈ S.F.symbols.span (S.Preliminary u.1) := by
  refine Symbols.mul_mem_span (S.keys_mem u ty e false y) (S.keys_mem u ty e' true y') ?_
  rintro _ _ _ _ _ _ ⟨h, rfl, rfl⟩ ⟨h', rfl, rfl⟩
  exact ⟨remainderPair_of_keyWin ne h h' (last_univ.mono (by simp)), .inr rootedDegree_planted_planted⟩

/-- The cross terms of a batch are sums of such products. -/
theorem cross_preliminary (π) : S.cross u π ∈ S.F.symbols.span (S.Preliminary u.1) := by
  refine sum_mem fun ty _ => sum_mem fun y _ => sum_mem fun y' hy' => ?_
  have mem (e e') := keys_mul_keys_preliminary ty e e' (mem_filter.1 hy').2.symm
  unfold crossAt
  split
  exacts [ite_mem.2 ⟨fun _ => mem _ _, fun _ => zero_mem _⟩,
    sum_mem fun _ _ => sum_mem fun _ _ => ite_mem.2 ⟨fun _ => mem _ _, fun _ => zero_mem _⟩, zero_mem _]

/-- The left wire of one bin and the right wire of another form a next-pass unknown. -/
private theorem nextUnknown_pair {Y Y' g g'} (h : S.IsTg u.1 (Y, .pair g)) (h' : S.IsTg u.1 (Y', .pair g')) :
    S.NextUnknown u.1 (.pair fun a => bif a then g' true else g false) :=
  ⟨fun | false => h.pay false | true => h'.pay true, fun | false => h.tagged false | true => h'.tagged true⟩

/-- So does a condition on the values of the juntas of two bins, which reads at most twice as many bits. -/
private theorem nextUnknown_both {Y Y' s s'} (h : S.IsTg u.1 (Y, .sel s)) (h' : S.IsTg u.1 (Y', .sel s')) (e e') :
    S.NextUnknown u.1 (.sel (s.both e s' e')) :=
  ⟨⟨h.pay.1, (h.pay.2.both h'.pay.2 e e').mono (Nat.two_pow_succ _).ge⟩, h.tagged⟩

/-- Cross terms occur only with next-pass unknowns. -/
theorem cross_eq_zero {π} (h : ¬S.NextUnknown u.1 π) : S.cross u π = 0 := by
  refine sum_eq_zero fun ty _ => sum_eq_zero ?_
  rintro ⟨⟨Y, g | s⟩, hy⟩ - <;> refine sum_eq_zero ?_ <;> rintro ⟨⟨Y', g' | s'⟩, hy'⟩ -
  exacts [ite_eq_right fun e : π = _ => h (e ▸ nextUnknown_pair hy hy'), rfl, rfl,
    sum_eq_zero fun e _ => sum_eq_zero fun e' _ => ite_eq_right fun eq : π = _ => h (eq ▸ nextUnknown_both hy hy' e e')]

end Engine

/-- The remainder from exchanging the posted factors for the planted roots is a sum on preliminary triples. Each of its
products has factors of different bins. -/
theorem Print.rekey_preliminary {S : Engine} {s : ℕ} {ε : ℝ} (μ : Print S s ε) (κ : μ.SKey) (u : S.Us) (ty e y) :
    Rekey.rest (fun _ => ()) (μ.out κ u ty e false) (μ.out κ u ty e true) (S.keys u ty e false) (S.keys u ty e true) y ∈
      S.F.symbols.span (S.Preliminary u.1) := by
  refine Symbols.span_le (fun F G t h => Symbols.Mon_le_span_of ?_) (Rekey.rest_mem (μ.posted_left_mem κ u ty e)
    (μ.posted_right_mem κ u ty e) (S.keys_mem u ty e false) (S.keys_mem u ty e true) y)
  have last := Engine.last_univ (u := u)
  -- Two posted factors have a regular multidegree. The other products have a planted left root, and are rooted.
  obtain ⟨ne, -, ⟨h, last, tidy⟩ | ⟨h, rfl, rfl⟩, h', rfl, rfl⟩ |
    ⟨ne, -, ⟨h, rfl, rfl⟩, ⟨h', rfl, rfl⟩ | ⟨h', rfl, rfl⟩⟩ := h
  exacts [⟨Engine.remainderPair_of_keyWin ne h h' (last.mono (by grind)), .inl tidy⟩,
    ⟨Engine.remainderPair_of_keyWin ne h h' (last.mono (by simp)), .inr (Engine.rootedDegree_planted_right ty)⟩,
    ⟨Engine.remainderPair_of_keyWin ne.symm h h' (last.mono (by simp)), .inr (Engine.rootedDegree_planted_right ty)⟩,
    ⟨Engine.remainderPair_of_keyWin ne.symm h h' (last.mono (by simp)), .inr Engine.rootedDegree_planted_planted⟩]

end Pke.IndependentFactors.Shift
