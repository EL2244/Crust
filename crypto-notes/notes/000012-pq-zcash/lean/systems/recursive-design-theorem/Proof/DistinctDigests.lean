import Proof.CipherBundles
/-! Digests differ; unasked calls are not named. Bundles of one point. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum TowerProofs.Rows.instDecidableEqD TowerProofs.Rows.instDecidableEqIn TowerProofs.Rows.instDecidableEqOut
set_option exponentiation.threshold 600
namespace ReadStatement
open TowerProofs Rows
open TowerProofs.BlakeCipher (low outp card_O card_D card_K low_density)
def one : Bun ((D × D) ⊕ Empty) Out In 1 where
  pt z _ := (.inl (z.m0, z.m1), ⟨z.cv, z.ct⟩)
  inj {z _ y _} e := ⟨by cases z; cases y; cases e; rfl, Subsingleton.elim ..⟩
  Real _ := True
  own p := (⟨p.2.lo, p.2.hi, (p.1.elim id nofun).1, (p.1.elim id nofun).2⟩, 0)
  own_pt | .inl _, _, _ => rfl
theorem lows (S : Finset D) : (#{y : Out | low y ∈ S} : ℝ) ≤ #S / 2 ^ 256 * Fintype.card Out := le_trans (le_of_eq (congrArg _ (card_equiv (outp default) fun _ => by simp [outp]))) (low_density S)
theorem dg_eq {ω u s} {D : Finset (In × (Fin 1 → Out))} (c : ∀ e ∈ D, one.cell ω e.1 = e.2) (m : (zc u, s) ∈ D) : low (s 0) = eW (cmp (res ω ·) u).1 := by rw [← show one.cell ω _ = s from c _ m]; rfl
def Twin (D : Finset (In × (Fin 1 → Out))) : Prop := ∃ u v s t, (zc u, s) ∈ D ∧ (zc v, t) ∈ D ∧ u ≠ v ∧ low (s 0) = low (t 0)
theorem Twin.new {D z c} (n : ¬ Twin D) : Twin (insert (z, c) D) → (∃ u, zc u = z) ∧ low (c 0) ∈ D.image fun e => low (e.2 0) := by
  rintro ⟨u, v, s, t, a, b, x, e⟩; rcases mem_insert.1 a with a' | a' <;> rcases mem_insert.1 b with b' | b'
  exacts [(x (zc_one (congrArg Prod.fst (a'.trans b'.symm)))).elim, by cases a'; exact ⟨⟨_, rfl⟩, mem_image.2 ⟨(_, _), b', e.symm⟩⟩, by cases b'; exact ⟨⟨_, rfl⟩, mem_image.2 ⟨(_, _), a', e⟩⟩, (n ⟨u, v, s, t, a', b', x, e⟩).elim]
theorem twin_step : one.ideal.Step Twin (2 ^ 131) (2 * (1 / 2 ^ 128)) (2 * (1 / 2 ^ 252)) := by
  refine one.step (by positivity) (by positivity) (by rw [card_O]; norm_num) (by rw [card_O]; norm_num) (by rw [card_O]; norm_num) (fun L z n => ?_) fun L k y _ n => ?_
  · refine le_trans (Nat.cast_le.2 (card_le_card fun c m => mf.2 ⟨mem_univ _, (Twin.new n (mf.1 m).2).2⟩)) (cell_density 0 (low · ∈ _) (le_trans (by convert lows _) (mul_le_mul_of_nonneg_right ?_ (by positivity))))
    have : (#(L.image fun e => low (e.2 0)) : ℝ) ≤ #L := Nat.cast_le.2 card_image_le
    have : (0 : ℝ) ≤ #L := by positivity
    linarith
  · refine le_trans (Nat.cast_le.2 ((card_le_card (t := (univ : Finset (D × TowerField.K × TowerField.K)).image fun p => ⟨p.1, ⟨IV.a.toBitVec, IV.b.toBitVec, p.2.1, p.2.2⟩⟩) fun x m => ?_).trans card_image_le)) ?_
    · obtain ⟨-, c, -, b⟩ := (mf.1 m).2; obtain ⟨u, e⟩ := (Twin.new n b).1
      exact mem_image.2 ⟨(x.lo, u.t.toBitVec, u.lf.toBitVec), mem_univ _, congrArg (Out.mk x.lo) (congrArg In.ct e)⟩
    · rw [card_univ, Fintype.card_prod, Fintype.card_prod, card_D, card_K, card_O]; exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
/-- a fresh point meets a set of digests -/
theorem fresh {L z} (f : ∀ e ∈ L, e.1 ≠ z) (l : #L ≤ 2 ^ 121) (S : Finset D) : (#{ω ∈ one.ideal.con L | low (one.cell ω z 0) ∈ S} : ℝ) ≤ 2 * (#S / 2 ^ 256) * #(one.ideal.con L) := by
  have h : ∀ y, (#(one.ideal.con (insert (z, fun _ => y) L)) : ℝ) ≤ 2 / Fintype.card Out * #(one.ideal.con L) := fun y => by
    have := le_trans (Nat.mul_le_mul_left _ (show 2 ^ 511 ≤ _ by rw [pow_one, card_O]; omega)) (one.fwd_point L z (fun _ => y) f)
    have := (Nat.cast_le (α := ℝ)).2 this; rw [card_O]; push_cast at this ⊢; linarith
  refine le_trans (Nat.cast_le.2 ((card_le_card (t := ({y | low y ∈ S} : Finset _).biUnion fun y => one.ideal.con (insert (z, fun _ => y) L)) fun ω m => ?_).trans card_biUnion_le)) ?_
  · exact mem_biUnion.2 ⟨_, mem_filter.2 ⟨mem_univ _, (mem_filter.1 m).2⟩, one.ideal.mem_con.2 ((forall_mem_insert ..).2 ⟨rfl, one.ideal.mem_con.1 (mem_filter.1 m).1⟩)⟩
  · rw [Nat.cast_sum]; refine (sum_le_card_nsmul _ _ _ fun y _ => h y).trans ?_
    rw [nsmul_eq_mul]; refine (mul_le_mul_of_nonneg_right (lows S) (by positivity)).trans_eq ?_
    rw [card_O]; push_cast; ring
instance : Nonempty Call := ⟨⟨0, 0, 0, 0, 0⟩⟩
theorem world : World := by
  refine ⟨fun _ _ _ _ r => world1 r, (world1 (b := one) (fun _ => trivial) Twin (fun _ _ => Twin) _ _ 0 (by positivity) (by positivity) (by simp [Twin]) twin_step (fun _ _ => twin_step) fun _ _ n => ⟨∅, by simp, fun _ _ => n⟩).mono ?_ (by norm_num) (by norm_num),
    fun g => (world2 (b := one) (fun _ => trivial) fun Q L q l => ?_).mono (fun _ _ _ _ => id) (by positivity) le_rfl⟩
  · rintro _ _ _ C n L ⟨ω, rfl, c, a, -⟩; refine by_contra fun t => n fun u m v k e => by_contra fun x => t ?_
    obtain ⟨s, m⟩ := a u m; obtain ⟨t, k⟩ := a v k
    exact ⟨u, v, s, t, m, k, x, (dg_eq c m).trans ((congrArg eW e).trans (dg_eq c k).symm)⟩
  let S := L.biUnion fun e => {e.1.cv, e.1.m0, e.1.m1}; let Z := (L.image fun e => zc (g (Function.invFun zc e.1))).filter fun z => ∀ e ∈ L, e.1 ≠ z
  have s : (#S : ℝ) ≤ (Q + Q) * 3 := by exact_mod_cast (card_biUnion_le_card_mul _ _ 3 fun _ _ => card_le_three).trans (Nat.mul_le_mul_right _ l)
  have z : (#Z : ℝ) ≤ Q + Q := by exact_mod_cast (card_filter_le ..).trans (card_image_le.trans l)
  refine le_trans (Nat.cast_le.2 ((card_le_card (t := Z.biUnion fun z => {ω ∈ one.ideal.con L | low (one.cell ω z 0) ∈ S}) fun ω m => ?_).trans card_biUnion_le)) ?_
  · obtain ⟨c, C, a, n⟩ := mem_filter.1 m; simp only [Early, not_forall] at n; obtain ⟨u, m, v, k, e, n⟩ := n; obtain ⟨_, m⟩ := a.1 u m; obtain ⟨_, k⟩ := a.1 v k
    refine mem_biUnion.2 ⟨zc (g u), mem_filter.2 ⟨mem_image.2 ⟨_, m, congrArg (zc <| g ·) (Function.leftInverse_invFun zc_one u)⟩, fun e m x => have ⟨_, p, q⟩ := a.2 e m; n (q _ (x.symm.trans p))⟩, mem_filter.2 ⟨c, mem_biUnion.2 ⟨_, k, ?_⟩⟩⟩
    show eW (cmp (res ω ·) (g u)).1 ∈ ({eW v.k, eW v.p, eW v.q} : Finset _); simpa using e
  · rw [Nat.cast_sum]; refine (sum_le_card_nsmul _ _ _ fun y m => fresh (mem_filter.1 m).2 (by omega) S).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ((mul_le_mul z (show _ ≤ 2 * ((Q + Q) * 3 / 2 ^ 256 : ℝ) by gcongr) (by positivity) (by positivity)).trans ?_) (by positivity)
    nlinarith [sq_nonneg (Q : ℝ)]
#print axioms world
end ReadStatement
