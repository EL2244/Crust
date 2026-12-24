import ShannonKEM.DecryptionFailures.OneBlock.RankOfCorrectSymbol
import ShannonKEM.DecryptionFailures.OneBlock.SharperComputation
import ShannonKEM.DecryptionFailures.OneBlock.Moments.LinkedPairsAreSound
import ShannonKEM.DecryptionFailures.OneBlock.DependencyGraph
/-! This file derives probability bounds for one inner block from a checked numerical certificate.
Its main result, `facts`, shows that if `cert1E` accepts a table of valid bounds, then the rank of
the correct symbol and the reliability of the block satisfy the bounds in `Facts`. The theorems
`oneU` and `oneL` apply this to the first and the second polynomial, the latter using the refined
tail bound on the rank proved in `tail_ok`. -/
noncomputable section
namespace ShannonKEM.Slots.InnerBlock
open Classical Counting ReedSolomon NoiseLaw ShannonKEM.Tables ShannonKEM.Tables.Metrics
variable {ι κ Ξ Ω : Type} {G b h u l lo clip d s θ Q ρ γ m : ℕ} {v : Win} {x : Line}
attribute [local irreducible] avg cn symbolRank reliability
/-- Once Stein's test function grows at the greatest rate beyond the mean, it goes on doing so. -/
theorem ph_line : ∀ n x, ph Q γ m x + Q ≤ (γ + x * ph Q γ m x) * Q / m ∧ m ≤ x * Q → ph Q γ m (x + n) = ph Q γ m x + n * Q
  | 0, _, _ => by rw [Nat.zero_mul]; rfl
  | n + 1, x, ⟨a, c⟩ => by
    have e : ph Q γ m (x + 1) = ph Q γ m x + Q := Nat.min_eq_left a
    rw [show x + (n + 1) = x + 1 + n by omega, ph_line n _ ⟨?_, by rw [Nat.succ_mul]; omega⟩, e, Nat.succ_mul, Nat.add_assoc, Nat.add_comm Q]
    rw [e]
    cases m; rw [Nat.div_zero] at a; omega
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)] at a ⊢
    have := Nat.mul_le_mul_right Q c
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm Q, Nat.succ_eq_add_one] at a this ⊢; omega
/-- So `climb` computes the test function. -/
theorem climb_eq : ∀ n x, climb Q γ m n x (ph Q γ m x) = ph Q γ m (x + n)
  | 0, _ => rfl
  | n + 1, x => by
    rw [show climb Q γ m (n + 1) x (ph Q γ m x) = cond ((ph Q γ m x + Q).ble ((γ + x * ph Q γ m x) * Q / m) && m.ble (x * Q)) (ph Q γ m x + (n + 1) * Q) (climb Q γ m n (x + 1) (ph Q γ m (x + 1))) by
      rw [ph, ← Checks.mn_eq]; simp only [climb, force_eq]; rfl, Bool.cond_eq_ite, climb_eq n, Nat.add_right_comm]
    simp only [Bool.and_eq_true, Nat.ble_eq]
    split; exact (ph_line _ x ‹_›).symm; rfl
/-- The mixture of two scaled upper bounds is a scaled upper bound on the mixture. -/
theorem mx_ok {y a c : ℚ} {A C : ℕ} (q : y * (2 ^ 32 : ℕ) ≤ (2 ^ 32 - θ : ℕ) * a + θ * c) (i : a * 2 ^ s ≤ A) (j : c * 2 ^ s ≤ C) : y * 2 ^ s ≤ mx θ A C := div_up _ (by decide) (by
  rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, Rat.mul_assoc, Rat.mul_comm (2 ^ s), ← Rat.mul_assoc]
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right q (two0 s)) ?_
  rw [Rat.add_mul, Rat.mul_assoc, Rat.mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left i Rat.natCast_nonneg) (mul_le_mul_of_nonneg_left j Rat.natCast_nonneg))
/-- This bounds the mean, over the multiplier given by `g`, of the number of indices that satisfy
`R`, when an index outside `P` can satisfy `R` only if an event of probability at most `θ / 2^32`
occurs. -/
theorem blend [Fintype ι] (C : Ξ → Prop) {P P' : Ξ → ι → Prop} (R : Symbol 32 → Ξ → ι → Prop) {W : Symbol 32 → κ → Prop} (t : θ ≤ 2 ^ 32) (w : ∀ r, Pr (W · r) * (2 ^ 32 : ℕ) ≤ θ) (p : ∀ ξ i, P ξ i → P' ξ i)
    (a : ∀ g ξ i, R g ξ i → P' ξ i) (c : ∀ ξ i, ¬ P ξ i → ∃ r, ∀ g, R g ξ i → W g r) : (avg fun g => avg fun ξ => ind (C ξ) * (cn (R g ξ) : ℕ)) * (2 ^ 32 : ℕ) ≤
      (2 ^ 32 - θ : ℕ) * (avg fun ξ => ind (C ξ) * (cn (P ξ) : ℕ)) + θ * avg fun ξ => ind (C ξ) * (cn (P' ξ) : ℕ) := by
  rw [avg_comm, ← avg_mul', ← avg_mul, ← avg_mul, ← avg_add]
  refine avg_le fun ξ => ?_
  rw [avg_mul, Rat.mul_assoc, avg_congr fun g => cn_eq _, avg_sum, Finset.sum_mul]
  refine Rat.le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun i => (2 ^ 32 - θ : ℕ) * ind (P ξ i) + θ * ind (P' ξ i)) fun i _ => ?_) (ind_nonneg _)) (le_of_eq (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, cn_eq, cn_eq]; keep; lin))
  by_cases q : P ξ i
  · rw [ind_pos q, ind_pos (p ξ i q), Rat.mul_one, Rat.mul_one, ← Rat.natCast_add, Nat.sub_add_cancel t]
    exact mul_le_of_le_one_left Rat.natCast_nonneg (Checks.pr1 _)
  rw [ind_neg q, Rat.mul_zero, Rat.zero_add]
  by_cases o : P' ξ i
  · obtain ⟨r, e⟩ := c ξ i q
    rw [ind_pos o, Rat.mul_one]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (avg_le fun g => ind_le (e g)) Rat.natCast_nonneg) (w r)
  · rw [avg_congr (g := fun _ => 0) fun g => ind_neg (mt (a g ξ i) o), avg_const, ind_neg o, Rat.zero_mul, Rat.mul_zero]
theorem ind_ex [Fintype ι] (p : ι → Prop) : ind (∃ i, p i) ≤ ∑ i, ind (p i) :=
  if q : ∃ i, p i then q.elim fun i e => Rat.le_trans (ind_le fun _ => e) (Finset.single_le_sum (fun _ _ => ind_nonneg _) (Finset.mem_univ i)) else (ind_neg q).symm ▸ Finset.sum_nonneg fun _ _ => ind_nonneg _
/-- At most `val p` wrong symbols precede 0 in a tie. -/
theorem wins (p : Symbol h) : (cn fun a => a ≠ 0 ∧ win a p) ≤ val p := by
  have := cast_card_le (fun a : {a // a ≠ 0 ∧ win a p} => (⟨_, a.2.2⟩ : Fin (val p))) fun a b e => Subtype.ext (by simpa only [add_add] using congrArg (· + p) (val_inj (congrArg (·.1) e)))
  rw [cast_card_subtype, Nat.card_fin, ← cn_eq] at this
  exact Rat.natCast_le_natCast.1 this
variable [Fintype Ω] [Nonempty Ω] {w : Ω → ℕ} {f : Symbol 32 → Symbol h → Symbol h}
theorem mass1 {σ : Fin G → Num h u → Symbol b} {E : BlockInput Ω G b l h → Prop} (o : x.Ok l w σ v d) : At w v d E * 2 ^ v.S ≤ x.f := Rat.le_trans (le_of_eq (Rat.one_mul _).symm) (Nat.one_mul x.f ▸ mass o 1 :)
/-- For a tie-breaking value in the first `j + 1` sixteenths of its range, Stein's method gives the
bound `slice` on the probability of the noise weight `d` and a rank of at least `ρ`. -/
theorem slice_ok {σ : Fin G → Num h 0 → Symbol b} {y z : Tri} (md : Mds σ) (t : Mult f) (ok : lo ≤ v.d0 ∧ v.d0 < d ∧ d < v.d1 ∧ v.d1 ≤ clip ∧ 0 < γ * Q ∧ 0 < h) (o : x.Ok l w σ v d)
    (hy : y.Ok l w σ v d d) (hz : z.Ok l w σ v d (d + 1)) {p : Symbol h} {j} (pj : val p ≤ (j + 1) * 2 ^ (h - 4)) :
    (avg fun g => Pr fun ζ : Cols Ω G b l => v.cl (wt l w ζ) = d ∧ ρ ≤ symbolRank (sc lo clip w σ f (ζ.1, ζ.2, p, g)) p 0) * 2 ^ v.S ≤ slice Q h v.S ρ γ x.f y z j := by
  have top : (avg fun g => Pr fun ζ : Cols Ω G b l => v.cl (wt l w ζ) = d ∧ ρ ≤ symbolRank (sc lo clip w σ f (ζ.1, ζ.2, p, g)) p 0) * 2 ^ v.S ≤ x.f :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (avg_le_const fun g => avg_le fun _ => ind_le And.left) (two0 _)) o.1
  simp only [slice, force_eq, Checks.mn_eq, Bool.cond_eq_ite, Nat.blt_eq]
  have t1 := Nat.min_le_left (2 ^ 32) ((j + 1) * 2 ^ (h - 4) * (2 ^ 32 / (2 ^ h - 1) + 1))
  let W (g : Symbol 32) (r : Num h 0) := ∃ a, (a ≠ 0 ∧ win a p) ∧ f g a = r.1
  have t2 (r) : Pr (W · r) * (2 ^ 32 : ℕ) ≤ (min (2 ^ 32) ((j + 1) * 2 ^ (h - 4) * (2 ^ 32 / (2 ^ h - 1) + 1)) : ℕ) := by
    rw [Nat.min_def]; split; exact mul_le_of_le_one_left Rat.natCast_nonneg (Checks.pr1 _)
    rw [Pr, avg_def, Rat.mul_assoc, ← ReedSolomon.Up.card_sy, Rat.inv_mul_cancel _ (Rat.ne_of_gt cast_card_pos), Rat.mul_one, Rat.natCast_mul]
    refine Rat.le_trans (Finset.sum_le_sum fun g _ => ind_ex _) (Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (Nat.le_trans (wins p) pj)) Rat.natCast_nonneg))
    rw [Finset.sum_comm, cn_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Fintype.sum_congr _ _ fun g => ind_and _ (f g a = r.1), ← Finset.mul_sum, ← cn_eq]
    by_cases q : a ≠ 0 ∧ win a p
    · exact mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (t.even a _ q.1)) (ind_nonneg _)
    · rw [ind_neg q, Rat.zero_mul, Rat.zero_mul]
  have t3 (g) : cn (W g) * 2 ^ 32 ≤ min (2 ^ 32) ((j + 1) * 2 ^ (h - 4) * (2 ^ 32 / (2 ^ h - 1) + 1)) * 2 ^ h := by
    have a : cn (W g) ≤ val p := Nat.le_trans (Rat.natCast_le_natCast.1 (by
      rw [cn_eq, cn_eq]
      refine Rat.le_trans (Finset.sum_le_sum fun r _ => ind_ex _) (Rat.le_trans (le_of_eq (Finset.sum_comm)) (Finset.sum_le_sum fun a _ => ?_))
      rw [Fintype.sum_eq_single (f g a, 0) fun r q => ind_neg fun e => q (Prod.ext e.2.symm (funext nofun))]
      exact ind_le And.left)) (wins p)
    rw [Nat.min_def]; split
    · exact Nat.mul_comm .. ▸ Nat.mul_le_mul_left _ (Nat.le_trans a (Nat.le_of_lt (Scheme.num_lt ..)))
    · rw [Nat.mul_assoc]
      refine Nat.mul_le_mul (Nat.le_trans a pj) (Nat.le_trans (Nat.le_of_lt (Nat.lt_mul_div_succ _ (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (n := h) (by omega))))) ?_)
      exact Nat.mul_comm .. ▸ Nat.mul_le_mul_left _ (Nat.sub_le ..)
  generalize min (2 ^ 32) _ = θ at t1 t2 t3 ⊢
  have hm (g) : (∑ r, be l G (d + bit (W g r))) * Q ≤ (mx θ y.n z.n * Q / 2 ^ v.S + 1 : ℕ) := div_up _ (Nat.two_pow_pos _) (by
    rw [Rat.mul_assoc, Rat.mul_comm Q, ← Rat.mul_assoc, cast2, Rat.natCast_mul]
    refine Rat.mul_le_mul_of_nonneg_right (mx_ok ?_ hy.1 hz.1) Rat.natCast_nonneg
    have u : be l G d ≤ be l G (d + 1) := I_le (fun _ => div_nn ..) _ fun _ _ => ind_le Nat.lt_succ_of_lt
    have := mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (t3 g))
      (show 0 ≤ be l G (d + 1) - be l G d by linarith only [u])
    rw [Fintype.sum_congr _ (fun r => be l G d + ind (W g r) * (be l G (d + 1) - be l G d)) fun r => by unfold bit ind; split <;> (try rw [Nat.add_zero]) <;> keep <;> lin,
      Finset.sum_add_distrib, sum_const_eq_mul_card, ← Finset.sum_mul, ← cn_eq, cast_card_prod, ReedSolomon.Up.card_sy, ReedSolomon.Up.card_sy, Nat.cast_sub t1, show ((2 ^ 0 : ℕ) : ℚ) = 1 from rfl]
    rw [Rat.natCast_mul, Rat.natCast_mul] at this
    generalize ((2 ^ 32 : ℕ) : ℚ) = a at this ⊢; generalize ((2 ^ h : ℕ) : ℚ) = c at this ⊢; keep this; lin)
  generalize mx θ y.n z.n * Q / 2 ^ v.S + 1 = m at hm ⊢
  split; rotate_left; exact top
  rw [Nat.min_def]; split; exact top
  rw [show climb Q γ m 1 0 0 = ph Q γ m 1 from climb_eq 1 0, show climb Q γ m ρ 0 0 = ph Q γ m ρ from (climb_eq ρ 0).trans (by rw [Nat.zero_add])]
  refine div_up _ (by omega) ?_
  have up {g ζ r} (q : Near l w σ ζ (d + bit (W g r)) r) : Near l w σ ζ (d + 1) r ∧ (¬ Near l w σ ζ d r → W g r) := by
    unfold bit at q; split at q; exact ⟨q, fun _ => ‹_›⟩; exact ⟨⟨q.1, Nat.lt_succ_of_lt q.2⟩, (absurd q ·)⟩
  have k := avg_le fun g => Rat.le_trans (mul_le_mul_of_nonneg_left (avg_le fun ζ => ind_le (p := v.cl (wt l w ζ) = d ∧ ρ ≤ symbolRank (sc lo clip w σ f (ζ.1, ζ.2, p, g)) p 0) fun q => ⟨q.1, by
      obtain ⟨e, i, n⟩ := best (lo := lo) (clip := clip) (w := w) (σ := σ) t (ζ.1, ζ.2, p, g)
      have c : _ ≤ max lo (min clip (wt l w ζ)) := self md t (ζ.1, ζ.2, p, g)
      refine Nat.le_trans q.2 (Nat.le_trans (hits (d := d) (by have := q.1; unfold Win.cl at this; omega) p) (cn_inj e i fun a s => ?_))
      unfold bit; split; exact (n a).2 _ (by omega) s.1
      exact (n a).2 _ (by omega) (byContradiction fun u => ‹¬ W g _› ⟨a, ⟨s.1.1, s.2 u⟩, (n a).1.symm⟩)⟩) Rat.natCast_nonneg)
    (stein (γ := γ) (fun ζ : Cols Ω G b l => v.cl (wt l w ζ) = d) (fun ζ r => Near l w σ ζ (d + bit (W g r)) r) (Free σ) (Link σ) _ (fun _ => be_nn _) (hm g) (Nat.le_of_lt ‹_›)
      (fun r _ q => (Classical.not_forall.1 q).imp fun _ e => .inl (Classical.not_not.1 e)) fun r q ψ => Rat.le_trans (avg_le fun ζ => Rat.mul_le_mul_of_nonneg_right (ind_le And.right)
        (Rat.mul_nonneg (ind_nonneg _) Rat.natCast_nonneg)) (le_of_eq (free q (fun i n => ind (v.cl i = d) * ψ n) fun s n => s.1 ≠ 0 ∧ n < d + bit (W g s))))
  rw [avg_mul, avg_mul, avg_add, avg_add, avg_mul, avg_mul, avg_mul, avg_const] at k
  have k1 := mx_ok (blend _ (fun g ζ r => ¬ Free σ r ∧ Near l w σ ζ (d + bit (W g r)) r) t1 t2 (fun _ _ q => ⟨q.1, q.2.1, Nat.lt_succ_of_lt q.2.2⟩) (fun _ _ _ q => ⟨q.1, (up q.2).1⟩)
    fun _ r n => ⟨r, fun _ q => (up q.2).2 fun u => n ⟨q.1, u⟩⟩) hy.2.1 hz.2.1
  have e (y) : (avg fun ζ => ind (v.cl (wt l w ζ) = d) * _) = mL l w σ d y y := avg_congr fun _ => congrArg (· * _) (ind_congr (by unfold Win.cl; omega))
  have k2 := mx_ok (blend _ (fun g ζ (i : _ × _) => (i.1 ≠ i.2 ∧ Link σ i.1 i.2) ∧ Near l w σ ζ (d + bit (W g i.1)) i.1 ∧ Near l w σ ζ (d + bit (W g i.2)) i.2) t1 t2
    (fun _ _ q => ⟨q.1, ⟨q.2.1.1, Nat.lt_succ_of_lt q.2.1.2⟩, q.2.2.1, Nat.lt_succ_of_lt q.2.2.2⟩) (fun _ _ _ q => ⟨q.1, (up q.2.1).1, (up q.2.2).1⟩) fun ζ i n =>
      if o : Near l w σ ζ d i.1 then ⟨i.2, fun _ q => (up q.2.2).2 fun u => n ⟨q.1, o, u⟩⟩ else ⟨i.1, fun _ q => (up q.2.1).2 o⟩) (e d ▸ hy.2.2 :) (e _ ▸ hz.2.2 :)
  rw [Rat.mul_comm, ← Rat.mul_assoc, Rat.natCast_mul Q, Rat.natCast_add (γ * x.f), Rat.natCast_add (_ * mx ..), Rat.natCast_mul γ x.f, Rat.natCast_mul _ (mx ..), Rat.natCast_mul _ (mx ..)]
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right k (two0 _)) ?_
  rw [Rat.mul_assoc, Rat.add_mul, Rat.add_mul, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left o.1 Rat.natCast_nonneg) (add_le_add (mul_le_mul_of_nonneg_left k1 Rat.natCast_nonneg) (mul_le_mul_of_nonneg_left k2 Rat.natCast_nonneg))) Rat.natCast_nonneg
/-- **The sharper bound on the rank** for the second polynomial is the mean of the sixteen slices. -/
theorem tail_ok {σ : Fin G → Num h 0 → Symbol b} {t0 t1 Γ e} (md : Mds σ) (t : Mult f) (a : Tris l w σ v t0 t1 v.d0 e) (ok : lo ≤ v.d0 ∧ v.d1 ≤ clip) (c d x) (o : Line.Ok l w σ v d x) :
    At w v d (fun ξ : BlockInput Ω G b l h => 2 ^ c ≤ symbolRank (sc lo clip w σ f ξ) ξ.2.2.1 0) * 2 ^ v.S ≤ tail h v t0 t1 Γ e c d x := by
  simp only [tail, force_eq, Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  split; rotate_left
  · exact mass1 o
  rename_i q
  have a := a d (by omega) (by omega) (by omega)
  refine div_up _ (by decide) ?_
  rw [ns_eq, At, Pr, ← avg_inv (fun y : Symbol h × Symbol 32 × Cols Ω G b l => (y.2.2.1, y.2.2.2, y.1, y.2.1)) (fun y => (y.2.2.1, y.2.2.2, y.1, y.2.1)) (fun _ => rfl) fun _ => rfl, avg_prod, ← avg_mul']
  refine padMean (by omega) _ _ (fun _ => Rat.natCast_nonneg) fun p j _ pj => ?_
  rw [avg_prod]
  refine slice_ok md t ⟨ok.1, by omega, by omega, ok.2, Nat.mul_pos (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (by decide), by omega⟩ o a.1 a.2 (Nat.le_of_mul_le_mul_right (c := 2 ^ 4) ?_ (by decide))
  rwa [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
/-- If the check `cert1E` passes on valid lines, the certificate's numbers bound the rank and the
reliability in one block, for each of its cutoffs. -/
theorem facts {L : Level} {N ms τ X} {σ : Fin G → Num L.h u → Symbol b} {f} (md : Mds σ) (t : Mult f) (a : Lines l w σ v v.d0 X) (c : cert1E L N ms v τ X = true)
    (hτ : L.lo ≤ v.d0 ∧ v.d1 ≤ L.clip → ∀ c d x, Line.Ok l w σ v d x → At w v d (fun ξ : BlockInput Ω G b l L.h => 2 ^ c ≤ symbolRank (sc L.lo L.clip w σ f ξ) ξ.2.2.1 0) * 2 ^ v.S ≤ τ c d x) (hm : m ∈ ms) :
    Facts (fun ξ : BlockInput Ω G b l L.h => symbolRank (sc L.lo L.clip w σ f ξ) ξ.2.2.1 0) (fun ξ => reliability L.theta (sc L.lo L.clip w σ f ξ)) m (N m) := by
  simp only [cert1E, force_eq, Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨h0, b0, o1, o2, o3, o4⟩, c0⟩, c1⟩, c2⟩ := c
  obtain ⟨m0, c0⟩ := (Bool.and_eq_true _ _).mp (Checks.all_ok _ c0 m hm)
  have m0 := Nat.le_of_ble_eq_true m0
  have S0 : 0 < 2 ^ (N m).s := Nat.two_pow_pos _
  refine ⟨fun n l1 l2 => ?_, fun i hk => ?_⟩
  · obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
    have p := Nat.two_pow_pos c
    obtain ⟨z, q, ov⟩ := acc_ok (E := fun j ξ => 2 ^ c - 1 + 1 ≤ symbolRank (sc L.lo L.clip w σ f ξ) ξ.2.2.1 0 ∧ (j ≤ L.theta → L.theta - j < reliability L.theta (sc L.lo L.clip w σ f ξ))) (B := v.B) (R := (· < L.theta + 2))
      (c := 2 * (2 ^ c - 1 + 1) * (2 ^ c - 1 + (1 - c))) o4 (fun d x o => by
      have y := place_ok (k := ⟨v.B, 1, L.theta + 1, 0, 0⟩) (r := 2 ^ c - 1) (ρ := 2 ^ c - 1 + (1 - c)) md t rfl b0 (Nat.one_mul _) ⟨o1, o2, o3⟩ o
      rw [placeE, force_eq]
      cases Nat.blt _ _
      · exact y
      exact .pick (k := ⟨v.B, 1, L.theta + 1, 0, 0⟩) (y.imp fun _ y => ⟨y.1, fun i r => y.2 i r.1⟩) (.flat b0 fun i r => ⟨(Nat.one_mul _).symm ▸ r,
        scale (avg_le fun _ => ind_le fun z => ⟨z.1, Nat.le_trans (by omega) z.2.1⟩) (hτ ⟨o1, o3⟩ c d x o)⟩)) a (Checks.upto_ok _ c1 c (by omega))
    rw [Bool.and_eq_true] at q
    have q := And.intro q.1 (Checks.all_ok _ q.2 m hm)
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, show ¬ m.blt c = true by rw [Nat.blt_eq]; omega, Bool.false_eq_true, false_or, ← and_assoc] at q
    generalize N m = N at *
    have A0 : 0 < 2 * (2 ^ c - 1 + 1) * (2 ^ c - 1 + (1 - c)) * 2 ^ v.S := Nat.mul_pos (Nat.mul_pos (by omega) (by have := @Nat.lt_two_pow_self c; omega)) (Nat.two_pow_pos _)
    have ln {i} (z : c + 1 ≤ Nat.size i) : 2 ^ c - 1 + 1 ≤ i := by have := Nat.lt_size.1 z; omega
    refine ⟨Rat.le_trans (avg_le fun _ => ind_le fun z => by exact ⟨ln z, by omega⟩) (Checks.fin A0 S0 (ov.dig q.1.1 (Nat.lt_succ_self _)) q.1.2), fun i hk => ?_⟩
    obtain ⟨g, mp, ep⟩ := Checks.mem hk
    have g0 := Nat.le_of_ble_eq_true (Checks.all_ok _ c0 g mp)
    rw [Nums.cut, Nums.w, Nums.t, ep, Nat.add_sub_cancel]
    refine Rat.le_trans (avg_le fun _ => ind_le fun z => by exact ⟨ln z.1, fun _ => by rw [Nat.sub_sub_self g0]; exact z.2⟩) (Rat.le_trans (Checks.fin (T := g.2.1 * N.T.getD c 0) A0 (Nat.mul_pos S0 S0)
      (ov.dig (i := L.theta - g.1) q.1.1 (show _ < _ by omega)) (Nat.le_trans (Nat.le_of_ble_eq_true (Checks.all_ok _ q.2 g mp)) (Nat.le_of_eq (Nat.mul_assoc ..).symm))) (le_of_eq (by simp only [Rat.natCast_mul, Rat.div_def, Rat.inv_mul_rev]; keep; lin)))
  · obtain ⟨z, q, ov⟩ := acc_ok (E := fun i ξ => reliability L.theta (sc L.lo L.clip w σ f ξ) ≤ i) (R := (· ≤ L.theta)) o4 (fun d x o => side_ok (k := ⟨v.B, 1, L.theta + 1, 0, 0⟩) rfl b0 o2 o (fun i z => show i < 1 * (L.theta + 1 + 1) by omega) fun i ζ y c => by
      rw [show ((1 : ℕ) : ℚ) = 1 from rfl, Rat.mul_one, Rat.one_mul]
      refine avg_le_const fun g => Rat.le_trans (once fun p => weak h0 ?_ (by omega)) (near_le (lo := L.lo) (clip := L.clip) t g (by omega))
      have : _ ≤ max L.lo (min L.clip (wt l w ζ)) := self md t (ζ.1, ζ.2, p, g)
      unfold Win.cl at c; omega) a c2
    obtain ⟨g, mp, ep⟩ := Checks.mem hk
    rw [Bool.and_eq_true] at q
    rw [Nums.cut, Nums.v, ep, ep]
    exact Rat.le_trans (avg_le fun _ => ind_le And.right) (Checks.fin (Nat.mul_pos Nat.one_pos (Nat.two_pow_pos _)) S0 (ov.dig q.1 (Nat.le_of_ble_eq_true (Checks.all_ok _ c0 g mp)))
      ((Nat.one_mul _).symm ▸ Nat.le_of_ble_eq_true (Checks.all_ok _ (Checks.all_ok _ q.2 m hm) g mp)))
omit [Fintype Ω] [Nonempty Ω]
variable {L : Level} {N : ℕ → Nums} {ms : List ℕ}
/-- The bounds for one block of the first polynomial, where Stein's method is not used. -/
theorem oneU {As run} (fd : Feeds G b L.h u l s As v run) (c : run (cert1E L N ms v fun _ _ x => x.f) = true) (m) (hm : m ∈ ms) : One {L with most := m} G b l u s As (N m) := fun Ω _ _ w σ _ sp md t =>
  let ⟨_, c, a⟩ := fd _ c; facts (L := L) md t (a Ω w σ sp md) c (fun _ _ _ _ => mass1) hm
/-- The bounds for one block of the second polynomial, with second moments and Stein's method. -/
theorem oneL {z o Γ} (c : linesE G b L.h l s z v o (fun X e => cert1E L N ms v (tail L.h v o.t0 o.t1 Γ e) X) = true) (m) (hm : m ∈ ms) : One {L with most := m} G b l 0 s (pts 0 z) (N m) := fun Ω _ _ w σ _ sp md t =>
  let ⟨_, _, c, a⟩ := feedsE c; facts (L := L) md t (a Ω w σ sp md).1 c (tail_ok md t (a Ω w σ sp md).2) hm
end ShannonKEM.Slots.InnerBlock
