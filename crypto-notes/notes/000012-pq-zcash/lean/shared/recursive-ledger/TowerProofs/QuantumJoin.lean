import RegisteredClaims.CompressedRunEquivalence
import TowerProofs.TreeAssembly
/-! Quantum join at function level: the bad database event is stable, so the compressed-oracle mass bound bounds its mass. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs
open HashProofs.CompressedOracleModel
variable {In Out H : Type} [Fintype In] [Fintype Out] [Nonempty Out] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- the set-up log and the measured database -/
noncomputable def db (D0 : Finset (In × Out)) (D : In → Option Out) : Finset (In × Out) := D0 ∪ univ.filter fun e => D e.1 = some e.2
theorem db_update (D0) {D : In → Option Out} {x} (h : D x = none) (y) : db D0 (update D x (some y)) = insert (x, y) (db D0 D) := by
  ext ⟨a, b⟩; by_cases e : a = x
  · subst e; simp [db, h, or_comm, eq_comm]
  · simp [db, e]
theorem db_card (D0) (D : In → Option Out) : #(db D0 D) ≤ #D0 + size D :=
  (card_union_le _ _).trans (Nat.add_le_add_left (card_le_card_of_injOn (·.1) (fun e m => by simp_all) fun a m b n e =>
    Prod.ext e (Option.some.inj ((mf.mp m).2.symm.trans ((show a.1 = b.1 from e) ▸ (mf.mp n).2)))) _)
variable {σ : Sig In Out} {Bad : Log In Out → In × Out → Prop} {p ε : ℝ} {w w0 T : ℕ} {D0 : Finset (In × Out)}
theorem rb_instab (W : σ.Wt p w w0) (e0 : 0 ≤ ε) (hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ ε * Fintype.card Out) :
    Instab (fun D => σ.Rb Bad (db D0 D)) T (ε + (w0 + w * (#D0 + T)) * p) := by
  intro D x h s
  have := W.p0
  have l : (#(σ.L1 (db D0 D) x) : ℝ) ≤ w0 + w * (#D0 + T) := by
    exact_mod_cast (Sig.L1_card W.hw W.h0 _ x).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ((db_card D0 D).trans (by omega))) _)
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos), flips]
  simp only [db_update D0 h, show update D x none = D from h ▸ update_eq_self x D]
  by_cases r : σ.Rb Bad (db D0 D)
  · exact (Fmt.card_mono fun y n => by simpa [r] using n).trans ((Sig.flip_out W.hp r x).trans (by gcongr; exact le_add_of_nonneg_of_le e0 (by gcongr)))
  · exact (Fmt.card_mono fun y n => by simpa [r] using n).trans ((Sig.flip_in W.hp hB r x).trans (by gcongr))
theorem mass_mono {P P' : (In → Option Out) → Prop} (h : ∀ D, P D → P' D) (Ψ : HashProofs.CompressedOracleModel.St In Out H) : mass P Ψ ≤ mass P' Ψ :=
  sum_le_sum_of_subset_of_nonneg (fun D m => mf.mpr ((mf.mp m).imp_right (h D))) fun _ _ _ => by positivity
/-- q quantum queries and s sampled entries after the set-up log: no factor for proofs, formats, ranks or rounds -/
theorem rb_quantum (W : σ.Wt p w w0) (e0 : 0 ≤ ε) (hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ ε * Fintype.card Out) (h0 : ¬ σ.Rb Bad D0)
    {q s} {Ψ : HashProofs.CompressedOracleModel.St In Out H} (r : HashProofs.CompressedOracleModel.Reach q s Ψ) (hT : q + s ≤ T) : let I := ε + (w0 + w * (#D0 + T)) * p
    mass (fun D => σ.Rb Bad (db D0 D)) Ψ ≤ (q * √(8 * I) + s * √I) ^ 2 ∧ mass (fun D => σ.Rb Bad (db D0 D)) Ψ ≤ 8 * T ^ 2 * I :=
  have := W.p0
  ⟨instability_bound_amp _ (by simpa [db] using h0) (by positivity) (rb_instab W e0 hB) r hT, instability_bound _ (by simpa [db] using h0) (by positivity) (rb_instab W e0 hB) r hT⟩
section two
variable {In' Out' : Type} [Fintype In'] [Fintype Out'] [Nonempty Out'] {P : (In → Option Out) → Prop} {P' : (In' → Option Out') → Prop} {I : ℝ}
/-- Two functions as one: inputs side by side, each answer padded by a value of the other range. A query touches one of them, so the instabilities do not add. -/
theorem instab_two (h : Instab P T I) (h' : Instab P' T I) :
    Instab (fun D : In ⊕ In' → Option (Out × Out') => P (fun x => (D (.inl x)).map (·.1)) ∨ P' fun x => (D (.inr x)).map (·.2)) T I := by
  have sz : ∀ {A B : Type} [Fintype A] (e : A → In ⊕ In') (f : Out × Out' → B) (D : In ⊕ In' → Option (Out × Out')), Injective e → size (fun x => (D (e x)).map f) ≤ size D := fun e f D i =>
    card_le_card_of_injOn e (fun a m => by simpa using m) i.injOn
  have N : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos
  have N' : (0 : ℝ) < Fintype.card Out' := by exact_mod_cast Fintype.card_pos
  rintro D (x | x) n s
  · refine le_trans ?_ (h _ x (by simp [n]) ((sz _ Prod.fst D Sum.inl_injective).trans_lt s))
    have u : ∀ c, (fun a => (update D (.inl x) c (.inl a)).map Prod.fst) = update (fun a => (D (.inl a)).map Prod.fst) x (c.map Prod.fst) := fun c => funext fun a => by
      by_cases e : a = x <;> simp [e]
    rw [← mul_div_mul_right _ (Fintype.card Out : ℝ) N'.ne', Fintype.card_prod, Nat.cast_mul, ← Nat.cast_mul (flips _), flips, flips, ← card_univ (α := Out'), ← card_product]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun y m => ?_)) (mul_pos N N').le
    rw [mem_product, mf]; rw [mf] at m; refine ⟨⟨mem_univ _, fun k => m.2 ?_⟩, mem_univ _⟩
    simp only [u, update_of_ne Sum.inr_ne_inl]; exact or_congr_left k
  · refine le_trans ?_ (h' _ x (by simp [n]) ((sz _ Prod.snd D Sum.inr_injective).trans_lt s))
    have u : ∀ c, (fun a => (update D (.inr x) c (.inr a)).map Prod.snd) = update (fun a => (D (.inr a)).map Prod.snd) x (c.map Prod.snd) := fun c => funext fun a => by
      by_cases e : a = x <;> simp [e]
    rw [← mul_div_mul_left _ (Fintype.card Out' : ℝ) N.ne', Fintype.card_prod, Nat.cast_mul, ← Nat.cast_mul _ (flips _), flips, flips, ← card_univ (α := Out), ← card_product]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun y m => ?_)) (mul_pos N N').le
    rw [mem_product, mf]; rw [mf] at m; refine ⟨mem_univ _, mem_univ _, fun k => m.2 ?_⟩
    simp only [u, update_of_ne Sum.inl_ne_inr]; exact or_congr_right k
omit [Nonempty Out] in
theorem instab_le {I'} (h : Instab P T I) (l : I ≤ I') : Instab P T I' := fun D x a b => (h D x a b).trans l
end two
section bridge
variable {z : In} {y : Out}
def SupQ (z : In) (y : Out) (f : (In → Option Out) → H) : Prop := ∀ D, D z ≠ some y → f D = 0
theorem SupQ.strip {u} (n : u ≠ z) {f : (In → Option Out) → H} (h : SupQ z y (Cz u f)) : SupQ z y f := fun D a => by
  rw [← Cz_Cz u f, Cz, show (fun c => Cz u f (update D u c)) = fun _ => 0 from funext fun c => h _ (by rwa [update_of_ne n.symm])]; simp [Cop, m]
theorem SupQ.call : ∀ (l : List In) {f : (In → Option Out) → H}, l.Nodup → SupQ z y (Call l f) → if z ∈ l then SupQ z y (Cz z f) else SupQ z y f
  | [], _, _, h => h
  | u :: l, f, n, h => by
    rw [List.nodup_cons] at n
    by_cases e : u = z
    · rw [e] at n h ⊢; rw [if_pos (.head _)]
      simpa [n.1] using SupQ.call l n.2 ((Call_notMem l z n.1 0 f).1 ▸ h : SupQ z y (Call l (Cz z f)))
    · simpa [Ne.symm e] using SupQ.call l n.2 (SupQ.strip e h)
theorem SupQ.mass {f : (In → Option Out) → H} (h : SupQ z y (Cz z f)) : ∑ D with D z ≠ some y, ‖f D‖ ^ 2 ≤ 2 / Fintype.card Out * ∑ D, ‖f D‖ ^ 2 := by
  rw [← Call_norm [z] f, sum_filter, sum_blocks z, sum_blocks z fun D => ‖Call [z] f D‖ ^ 2, mul_sum]
  refine sum_le_sum fun D _ => ?_
  have a : m (fun c => Cz z f (update D z c)) = v Out (some y) • Cz z f (update D z (some y)) := sum_eq_single _ (fun c _ n => by beta_reduce; rw [h _ (by simpa using n), smul_zero]) (by simp)
  calc _ ≤ ∑ c, v Out c ^ 2 * (v Out (some y) ^ 2 * ‖Cz z f (update D z (some y))‖ ^ 2) := sum_le_sum fun c _ => by
        split_ifs with n
        · conv_lhs => rw [← Cz_Cz z f, Cz]
          simp only [Cop, update_idem, update_self, a, h _ n, zero_sub, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, le_refl]
        · positivity
    _ ≤ _ := by
      rw [← sum_mul, v_sq, v_some_sq, ← mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun c => ‖Cz z f (update D z c)‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)) (by positivity)
/-- From outputs to the database. q = adversary and validator (T = q.length steps); M o = the accepting outcome o, which occurs only if the oracle holds the k pairs L o (the validator has read them).
The joint law of outcome and measured database (its marginal on o is the real one: view_eq) gives mass at most 8T²I + 2k/N to pairs (o, D) that are not Good. -/
theorem qbridge {O : Type} [Fintype O] {P : (In → Option Out) → Prop} {I : ℝ} (hP : ¬ P fun _ => none) (I0 : 0 ≤ I) (φ : In → H) (h0 : ∑ x, ‖φ x‖ ^ 2 ≤ 1) (q : List (Step In Out H))
    (hI : Instab P q.length I) (hA : ∀ s ∈ q, ∀ φ, ∑ x, ‖s.A φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2) (hU : ∀ s ∈ q, ∀ x c h, ‖s.U x c h‖ ≤ ‖h‖)
    (M : O → (In → H) →ₗ[ℝ] (In → H)) (hM : ∀ φ, ∑ o, ∑ x, ‖M o φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2) (L : O → Finset (In × Out)) {k : ℕ} (hk : ∀ o, #(L o) ≤ k)
    (rd : ∀ o D, ∀ e ∈ L o, D e.1 ≠ some e.2 → M o (runT D φ q) = 0) {Good : O → (In → Option Out) → Prop} (g : ∀ o D, (∀ e ∈ L o, D e.1 = some e.2) → ¬ P D → Good o D) :
    ∑ o, ∑ D with ¬ Good o D, ∑ x, ‖M o (runC φ q D) x‖ ^ 2 ≤ 8 * q.length ^ 2 * I + 2 * k / Fintype.card Out := by
  have tot : ∀ Q : (In → Option Out) → Prop, ∑ o, ∑ D with Q D, ∑ x, ‖M o (runC φ q D) x‖ ^ 2 ≤ mass Q (runC φ q) := fun Q => by
    rw [sum_comm]; exact sum_le_sum fun D _ => hM _
  have one : ∀ o, ∀ e ∈ L o, ∑ D with D e.1 ≠ some e.2, ∑ x, ‖M o (runC φ q D) x‖ ^ 2 ≤ 2 / Fintype.card Out * ∑ D, ∑ x, ‖M o (runC φ q D) x‖ ^ 2 := fun o e i => by
    rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun D x => ‖M o (runC φ q D) x‖ ^ 2), mul_sum]
    refine sum_le_sum fun x _ => SupQ.mass (by
      refine (if_pos (mem_toList.mpr (mem_univ _))).mp (SupQ.call univ.toList (nodup_toList _) fun D n => ?_)
      rw [Call_adv]; simp only [Call_runC]
      exact (congrFun (map_smul (M o) _ (runT D φ q)) x).trans (by simp [rd o D e i n]))
  have all := (tot fun _ => True).trans (reach_runC φ h0 q hA hU).inv.1
  simp only [filter_true] at all
  refine le_trans (sum_le_sum fun o _ => (?_ : _ ≤ ∑ D with P D, ∑ x, ‖M o (runC φ q D) x‖ ^ 2 + 2 * k / Fintype.card Out * ∑ D, ∑ x, ‖M o (runC φ q D) x‖ ^ 2)) ?_
  · refine le_trans ?_ (add_le_add_right ((sum_le_card_nsmul _ _ _ (one o)).trans (by
      rw [nsmul_eq_mul, ← mul_assoc, mul_div_assoc', mul_comm _ 2]; gcongr; exact hk o)) _)
    simp only [sum_filter]
    rw [sum_comm (s := L o), ← sum_add_distrib]
    refine sum_le_sum fun D _ => ?_
    split_ifs with a b b
    · positivity
    · positivity
    · exact le_add_of_nonneg_right (by positivity)
    · obtain ⟨e, i, n⟩ : ∃ e ∈ L o, D e.1 ≠ some e.2 := by by_contra c; push Not at c; exact a (g o D c b)
      rw [zero_add]; exact le_trans (le_of_eq (if_pos n).symm) (single_le_sum (f := fun e : In × Out => if D e.1 ≠ some e.2 then _ else 0) (fun _ _ => by positivity) i)
  · rw [sum_add_distrib, ← mul_sum]
    exact add_le_add ((tot P).trans (instability_bound_prog P hP I0 φ h0 q hI hA hU)) (mul_le_of_le_one_right (by positivity) all)
/-- outcomes that are Good for no database (an accepted insolvent chain, say) have that probability in the real run against a random function -/
theorem qbridge_real {O : Type} [Fintype O] (φ : In → H) (q : List (Step In Out H)) (M : O → (In → H) →ₗ[ℝ] (In → H)) {Good : O → (In → Option Out) → Prop} (S : Finset O) (n : ∀ o ∈ S, ∀ D, ¬ Good o D) :
    ∑ o ∈ S, ∑ x, (∑ h : In → Out, ‖M o (runT (fun z => some (h z)) φ q) x‖ ^ 2) / Fintype.card (In → Out) ≤ ∑ o, ∑ D with ¬ Good o D, ∑ x, ‖M o (runC φ q D) x‖ ^ 2 :=
  le_trans (sum_le_sum fun o i => by rw [filter_true_of_mem fun D _ => n o i D, sum_comm]; exact sum_le_sum fun x _ => by convert (view_eq φ q (M o) x).ge)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
end bridge
end TowerProofs
