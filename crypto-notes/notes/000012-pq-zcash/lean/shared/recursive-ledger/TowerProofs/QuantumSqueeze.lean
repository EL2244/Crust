import TowerProofs.QuantumJoin
import TowerProofs.PlainOracleStep
/-! The layout against quantum parties: squeezes on the new state. The squeeze function F is drawn first and given to all; a cell's second part is read from F. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs
open HashProofs.CompressedOracleModel
section
variable {In Out : Type} [Fintype In] [Fintype Out] [Nonempty Out] {σ : Sig In Out} (D0 : Finset (In × Out)) (ok : In → Prop) (f : In → Out → Out)
/-- the set-up log and the database on the inputs ok, each cell completed by f -/
noncomputable def dbF (D : In → Option Out) : Finset (In × Out) := db D0 fun x => if ok x then (D x).map (f x) else none
variable {D0 ok f}
theorem dbF_update {D : In → Option Out} {x} (h : D x = none) (y) : dbF D0 ok f (update D x (some y)) = if ok x then insert (x, f x y) (dbF D0 ok f D) else dbF D0 ok f D := by
  unfold dbF; split_ifs with o
  · rw [← db_update D0 (by simp [h])]; congr; funext a; by_cases e : a = x <;> simp [e, o]
  · congr; funext a; by_cases e : a = x <;> simp [e, o]
variable (σ) in
/-- an event that, off the digests L, a new entry n keeps, and enters only through Nw -/
structure Evt (R : Finset (In × Out) → Prop) (Nw : Finset (In × Out) → In × Out → Prop) (L : Finset (In × Out) → In → Finset σ.Dg) (w w0 : ℕ) : Prop where
  card : ∀ D x, #(L D x) ≤ w0 + w * #D
  into : ∀ D n, σ.dg n ∉ L D n.1 → R (insert n D) → R D ∨ Nw D n
  keep : ∀ D n, σ.dg n ∉ L D n.1 → R D → R (insert n D)
theorem Evt.rb {p w w0} (W : σ.Wt p w w0) (Bad) : Evt σ (σ.Rb Bad) (fun D n => Bad (σ.Reach (· ∈ D) (σ.W n.1)) n) σ.L1 w w0 :=
  ⟨Sig.L1_card W.hw W.h0, fun _ _ g => (Sig.flip g).mp, fun _ _ g r => (Sig.flip g).mpr (.inl r)⟩
theorem Evt.instab {R Nw L p ε w w0 v v0 T} (E : Evt σ R Nw L w w0) (W : σ.Wt p v v0) (e0 : 0 ≤ ε) (hf : ∀ x y, σ.dg (x, f x y) = σ.dg (x, y))
    (hB : ∀ D x, (#{y | Nw D (x, f x y)} : ℝ) ≤ ε * Fintype.card Out) : Instab (fun D => R (dbF D0 ok f D)) T (ε + (w0 + w * (#D0 + T)) * p) := by
  intro D x h s
  have := W.p0
  have z : size (fun x => if ok x then (D x).map (f x) else none) ≤ size D := card_le_card fun a m => by by_cases o : ok a <;> simp_all
  have l : (#(L (dbF D0 ok f D) x) : ℝ) ≤ w0 + w * (#D0 + T) := by
    exact_mod_cast (E.card _ x).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ((db_card D0 _).trans (Nat.add_le_add_left (z.trans s.le) _))) _)
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos), flips]
  simp only [dbF_update h, show update D x none = D from h ▸ update_eq_self x D]
  split_ifs with o
  · rw [add_mul]
    refine le_trans ?_ (add_le_add (hB (dbF D0 ok f D) x) ((Sig.hit_card W.hp x (L (dbF D0 ok f D) x)).trans (by gcongr)))
    rw [← Nat.cast_add]
    refine Nat.cast_le.mpr ((card_le_card fun y m => ?_).trans (card_union_le _ _))
    rw [mf] at m
    refine mem_union.mpr (or_iff_not_imp_right.mpr fun n => mf.mpr ⟨mem_univ _, by_contra fun b => m.2 ?_⟩)
    have g : σ.dg (x, f x y) ∉ L (dbF D0 ok f D) x := fun k => n (mf.mpr ⟨mem_univ _, hf x y ▸ k⟩)
    exact ⟨fun r => (E.into _ _ g r).resolve_right b, E.keep _ _ g⟩
  · simp; positivity
end
/-- Chernoff: a sum of [0,1]-valued terms that read distinct places of a uniform function -/
theorem chernoff {A C : Type} [Fintype A] [Fintype C] [Nonempty C] (X : A → C → ℝ) (h0 : ∀ a c, 0 ≤ X a c) (h1 : ∀ a c, X a c ≤ 1) {μ δ : ℝ} (hμ : ∑ a, ∑ c, X a c ≤ μ * Fintype.card C)
    (d0 : 0 ≤ δ) (d1 : δ ≤ 2) : (#{F : A → C | (1 + δ) * μ ≤ ∑ a, X a (F a)} : ℝ) ≤ Real.exp (-(δ ^ 2 * μ / 4)) * Fintype.card (A → C) := by
  have N : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have l : ∀ a c, Real.exp (δ / 2 * X a c) ≤ 1 + (δ / 2 + δ ^ 2 / 4) * X a c := fun a c => by
    have := h0 a c; have := h1 a c
    have k := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := δ / 2 * X a c) (by rw [abs_of_nonneg (by positivity)]; nlinarith))).2
    nlinarith [mul_nonneg (sq_nonneg δ) (mul_nonneg (h0 a c) (sub_nonneg.mpr (h1 a c)))]
  have m : ∑ F : A → C, Real.exp (δ / 2 * ∑ a, X a (F a)) ≤ Real.exp ((δ / 2 + δ ^ 2 / 4) * μ) * Fintype.card (A → C) := by
    simp only [mul_sum, Real.exp_sum]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun a c => Real.exp (δ / 2 * X a c)]
    calc _ ≤ ∏ a, Real.exp ((δ / 2 + δ ^ 2 / 4) * ((∑ c, X a c) / Fintype.card C)) * Fintype.card C := by
          gcongr with a
          refine (sum_le_sum fun c _ => l a c).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) N.le))
          rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]; field_simp; ring
      _ ≤ _ := by
          rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← sum_div, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
          gcongr; rwa [div_le_iff₀ N]
  rw [show -(δ ^ 2 * μ / 4) = (δ / 2 + δ ^ 2 / 4) * μ - δ / 2 * ((1 + δ) * μ) by ring, Real.exp_sub, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _), ← nsmul_eq_mul]
  exact (card_nsmul_le_sum _ _ _ fun F k => by gcongr; exact (mf.mp k).2).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Real.exp_pos _).le).trans m)
section
variable {In Bn Dg : Type} [Fintype In] [Fintype Bn] [Nonempty Bn] (sq : In → Bn → In ⊕ In)
/-- the cell of x with first part c.1 -/
def fill (F : In → Bn) (x : In) (c : Bn × Bn) : Bn × Bn := (c.1, (sq x c.1).elim F fun _ => c.2)
/-- if each input always or never squeezes and no squeeze input has more than a p-share, a set of density ε keeps density (1 + δ) ε for all but few F -/
theorem sampler {p ε δ : ℝ} (p0 : 0 < p) (d0 : 0 ≤ δ) (d1 : δ ≤ 2) (e0 : 0 ≤ ε) (x : In) (hs : (∀ y, sq x y = .inr x) ∨ (∀ y, ∃ u, sq x y = .inl u) ∧ ∀ u, (#{y | sq x y = .inl u} : ℝ) ≤ p * Fintype.card Bn)
    (S : Finset (Bn × Bn)) (h : (#S : ℝ) ≤ ε * Fintype.card (Bn × Bn)) :
    (#{F : In → Bn | (1 + δ) * ε * Fintype.card (Bn × Bn) < #{c | fill sq F x c ∈ S}} : ℝ) ≤ Real.exp (-(δ ^ 2 * (ε / p) / 4)) * Fintype.card (In → Bn) := by
  have N : (0 : ℝ) < Fintype.card Bn := by exact_mod_cast Fintype.card_pos
  rcases hs with a | ⟨a, b⟩
  · rw [filter_false_of_mem fun F _ => not_lt.mpr (by simp only [fill, a, Sum.elim_inr, Prod.mk.eta, filter_univ_mem]; exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _))), card_empty, Nat.cast_zero]; positivity
  choose u a using a
  have fib : ∀ P : Bn → Prop, (#{y | P y} : ℝ) = ∑ v, (#{y | u y = v ∧ P y} : ℝ) := fun P => by
    rw [card_eq_sum_card_fiberwise (f := u) (t := univ) (by simp), Nat.cast_sum]; simp only [filter_filter, and_comm]
  rw [Fintype.card_prod, Nat.cast_mul] at h ⊢
  refine (Fmt.card_mono fun F k => ?_).trans (chernoff (fun v c => #{y | u y = v ∧ (y, c) ∈ S} / (p * Fintype.card Bn)) (fun _ _ => by positivity)
    (fun v c => (div_le_one (by positivity)).mpr ((Fmt.card_mono fun y k => k.1 ▸ a y).trans (b v))) ?_ d0 d1)
  · have : ({c | fill sq F x c ∈ S} : Finset _) = ({y | (y, F (u y)) ∈ S} : Finset _) ×ˢ univ := by ext; simp [fill, a]
    rw [this, card_product, card_univ, Nat.cast_mul, ← mul_assoc, mul_lt_mul_iff_left₀ N] at k
    rw [← sum_div, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq (by field_simp)) (k.le.trans (le_trans ((Fmt.card_mono fun _ => id).trans (fib fun y => (y, F (u y)) ∈ S).le) (sum_le_sum fun v _ => Fmt.card_mono fun y (m : u y = v ∧ (y, F (u y)) ∈ S) => ⟨m.1, m.1 ▸ m.2⟩)))
  · rw [sum_comm]
    simp only [← sum_div]
    rw [div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by field_simp)))
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (s := S) (t := univ) (by simp), Nat.cast_sum]
    refine sum_congr rfl fun c _ => Eq.trans (by convert (fib fun y => (y, c) ∈ S).symm) (Nat.cast_inj.mpr (card_nbij' (·, c) (·.1) ?_ ?_ ?_ ?_)) <;> intro y m <;> simp at m ⊢
    exacts [m, m.2 ▸ m.1, m.2 ▸ rfl]
/-- union over the inputs and over the at most M sets that occur as bad sets -/
theorem samplers {ι : Type} {p ε δ : ℝ} (p0 : 0 < p) (d0 : 0 ≤ δ) (d1 : δ ≤ 2) (e0 : 0 ≤ ε) (hs : ∀ x, (∀ y, sq x y = .inr x) ∨ (∀ y, ∃ u, sq x y = .inl u) ∧ ∀ u, (#{y | sq x y = .inl u} : ℝ) ≤ p * Fintype.card Bn)
    {Bad : ι → In × Bn × Bn → Prop} (hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ ε * Fintype.card (Bn × Bn)) {M : ℕ} (hM : ∀ x, #{S : Finset (Bn × Bn) | ∃ B, S = univ.filter fun y => Bad B (x, y)} ≤ M) :
    (#{F : In → Bn | ¬ ∀ B x, (#{c | Bad B (x, fill sq F x c)} : ℝ) ≤ (1 + δ) * ε * Fintype.card (Bn × Bn)} : ℝ) ≤ Fintype.card In * (M * (Real.exp (-(δ ^ 2 * (ε / p) / 4)) * Fintype.card (In → Bn))) := by
  refine le_trans (Nat.cast_le.mpr ((card_le_card (t := univ.biUnion fun x => ({S | ∃ B, S = univ.filter fun y => Bad B (x, y)} : Finset _).biUnion fun S =>
    {F | (1 + δ) * ε * Fintype.card (Bn × Bn) < #{c | fill sq F x c ∈ S}}) fun F m => ?_).trans card_biUnion_le)) ?_
  · have := (mf.mp m).2; push Not at this; obtain ⟨B, x, k⟩ := this
    exact mem_biUnion.mpr ⟨x, mem_univ _, mem_biUnion.mpr ⟨_, mf.mpr ⟨mem_univ _, B, rfl⟩, mf.mpr ⟨mem_univ _, by simpa using k⟩⟩⟩
  · rw [Nat.cast_sum, ← nsmul_eq_mul, ← card_univ (α := In)]
    refine sum_le_card_nsmul _ _ _ fun x _ => (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ _ fun S m => sampler sq p0 d0 d1 e0 x (hs x) S (by obtain ⟨B, rfl⟩ := (mf.mp m).2; exact hB B x)).trans ?_
    rw [nsmul_eq_mul]; gcongr; exact hM x
variable (J : In → Prop) (F : In → Bn) (D0 : Finset (In × Bn × Bn)) (D : In → Option (Bn × Bn))
/-- the record: all squeeze bundles (inputs J, known to everyone), the set-up log, the database -/
noncomputable def record : Finset (In × Bn × Bn) := (univ.filter J).image (fun u => (u, F u, F u)) ∪ dbF D0 (¬ J ·) (fill sq F) D
def Fits : Prop := ∀ e ∈ D0, ¬ J e.1 ∧ fill sq F e.1 e.2 = e.2
variable {sq J F D0 D} (d0 : Fits sq J F D0)
include d0
theorem rec_mem {e} (m : e ∈ dbF D0 (¬ J ·) (fill sq F) D) : ¬ J e.1 ∧ ∃ c, fill sq F e.1 c = e.2 := by
  rcases mem_union.mp m with m | m
  · exact ⟨(d0 e m).1, _, (d0 e m).2⟩
  · have := Option.ite_none_right_eq_some.mp (mf.mp m).2
    exact ⟨this.1, (Option.map_eq_some_iff.mp this.2).imp fun _ x => x.2⟩
/-- the law that the classical model gets from the primitive holds by construction -/
theorem rec_law (hJ : ∀ z y u, sq z y = .inl u → ¬ J z ∧ J u) (e e') (m : e ∈ record sq J F D0 D) (m' : e' ∈ record sq J F D0 D) (s : sq e.1 e.2.1 = .inl e'.1) : e.2.2 = e'.2.1 := by
  obtain ⟨a, c⟩ := hJ _ _ _ s
  obtain ⟨u, -, rfl⟩ := mem_image.mp ((mem_union.mp m').resolve_right fun k => (rec_mem d0 k).1 c)
  obtain ⟨-, y, k⟩ := rec_mem d0 ((mem_union.mp m).resolve_left fun k => by obtain ⟨_, v, rfl⟩ := mem_image.mp k; exact a (mf.mp v).2)
  rw [← k] at s ⊢; exact congrArg (Sum.elim F fun _ => y.2) s
theorem rec_strip {σ : Sig In (Bn × Bn)} {R Nw L w w0} (E : Evt σ R Nw L w w0) (hL : ∀ D z d, J z → (∀ e ∈ D, e.1 ≠ z) → d ∉ L D z) (hb : ∀ B e, Nw B e → ¬ J e.1) (h : R (record sq J F D0 D)) :
    R (dbF D0 (¬ J ·) (fill sq F) D) := by
  have : ∀ U : Finset In, (∀ u ∈ U, J u) → R (U.image (fun u => (u, F u, F u)) ∪ dbF D0 (¬ J ·) (fill sq F) D) → R (dbF D0 (¬ J ·) (fill sq F) D) := fun U => by
    induction U using Finset.induction with
    | empty => simp
    | insert u U n ih =>
      rw [forall_mem_insert, image_insert, insert_union]
      refine fun k h => ih k.2 ((E.into _ (u, F u, F u) (hL _ _ _ k.1 fun e m q => ?_) h).resolve_right fun b => hb _ _ b k.1)
      rcases mem_union.mp m with m | m
      · obtain ⟨_, v, rfl⟩ := mem_image.mp m; cases q; exact n v
      · exact (rec_mem d0 m).1 (q ▸ k.1)
  exact this _ (fun u m => (mf.mp m).2) h
omit d0 in
variable (sq F) in
/-- F is a sampler for Bad; by samplers, all but a |In| M exp(-δ² ε / 4p) share of the F are, at η = (1 + δ) ε -/
def Samp (Bad : Log In (Bn × Bn) → In × Bn × Bn → Prop) (η : ℝ) : Prop := ∀ B x, (#{c | Bad B (x, fill sq F x c)} : ℝ) ≤ η * Fintype.card (Bn × Bn)
omit d0 in
theorem Samp.instab {σ : Sig In (Bn × Bn)} {R Bad L p η κ w w0 v v0 T} {K : Finset (In × Bn × Bn) → In × Bn × Bn → Prop} (S : Samp sq F Bad η)
    (E : Evt σ R (fun D n => Bad (σ.Reach (· ∈ D) (σ.W n.1)) n ∨ K D n) L w w0) (W : σ.Wt p v v0) (e0 : 0 ≤ η + κ) (hK : ∀ D x, (#{c | K D (x, c)} : ℝ) ≤ κ * Fintype.card (Bn × Bn))
    (kf : ∀ D x y c c', K D (x, y, c) → K D (x, y, c')) (hf : ∀ x y c c', σ.dg (x, y, c) = σ.dg (x, y, c')) (J : In → Prop) (D0) (h0 : ¬ R D0) :
    Instab (fun D => R (dbF D0 (¬ J ·) (fill sq F) D)) T (η + κ + (w0 + w * (#D0 + T)) * p) ∧ ¬ R (dbF D0 (¬ J ·) (fill sq F) fun _ => none) := by
  refine ⟨E.instab W e0 (fun _ _ => hf ..) fun D x => ?_, by simpa [dbF, db] using h0⟩
  rw [add_mul]
  refine le_trans ?_ (add_le_add (S (σ.Reach (· ∈ D) (σ.W x)) x) (hK D x))
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr ((card_le_card fun y m => mem_union.mpr ((mf.mp m).2.imp (fun a => mf.mpr ⟨mem_univ _, a⟩) fun a => mf.mpr ⟨mem_univ _, kf _ _ _ _ _ a⟩)).trans (card_union_le _ _))
omit d0 in
theorem Samp.rb {σ : Sig In (Bn × Bn)} {Bad p η w w0 T} (S : Samp sq F Bad η) (W : σ.Wt p w w0) (e0 : 0 ≤ η) (hf : ∀ x y c c', σ.dg (x, y, c) = σ.dg (x, y, c')) (J : In → Prop) (D0) (h0 : ¬ σ.Rb Bad D0) :
    Instab (fun D => σ.Rb Bad (dbF D0 (¬ J ·) (fill sq F) D)) T (η + (w0 + w * (#D0 + T)) * p) ∧ ¬ σ.Rb Bad (dbF D0 (¬ J ·) (fill sq F) fun _ => none) :=
  ⟨(Evt.rb W Bad).instab W e0 (fun _ _ => hf ..) fun D x => S (σ.Reach (· ∈ D) (σ.W x)) x, by simpa [dbF, db] using h0⟩
omit d0 in
theorem sub_record : D0 ⊆ record sq J F D0 D := subset_union_left.trans subset_union_right
attribute [irreducible] record dbF
end
end TowerProofs
theorem TowerProofs.fitEmpty {A B : Type} {sq : A → B → A ⊕ A} {J F} : Fits sq J F ∅ := fun _ m => (notMem_empty _ m).elim
namespace TowerProofs.BlakeCipher
open TowerField Rows HashProofs.CompressedOracleModel
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut FinEnum.decEq
variable {π : Par} {κ : FamilyFormats.Par}
theorem sq_shape (x : In) : (∀ y, sq π x y = .inr x) ∨ (∀ y, ∃ u, sq π x y = .inl u) ∧ ∀ u, (#{y | sq π x y = .inl u} : ℝ) ≤ 1 / 2 ^ 256 * Fintype.card (Bn π) := by
  refine or_iff_not_imp_left.mpr fun n => ⟨fun y => ?_, fun u => ?_⟩
  · unfold sq at n ⊢; split_ifs at n ⊢
    · split at n; exacts [⟨_, rfl⟩, (n fun _ => rfl).elim]
    · exact (n fun _ => rfl).elim
  · refine (Fmt.card_mono (q := fun y : Bn π => (y 0).lo ∈ ({u.m0} : Finset D)) fun y k => ?_).trans (by convert cell_density 0 _ (by convert low_density {u.m0}); simp)
    rcases sq_cases π x y with a | ⟨-, _, a, -, b⟩ <;> cases a.symm.trans k
    exact mem_singleton.mpr b.symm
theorem ksq_shape (x : FamilyFormats.St) : (∀ y, FamilyFormats.sq κ x y = .inr x) ∨ (∀ y, ∃ u, FamilyFormats.sq κ x y = .inl u) ∧ ∀ u, (#{y | FamilyFormats.sq κ x y = .inl u} : ℝ) ≤ 1 / 2 ^ 256 * Fintype.card (FamilyFormats.Bn κ) := by
  unfold FamilyFormats.sq; split_ifs
  · refine .inr ⟨fun _ => ⟨_, rfl⟩, fun u => le_of_mul_le_mul_right ?_ (show (0 : ℝ) < Fintype.card (FamilyFormats.Bn κ) by exact_mod_cast Fintype.card_pos)⟩
    rw [mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, ← Fintype.card_prod, ← card_univ (α := FamilyFormats.Bn κ), ← card_product]
    refine le_trans (Nat.cast_le.mpr (card_le_card fun c m => mf.mpr ⟨mem_univ _, ?_⟩)) ((FamilyFormats.wt κ).hp x (FamilyFormats.d4 u 0))
    rw [← Sum.inl.inj (mf.mp (mem_product.mp m).1).2]; exact (FamilyFormats.seed_spec κ _ (by omega)).2.2.1.symm
  · exact .inl fun _ => rfl
def SqB (π : Par) (u : In) : Prop := srt π u.ct = .bun
def SqK (κ : FamilyFormats.Par) (u : FamilyFormats.St) : Prop := FamilyFormats.kind κ u = 4
theorem law_b {F D0 D} (d : Fits (sq π) (SqB π) F D0) : Law π (· ∈ record (sq π) (SqB π) F D0 D) := rec_law d fun z y u s => by
  obtain a | ⟨a, _, b, c, -⟩ := sq_cases π z y
  · cases a.symm.trans s
  · cases b.symm.trans s; exact ⟨fun k => (by cases a.symm.trans k), c⟩
theorem law_k {F D0 D} (d : Fits (FamilyFormats.sq κ) (SqK κ) F D0) : FamilyFormats.Law κ (· ∈ record (FamilyFormats.sq κ) (SqK κ) F D0 D) := rec_law d fun z y u s => by
  unfold FamilyFormats.sq at s; split_ifs at s with a
  cases s; exact ⟨fun k => (by cases a.2.symm.trans k), (FamilyFormats.seed_spec κ _ (by omega)).1⟩
variable (Hs : Type) [NormedAddCommGroup Hs] [InnerProductSpace ℝ Hs]
/-- Keccak cells as a random function, seeds through any sampler F for Bad: after q quantum and u classical calls the records in E have mass at most b -/
def QK (Bad : Log FamilyFormats.St (FamilyFormats.Cell κ) → FamilyFormats.St × FamilyFormats.Cell κ → Prop) (η : ℝ) (T : ℕ) (E : Finset (FamilyFormats.St × FamilyFormats.Cell κ) → Prop) (b : ℝ) : Prop :=
  ∀ F q u (Ψ : HashProofs.CompressedOracleModel.St FamilyFormats.St (FamilyFormats.Cell κ) Hs), Samp (FamilyFormats.sq κ) F Bad η → HashProofs.CompressedOracleModel.Reach q u Ψ → q + u ≤ T → mass (fun D => E (record (FamilyFormats.sq κ) (SqK κ) F ∅ D)) Ψ ≤ b
theorem knowQK {α} {N : FamilyFormats.KFm κ} {p : N.X → IOP _ _ _ α} {Φ ε η T E} (hK : κ.J + 1 ≤ 2 ^ 16) (s : ∀ f, (p f).Safe ε (Φ f) []) (e0 : 0 ≤ η) (i : ∀ D, E D → ¬ N.Know p Φ D) :
    QK Hs (N.fmt.Bad ε (fun f => FamilyFormats.up (p f)) Φ) η T E (8 * T ^ 2 * (η + T / 2 ^ 256)) := fun F q u Ψ S r hT =>
  have k := S.rb (T := T) (FamilyFormats.wt κ) e0 (fun _ _ _ _ => rfl) (SqK κ) _ Sig.not_rb_empty
  (mass_mono (fun D c => rec_strip fitEmpty (Evt.rb (FamilyFormats.wt κ) _) (fun _ _ _ k => FamilyFormats.L1_none κ fun w => by have := w.1.2; rw [k] at this; omega) (fun _ _ ⟨_, _, _, c, _⟩ k => by have := (N.chain_w c).1.1.2; rw [k] at this; omega)
    (by_contra fun n => i _ c fun f a e => (e.acc hK (law_k fitEmpty)).imp fun _ k => ⟨k, N.fmt.readout (ver := fun f => FamilyFormats.up (p f)) (fun _ _ => id) n (FamilyFormats.up_safe (s f)) k⟩)) Ψ).trans ((instability_bound _ k.2 (by positivity) k.1 r hT).trans (le_of_eq (by simp [div_eq_mul_inv])))
end TowerProofs.BlakeCipher
