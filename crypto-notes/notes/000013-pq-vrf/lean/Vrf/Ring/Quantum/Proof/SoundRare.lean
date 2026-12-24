import Vrf.Ring.Quantum.Proof.SoundLinks
import Vrf.Nizk.Proof.DigestsCore
/-! # The share of lucky answers at each last call -/
noncomputable section
namespace Vrf.Ring.Setup
open Classical Common Qrom Select Vrf.Vole Vrf.Vole.Count Function Fintype Vrf.Ascon Vrf.Nizk.Digests
open scoped ENNReal
variable {S : Setup} {ℓ : S.Lanes} {X M A B : Type}

theorem model_rest (T : Table (S.digests ℓ X M).Ans) (y : (S.digests ℓ X M).ι.Rest) : model T y.1 = T (.rest y) := congrArg (val T) (run_rest y)
theorem tags_near {Z : Type} {V : Z → Type} {S : Shape} {R : Rel S.K S.Wit S.Pad} {O : Ops R Z V} {g g' : Table V}
    (a : ∀ σ i j s, val g' (O.leaf σ i j s) = val g (O.leaf σ i j s)) (b : ∀ σ t e l, val g' (O.hash σ t e l) = val g (O.hash σ t e l))
    (σ F c) : tagsOf O g' σ F c (chosen O g' σ F) = tagsOf O g σ F c (chosen O g σ F) := by
  have d : Count.com O g' = Count.com O g := by funext σ i j s; exact congrArg Prod.fst (a σ i j s)
  have d' : chosen O g' = chosen O g := by funext σ F i j; simp only [chosen, d]
  simp only [tagsOf, d', a, b]
theorem points_congr {T T' : Table (S.digests ℓ X M).Ans} (a : ∀ σ i j s, T' (Hash.leaf σ i j s) = T (Hash.leaf σ i j s))
    (b : ∀ σ t e l, T' (Hash.label σ t e l) = T (Hash.label σ t e l)) : points T' = points T := by
  have a' : ∀ σ i j s, val (model T') ((S.whole X M).ops.leaf σ i j s) = val (model T) ((S.whole X M).ops.leaf σ i j s) := fun σ i j s =>
    (model_rest T' ⟨.leaf σ i j s, _⟩).trans ((a ..).trans (model_rest T ⟨.leaf σ i j s, _⟩).symm)
  have b' : ∀ σ t e l, val (model T') ((S.whole X M).ops.hash σ t e l) = val (model T) ((S.whole X M).ops.hash σ t e l) := fun σ t e l =>
    (model_rest T' ⟨.label σ _ e l, _⟩).trans ((b ..).trans (model_rest T ⟨.label σ _ e l, _⟩).symm)
  funext σ F
  exact congrArg Set.range (funext fun c => congrArg (c, ·) (tags_near a' b' σ F c))
theorem points_few (T : Table (S.digests ℓ X M).Ans) (σ f) : ((points T σ f).ncard : ℝ) ≤ card S.G.Chal := Nat.cast_le.2 (by
  rw [points, ← Set.image_univ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]; exact Set.ncard_image_le)
theorem portion_le {α : Type} {i : Fintype α} (j : Fintype α) [Nonempty α] {E : α → Prop} {r : ℝ} (h : @portion α j E ≤ r) :
    mean (@unif α i _) (fun v => ind (E v)) ≤ .ofReal r := by
  obtain rfl := Subsingleton.elim i j
  exact (mean_portion E).trans_le (ENNReal.ofReal_le_ofReal h)
theorem portion_inst {α : Type} {i : Fintype α} (j : Fintype α) {E : α → Prop} {r : ℝ} (h : @portion α j E ≤ r) : @portion α i E ≤ r :=
  Subsingleton.elim i j ▸ h
theorem shares_at {S : Shape} {R : Rel S.K S.Wit S.Pad} (D : R.Doom 0) (z : Sizes) (f : card S.K = 2 ^ 128) (ln : S.ln = 4) (dm : S.dm = 8)
    (inj : Injective S.lift) (work : 9 * z.num * 2 ^ 128 ≤ 3 * card S.Chal * z.den) (s m) {P} (hP : (P.ncard : ℝ) ≤ card S.Chal) (Q l φ a a₀) :
    portion (fun y : R.Mat × R.Ch => R.LuckyLine s m P y.1) ≤ 1 / 6 / 2 ^ 128 ∧ portion (R.LuckyChi s m Q l) ≤ 1 / 2 ^ 128 ∧
    portion (fun y : Fin z.den × S.Chal => y.1.val < z.num ∧ LuckyLast Q φ a a₀ y.2) ≤ 3 / 2 ^ 128 := by
  obtain ⟨e₁, -, e₃, -, e₄, -⟩ := shares S R 0 _ D s m _ Q l φ a a₀ z hP
  have d : (0 : ℝ) < z.den := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have c0 : (0 : ℝ) < card S.Chal := by exact_mod_cast card_pos
  have c1 : (card S.Chal : ℝ) ≤ 2 ^ 128 := by exact_mod_cast f ▸ card_le_of_injective _ inj
  have w : (9 : ℝ) * z.num * 2 ^ 128 ≤ 3 * card S.Chal * z.den := by exact_mod_cast work
  rw [f] at e₁ e₃
  refine ⟨e₁.trans ?_, e₃.trans (by norm_num), e₄.trans ?_⟩
  · calc _ ≤ ((2 : ℝ) ^ 128) ^ 3 / 6 / (2 ^ 128) ^ 4 := by
          rw [ln]; simp only [Nat.cast_pow, Nat.cast_ofNat]; gcongr
      _ ≤ _ := by norm_num
  · rw [dm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at w ⊢; linarith

variable {u : S.Outputs ℓ X M} [Fintype B] [Nonempty B] {key : A → S.z.D} (Y : Way (B := B) u key)
theorem Way.points_near {g g'} (h : ∀ z, marked z → g' z = g z) : points (Y.tab g') = points (Y.tab g) :=
  points_congr (fun _ _ _ _ => Y.leaf _ _ _ _ _ _ (h _ rfl)) fun σ t e l => by
    rw [Y.plain _ _ rfl, Y.plain _ _ rfl]; exact congrArg (fun v => (u.split _ v).1) (h (.inl (Hash.label σ t e l)) rfl)
theorem Way.points_put (g) {k} (h : marked k = false) (v) : points (Y.tab (update g k v)) = points (Y.tab g) :=
  Y.points_near fun z hz => update_of_ne (fun e => by rw [e, h] at hz; cases hz) ..
theorem block_mean (b : S.Hash ℓ X M) (φ : b.Read → ℝ≥0∞) :
    mean (low (A := A) (B := B) u (.inl b)) (fun v => φ (u.split b v).1) = mean (unif b.Read) φ := by
  rw [← split_law (A := A) (B := B) (u := u) b, Common.mean_map]
variable {Y} {pts : Stm (Fin S.N → Block) X M Block → Block × Block} {st : (S.Hash ℓ X M) ⊕ A → ℕ} (h : S.Sized)
include h
attribute [local irreducible] portion Rel.LuckyLine Rel.LuckyChi LuckyLast Rel.passLine Rel.batch points in
theorem Way.rare (g x k) : mean (low u k) (fun v => ind (Y.Luck pts st (update g k v) x k)) ≤
    .ofReal (if st k = 11 then 1 / 2 ^ 130 else 3 / 2 ^ 128) := by
  by_cases ex : ∃ v, Y.Luck pts st (update g k v) x k
  swap
  · exact (mean_le _ fun v _ => (ind_neg fun l => ex ⟨v, l⟩).le).trans zero_le
  obtain ⟨v₀, l₀⟩ := ex
  have sh := shares_at (S := (S.whole X M).S) (S.doom X M) S.z h.field rfl rfl h.exact.inj h.work (x.st pts) () (points_few (Y.tab g) x.σ x.f)
  have eP := Y.points_put g l₀.last.1
  unfold Way.Luck at l₀ ⊢
  simp only [eP]
  generalize hh : inp key k = c at l₀ ⊢
  rcases l₀ with ⟨n, e, -⟩ | ⟨n, e, ne, -⟩ | ⟨n, i, e, -⟩ | ⟨n, α, β, e, -⟩ <;>
    simp only [n, Nat.reduceEqDiff, true_and, false_and, or_false, false_or, if_true, if_false]
  · subst e
    refine (mean_ind_mono _ fun v _ => And.right).trans ((Y.line g c fun y => x.Line pts _ y.1).trans (ENNReal.ofReal_le_ofReal ?_))
    exact (mul_le_mul_of_nonneg_left (portion_inst _ (sh ∅ [] 0 0 0).1) (by norm_num)).trans (by norm_num)
  · subst e
    have o (v) := Y.one_in g (update g (Y.chi c) v) x.h₁ (update_of_ne ne.symm ..)
    simp only [o]
    refine (mean_ind_mono _ fun v _ l => l.2.2).trans ((Y.weigh g c (x.Chi pts _ _)).trans (ENNReal.ofReal_le_ofReal ?_))
    exact (mul_le_mul_of_nonneg_left (portion_inst _ (sh _ _ 0 0 0).2.1) (by norm_num)).trans (by norm_num)
  · subst e
    have o (v) := Y.one_in g (update g (.inl (Hash.grind c i)) v) x.h₁ (update_of_ne (by
      rcases Y.one_at x.h₁ with e | ⟨_, _, e⟩ <;> rw [e] <;> nofun) ..)
    have o' (v) := Y.chi_in g (update g (.inl (Hash.grind c i)) v) x.h₂ (update_of_ne (by
      rcases Y.chi_at x.h₂ with e | ⟨_, _, e⟩ <;> rw [e] <;> nofun) ..)
    simp only [o, o']
    refine le_trans (mean_ind_mono _ fun v _ => ?_) ((block_mean (Hash.grind c i) fun y => ind (y.1.val < S.z.num ∧
      x.Last pts (points (Y.tab g) x.σ x.f) (Y.tab g (Hash.one x.h₁)).1 (Y.tab g (Hash.chi x.h₂)) y.2)).trans_le (portion_le _ (sh _ [] _ _ _).2.2))
    rintro ⟨j, e, l⟩
    obtain rfl : i = j := (Pt.grind.inj (congrArg Subtype.val (Pt.rest.inj (Sum.inl.inj e)))).2
    rw [Y.plain _ _ rfl, Y.plain _ (Hash.delta c i) rfl] at l
    have t : update g (.inl (Hash.grind c i)) v (.inl (Hash.grind c i)) = v := update_self ..
    exact t ▸ l
  · subst e
    refine le_trans (mean_ind_mono _ fun v _ => ?_) ((block_mean (Hash.second c α β) fun y => ind (y = c)).trans_le ?_)
    · rintro ⟨a, b, e, l⟩
      obtain ⟨-, rfl, rfl, -⟩ := Pt.second.inj (congrArg Subtype.val (Pt.rest.inj (Sum.inl.inj e)))
      rw [Y.plain _ _ rfl] at l
      have t : update g (.inl (Hash.second c α β)) v (.inl (Hash.second c α β)) = v := update_self ..
      exact t ▸ l
    · refine portion_le (α := S.z.D) inferInstance ?_
      unfold portion; erw [h.digest, show Nat.card {a : S.z.D // a = c} = 1 from Nat.card_unique]; norm_num
theorem Way.ok (e) : (Y.links e pts st).Ok (low u) (fun k => !marked k) (3 / 2 ^ 128) :=
  Way.links_ok e fun g x k => (Way.rare h g x k).trans (ENNReal.ofReal_le_ofReal (by split_ifs <;> norm_num))
theorem Way.ok_line (e) : (Y.links e pts fun _ => 11).Ok (low u) (fun k => !marked k) (1 / 2 ^ 130) :=
  Way.links_ok e fun g x k => Way.rare h g x k
end Vrf.Ring.Setup
