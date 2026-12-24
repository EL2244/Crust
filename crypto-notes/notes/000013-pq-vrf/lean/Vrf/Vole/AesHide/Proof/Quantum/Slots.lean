import Vrf.Vole.AesHide.Proof.Quantum.SlotData
import Vrf.Vole.AesHide.Proof.Quantum.Costs
import Vrf.Vole.AesHide.Proof.Quantum.Step
/-! # The hidden entries are planted one slot after another -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Finset Function Moves
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} (s : P.St) (w : Bits P.S.Wit) (J : Finset (Slot P)) (D : Five)

abbrev Res (P : Params) := Option (Proof (ops P)) × Ω P
def places (c : Place P) : Prop := ∃ i, region i (D i) c
def spent' (f : Coin P → Blk) (u : Ω P) : Ω P := if D 0 = D 1 ∨ D 4 = D 1 then u else spend (D 1) f u
def body (c : P.G.Chal) (y : Draw P × Rest P) (u : Ω P) : Res P := runW (some ∘ D) ((ops P).prove (say s) w)
  (lay J (keyOf D u) (mk D w s c y.1 u).arg ((mk D w s c y.1 u).ans y.2) (spent' D ((mk D w s c y.1 u).coin y.2) u))
theorem pick_lo (k x y) (u : Ω P) : picked D (lo k x y u) = picked D u :=
  congrArg (fun p => ((faker P).found p).getD ((0 : Fin (2 ^ 32)), 0)) (show planOf (D 4) (lo k x y u) = planOf (D 4) u from rfl)
theorem patch_lo (B u : Ω P) (k x y) : patch (places D) B (lo k x y u) = lo k x y (patch (places D) B u) := by
  have : ∀ k, ¬ places (P := P) D (.inr (.inl k)) := fun _ ⟨_, h⟩ => h
  simp only [patch, lo, if_neg (this _)]
theorem patch_hi (B u : Ω P) {k} (h : places (P := P) D (.inr (.inr k))) (π : Equiv.Perm Blk → Equiv.Perm Blk) :
    patch (places D) (B.1, B.2.1, update B.2.2 k (π (B.2.2 k))) u = let v := patch (places D) B u; (v.1, v.2.1, update v.2.2 k (π (v.2.2 k))) := by
  refine Ω.ext' (fun _ => rfl) (fun _ => rfl) fun k' => ?_
  by_cases e : k' = k
  · subst e; simp only [patch, if_pos h, update_self]
  · simp only [patch, update_of_ne e]
theorem body_lo (ok : P.Ok) {j} (hj : j ∉ J) (rk : ∀ j' ∈ J, rank j' ≤ rank j) (c y u v) :
    body s w J D c y (lo (keyOf D u j) ((mk D w s c y.1 u).arg j) v u) =
      body s w (insert j J) D c (push j (v + (mk D w s c y.1 u).ans y.2 j) y) u := by
  unfold body
  rw [lay_insert _ (key_inj D u ok) hj, push_coin, push_arg D w s u c _ y le_rfl, push_self, add_comm v, ← add_assoc, blk_add_self, zero_add]
  refine congrArg _ ((lay_congr _ fun j' m => ⟨?_, ?_⟩).trans (congrArg₂ (lay J · _ _) rfl ?_))
  · rw [push_arg D w s u c _ y (rk j' m)]
    refine arg_lo D w s _ u ok c (fun l i => ?_) ..
    rcases j with p | p; swap; · exact i
    rcases j' with p' | p'; · exact l
    exact absurd (rk _ m) (by simp [rank])
  · rw [push_ans D w s u c _ y (rk j' m) fun e => hj (e ▸ m)]
    rcases j' with p | p | e <;> simp only [mk, Made.ans, Made.node, Made.seed, made_o, made_c, made_δ]
  · have : (mk D w s c y.1 (lo (keyOf D u j) ((mk D w s c y.1 u).arg j) v u)).coin y.2 = (mk D w s c y.1 u).coin y.2 := by
      funext k; rcases k with p | p <;> simp only [mk, Made.coin, made_o, made_c, made_δ]
    rw [this]; unfold spent'; split <;> rfl

variable [Fintype (Pt P)] (u : Ω P) (f : Res P → ℝ≥0∞)
theorem mean_slotH : mean (slotH J s w u) f = mean (unif Five) fun D => mean (unif (Ω P)) fun B => mean (unif (Draw P × Rest P)) fun y =>
    f (body s w J D (picked D (patch (places D) B u)).2 y (patch (places D) B u)) := by
  simp only [slotH, mean_bind, mean_map, mean_unif_prod (α := Draw P), on_key, on_arg, on_ans, on_coin]
  rfl

/-! ## The coins -/
omit [Fintype (Pt P)] in
theorem mean_coin (c) (g : (Coin P → Blk) → ℝ≥0∞) :
    mean (unif (Draw P × Rest P)) (fun y => g ((mk D w s c y.1 u).coin y.2)) = mean (unif (Coin P → Blk)) g := by
  let τ (t : Coin P → Blk) (y : Draw P × Rest P) : Draw P × Rest P :=
    ((y.1.1 + fun p => if p.2 = 0 then t (.inl p.1) else 0, y.1.2), y.2.1 + fun k => t (.inr k), y.2.2)
  have two {ι : Type} (a : ι → Blk) : a + a = 0 := funext fun _ => blk_add_self _
  have := mean_bump two (fun y : Draw P × Rest P => (mk D w s c y.1 u).coin y.2) τ (fun t y => ?_) (fun t y => ?_) fun a _ => g a
  · simpa only [mean_const] using this.symm
  · funext k
    rcases k with i | k
    · simp only [τ, mk, Made.coin, leanHidden, made_o, made_c, made_δ, Pi.add_apply, if_true]; abel
    · simp only [τ, Made.coin, Pi.add_apply]
  · simp only [τ, add_assoc, two, add_zero]
theorem mean_hi (K x) (g : Ω P → ℝ≥0∞) : (mean (unif Blk) fun y => mean (unif (Ω P)) fun B => g (hi K x y B)) = mean (unif (Ω P)) g :=
  mean_swap (fun B : Ω P => B.2.2 K x) (hi K x) (hi_at K x) (hi_back K x) g
theorem mean_spend (K : Dg) (g : Ω P → ℝ≥0∞) :
    (mean (unif (Coin P → Blk)) fun f => mean (unif (Ω P)) fun B => g (spend K f B)) = mean (unif (Ω P)) g := by
  let lay (l : List (Coin P)) (f : Coin P → Blk) (B : Ω P) : Ω P := (B.1, B.2.1, update B.2.2 K
    (l.foldr (init := B.2.2 K) fun j π => Equiv.swap (π (num (caddr P j))) (f j) * π))
  have (l : List (Coin P)) (nd : l.Nodup) (g : Ω P → ℝ≥0∞) :
      (mean (unif (Coin P → Blk)) fun f => mean (unif (Ω P)) fun B => g (lay l f B)) = mean (unif (Ω P)) g := by
    induction l generalizing g with
    | nil => simp only [lay, List.foldr_nil, update_eq_self, mean_const]
    | cons j l ih =>
      rw [List.nodup_cons] at nd
      refine .trans ?_ ((ih nd.2 fun B => mean (unif Blk) fun y => g (hi K (num (caddr P j)) y B)).trans
        ((mean_comm ..).trans (mean_hi K _ g)))
      rw [← mean_swap (fun f : Coin P → Blk => f j) (fun y f => update f j y)
        (fun _ _ => update_self ..) (fun _ _ => by simp), mean_comm]
      refine mean_congr _ fun f _ => (mean_comm ..).trans (mean_congr _ fun B _ => mean_congr _ fun y _ => congrArg g ?_)
      have : (l.foldr (init := B.2.2 K) fun i π => Equiv.swap (π (num (caddr P i))) (update f j y i) * π) =
          l.foldr (init := B.2.2 K) fun i π => Equiv.swap (π (num (caddr P i))) (f i) * π :=
        List.foldr_ext _ _ _ fun i m π => by rw [update_of_ne fun e : i = j => nd.1 (e ▸ m)]
      simp only [lay, hi, List.foldr_cons, update_self, update_idem, this]
  exact this _ (nodup_toList _) g
theorem slot_empty : slotH ∅ s w u = dig 5 5 s w u := ext_mean fun f => by
  rw [mean_slotH]
  simp only [dig, mean_bind, mean_map, Fin.is_lt, if_true, true_and]
  refine mean_congr _ fun D _ => ?_
  let g (v : Ω P) := f (runW (some ∘ D) ((ops P).prove (say s) w) v)
  have e (key arg ans) (v : Ω P) : lay ∅ key arg ans v = v := by simp [lay]
  simp only [body, e]
  refine (mean_congr _ fun B _ => mean_coin s w D _ _ fun t => g (spent' D t (patch (places D) B u))).trans ?_
  unfold spent'
  split
  · simp only [mean_const]; rfl
  · rw [mean_comm]
    refine .trans (mean_congr _ fun t _ => mean_congr _ fun B _ => ?_) (mean_spend (D 1) fun B => g (patch (places D) B u))
    exact congrArg g (patch_hi D B u ⟨1, .inr (.inl rfl), rfl⟩ fun π =>
      univ.toList.foldr (init := π) fun j π => Equiv.swap (π (num (caddr P j))) (t j) * π).symm

/-! ## One slot -/
variable (j : Slot P) (p : P.G.Pos)
omit [Fintype (Pt P)] in
def bumped (a : Blk) (y : Draw P × Rest P) (u : Ω P) : Draw P × Rest P :=
  (nudge p (a + (mk D w s (picked D u).2 y.1 u).arg j) y.1, y.2)
def ahead' (x : Blk × Blk) (u : Ω P) : PMF (Res P) := (unif Five).bind fun D => (unif (Ω P)).bind fun B =>
  (fun v => (unif (Draw P × Rest P)).map fun y => let u₀ := hi (D 0) (num (addr P j)) x.1 v
    body s w J D (picked D u₀).2 (bumped s w D j p x.2 y u₀) u₀) (patch (places D) B u)
variable (hp : ∀ (ω : Ω P) s w plan i c t x, (made ω s w (plan, nudge p t x) i c).arg j = (made ω s w (plan, x) i c).arg j + t)
include hp
theorem reparam (H : Blk → Blk → Five → Draw P × Rest P → Ω P → ℝ≥0∞) :
    (mean (unif (Blk × Blk)) fun x => mean (unif Five) fun D => mean (unif (Ω P)) fun B => mean (unif (Draw P × Rest P)) fun y =>
      let u₀ := hi (D 0) (num (addr P j)) x.1 (patch (places D) B u); H x.1 x.2 D (bumped s w D j p x.2 y u₀) u₀) =
    mean (unif Five) fun D => mean (unif (Ω P)) fun B => mean (unif (Draw P × Rest P)) fun y =>
      let u₀ := patch (places D) B u; H (keyOf D u₀ j) ((mk D w s (picked D u₀).2 y.1 u₀).arg j) D y u₀ := by
  rw [mean_comm]
  refine mean_congr _ fun D _ => ?_
  have pl : places (P := P) D (.inr (.inr (D 0))) := ⟨0, .inl rfl, rfl⟩
  rw [mean_unif_prod]
  refine .trans (mean_congr _ fun k _ => (mean_comm ..).trans (mean_congr _ fun B _ => ?_))
    ((mean_swap₂ (fun B : Ω P => B.2.2 (D 0) (num (addr P j))) (hi (D 0) _) (hi_at _ _) (hi_back _ _) fun k B =>
      mean (unif (Draw P × Rest P)) fun y => let u₀ := patch (places D) B u
        H k ((mk D w s (picked D u₀).2 y.1 u₀).arg j) D y u₀).trans ?_)
  · have e : patch (places D) (hi (D 0) (num (addr P j)) k B) u = hi (D 0) (num (addr P j)) k (patch (places D) B u) :=
      patch_hi D B u pl fun π => Equiv.swap (π (num (addr P j))) k * π
    simp only [e]
    generalize hi (D 0) (num (addr P j)) k (patch (places D) B u) = v
    exact mean_bump blk_add_self (fun y : Draw P × Rest P => (mk D w s (picked D v).2 y.1 v).arg j) (fun t y => (nudge p t y.1, y.2))
      (fun t y => hp ..) (fun t y => by simp only [nudge_twice]) fun a y => H k a D y v
  · simp only [keyOf, patch, if_pos pl]
theorem left_eq : ((unif (Blk × Blk)).bind fun x => ahead' s w J j p x u) = slotH J s w u := ext_mean fun f => by
  simp only [ahead', mean_bind, mean_map, mean_slotH]
  exact reparam s w u j p hp fun _ _ D y v => f (body s w J D (picked D v).2 y v)
theorem right_eq (ok : P.Ok) (hj : j ∉ J) (rk : ∀ j' ∈ J, rank j' ≤ rank j) :
    ((unif (Blk × Blk)).bind fun x => ((unif Blk).map (sw x.1 x.2)).bind fun ρ => ahead' s w J j p x (u * ρ)) =
      slotH (insert j J) s w u := ext_mean fun f => by
  simp only [ahead', mean_bind, mean_map, mean_slotH, mul_sw]
  refine .trans (mean_congr _ fun x _ => ?_) ((reparam s w u j p hp fun k a D y v =>
    mean (unif Blk) fun t => f (body s w J D (picked D v).2 y (lo k a t v))).trans ?_)
  · refine (mean_unif_equiv (u.2.1 x.1) fun t => mean (unif Five) fun D => mean (unif (Ω P)) fun B =>
      mean (unif (Draw P × Rest P)) fun y => let u₀ := hi (D 0) (num (addr P j)) x.1 (patch (places D) B (lo x.1 x.2 t u))
        f (body s w J D (picked D u₀).2 (bumped s w D j p x.2 y u₀) u₀)).trans ?_
    refine (mean_comm ..).trans (mean_congr _ fun D _ => (mean_comm ..).trans (mean_congr _ fun B _ =>
      (mean_comm ..).trans (mean_congr _ fun y _ => mean_congr _ fun t _ => ?_)))
    have e (v : Ω P) : hi (D 0) (num (addr P j)) x.1 (lo x.1 x.2 t v) = lo x.1 x.2 t (hi (D 0) (num (addr P j)) x.1 v) := rfl
    have k := hi_at (D 0) (num (addr P j)) x.1 (patch (places D) B u)
    simp only [patch_lo, e]
    generalize hi (D 0) (num (addr P j)) x.1 (patch (places D) B u) = v at k ⊢
    have := arg_lo D w s y.1 v ok (picked D v).2 (j := j) (j' := j) (by rcases j with p | p | e <;> simp [Slot.label, Slot.inner]) x.2 t
    rw [show keyOf D v j = x.1 from k] at this
    simp only [bumped, pick_lo, this]
  · refine mean_congr _ fun D _ => mean_congr _ fun B _ => ?_
    generalize patch (places D) B u = v
    simp only [body_lo s w J D ok hj rk]
    rw [mean_comm]
    exact mean_bump blk_add_self (fun y : Draw P × Rest P => (mk D w s (picked D v).2 y.1 v).ans y.2 j) (push j)
      (fun t y => push_self ..) (push_twice j) fun _ y => f (body s w (insert j J) D (picked D v).2 y v)
omit hp
omit [Fintype (Pt P)] in
theorem moves_body (ok : P.Ok) (c) (y : Draw P × Rest P) :
    Moves tab (2 * nvHide P + (148 + (keys P + 3 * (2 ^ 33 + 148 + 2 * nvHide P)))) fun v => .pure (body s w J D c y v) := by
  have (m : Made P) : Moves tab (148 + (keys P + 3 * (2 ^ 33 + 148 + 2 * nvHide P))) fun v =>
      .pure (runW (some ∘ D) ((ops P).prove (say s) w) (lay J m.key m.arg (m.ans y.2) (spent' D (m.coin y.2) v))) :=
    have a : Det tab 148 (spent' D (m.coin y.2)) := Det.ite _ Det.id ((det_spend _ _).mono (card_Coin ok))
    have b : Det tab (keys P) (lay J m.key m.arg (m.ans y.2)) := (det_lay ..).mono card_Slot.le
    Moves.after local_tab a (F := fun v => .pure (runW (some ∘ D) ((ops P).prove (say s) w) (lay J m.key m.arg (m.ans y.2) v)))
      (Moves.after local_tab b (moves_runW (some ∘ D) (cost_prove ok s w)))
  have n : Narrow tab (2 * nvHide P) (mk D w s c y.1) := narrow_made (some ∘ D) s w ((1, 0), y.1) 0 c
  exact (Moves.look n this).congr fun v => by rw [body, mk_key]
omit [Fintype (Pt P)] in
theorem moves_bumped (ok : P.Ok) (a) (y : Draw P × Rest P) : Moves tab (2 ^ 33 + (2 * nvHide P + (2 * nvHide P + (148 +
    (keys P + 3 * (2 ^ 33 + 148 + 2 * nvHide P)))))) fun v => .pure (body s w J D (picked D v).2 (bumped s w D j p a y v) v) := by
  have two (o : Fin (2 ^ 32) × P.G.Chal) : Moves tab (2 * nvHide P + (2 * nvHide P + (148 + (keys P + 3 * (2 ^ 33 + 148 + 2 * nvHide P)))))
      fun v => .pure (body s w J D o.2 (nudge p (a + (mk D w s o.2 y.1 v).arg j) y.1, y.2) v) :=
    have n : Narrow tab (2 * nvHide P) (mk D w s o.2 y.1) := narrow_made (some ∘ D) s w ((1, 0), y.1) 0 o.2
    Moves.look (n.map fun m => a + m.arg j) (F := fun t v => .pure (body s w J D o.2 (nudge p t y.1, y.2) v))
      fun t => moves_body s w J D ok o.2 (nudge p t y.1, y.2)
  have n : Narrow tab (2 ^ 33) (picked (P := P) D) := (narrow_found (P := P) (D 4)).map fun o => o.getD ((0 : Fin (2 ^ 32)), 0)
  exact Moves.look n two
theorem moves_ahead (ok : P.Ok) (x) : Moves tab (npHide P) (ahead' s w J j p x) := by
  refine Moves.draw _ fun D => moves_patch (places D) (F := fun v => (unif (Draw P × Rest P)).map fun y =>
    let u₀ := hi (D 0) (num (addr P j)) x.1 v; body s w J D (picked D u₀).2 (bumped s w D j p x.2 y u₀) u₀) (Moves.drawMap _ fun y => ?_)
  have d : Det tab 1 (hi (P := P) (D 0) (num (addr P j)) x.1) := det_hi ..
  refine (Moves.after local_tab d (moves_bumped s w J D j p ok x.2 y)).mono ?_
  have : keys P ≤ nvHide P := by unfold nvHide; omega
  unfold npHide; omega
omit [Fintype (Pt P)] in
theorem lo_ne {v : Ω P} {k x y z} (h : tab (lo k x y v) z ≠ tab v z) : ∃ b a, z = .inr (.inl (k, b, a)) ∧
    (x = (if b then a else (v.2.1 k).symm a) ∨ y = if b then v.2.1 k a else a) := by
  rcases z with z | ⟨k', b, a⟩ | z
  · exact (h rfl).elim
  · by_cases e : k' = k
    · subst e
      refine ⟨b, a, rfl, by_contra fun c => h ?_⟩
      rw [not_or] at c
      cases b <;> simp only [tab, lo, update_self, Core.both] at c ⊢
      · simp at c ⊢
        rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.swap_apply_of_ne_of_ne]
        exacts [fun e => c.1 (by rw [e, Equiv.symm_apply_apply]), Ne.symm c.2]
      · simp at c ⊢
        exact Equiv.swap_apply_of_ne_of_ne (fun e => c.1 ((v.2.1 _).injective e).symm) (Ne.symm c.2)
    · exact (h (by simp only [tab, lo, update_of_ne e])).elim
  · exact (h rfl).elim
omit [Fintype (Pt P)] in
theorem rare_sw (v : Ω P) (z) : mean (unif (Blk × Blk)) (fun x => mean ((unif Blk).map (sw x.1 x.2)) fun ρ =>
    ind (tab (v * ρ) z ≠ tab v z)) ≤ .ofReal (2 / 2 ^ 256) := by
  have pt (y : Blk) : mean (unif Blk) (fun a => ind (a = y)) ≤ 1 / 2 ^ 128 :=
    mean_shift id Equiv.addRight (fun _ _ => rfl) y
  simp only [mean_map, mul_sw, mean_unif_prod]
  by_cases e : ∃ k b a, z = .inr (.inl (k, b, a))
  · obtain ⟨k₀, b, a, rfl⟩ := e
    calc _ ≤ mean (unif Blk) fun k => (1 / 2 ^ 128 + 1 / 2 ^ 128) * ind (k = k₀) := mean_mono _ fun k _ => by
          by_cases e : k = k₀
          · subst e
            rw [ind_pos rfl, mul_one]
            refine le_trans (mean_mono _ fun x _ => (mean_unif_equiv (v.2.1 k) fun t =>
              ind (tab (lo k x t v) _ ≠ tab v _)).le.trans ((mean_mono _ fun t _ => (ind_mono fun h => ?_).trans (ind_or_le
                (x = if b then a else (v.2.1 k).symm a) (t = if b then v.2.1 k a else a))).trans ?_))
              ((mean_add_const _ (fun x => ind (x = if b then a else (v.2.1 k).symm a)) (1 / 2 ^ 128)).le.trans (add_le_add (pt _) le_rfl))
            · obtain ⟨b', a', e, h⟩ := lo_ne h
              cases e; exact h
            · rw [mean_add, mean_const]; exact add_le_add le_rfl (pt _)
          · refine (mean_le _ fun x _ => mean_le _ fun t _ => (ind_neg fun h => ?_).le).trans zero_le
            obtain ⟨b', a', e', -⟩ := lo_ne h
            cases e'; exact e rfl
      _ ≤ (1 / 2 ^ 128 + 1 / 2 ^ 128) * (1 / 2 ^ 128) := by rw [mean_mul]; exact mul_le_mul_right (pt _) _
      _ = _ := by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ← two_mul, mul_assoc,
          one_div, ← ENNReal.mul_inv (by simp) (by simp), ← pow_add, div_eq_mul_inv]
  · refine (mean_le _ fun k _ => mean_le _ fun x _ => mean_le _ fun t _ => (ind_neg fun h => ?_).le).trans zero_le
    obtain ⟨b', a', e', -⟩ := lo_ne h
    exact e ⟨_, _, _, e'⟩

omit [Fintype (Pt P)] in
theorem slots : Slots := by
  intro P _ G RG _ side wit pl j q d h n ok ex _ _ plays
  set ε := √(Core.work (j * q) d (h + n * npHide P : ℕ) * n / 2 ^ 256)
  have main (J : Finset (Slot P)) : |wins side tab (serving wit (dig 5 5)) pl - wins side tab (serving wit (slotH J)) pl| ≤ 2 * J.card * ε := by
    induction J using Finset.induction_on_max_value rank with
    | empty => simp [show slotH (P := P) ∅ = dig 5 5 from funext₃ fun s w u => slot_empty s w u]
    | insert a J ha rk ih =>
      obtain ⟨p, hp⟩ := arg_shift ex a
      have := Moves.step G (Z P) P.St _ _ (Ω P) RG (V P) side tab (unif (Blk × Blk)) (fun x => (unif Blk).map (sw x.1 x.2))
        (fun s => (wit s).isSome) (fun s => ahead' s ((wit s).getD 0) J a p) bare pl j q d h n (npHide P) (2 / 2 ^ 256) (by positivity)
        local_tab (fun s x => moves_ahead _ _ _ _ _ ok x) (fun s => (moves_bare s).mono (by unfold npHide; omega)) plays rare_sw
      simp only [left_eq _ _ _ _ _ _ hp, right_eq _ _ _ _ _ _ hp ok ha rk, ← serving_eq] at this
      refine (abs_sub_le _ _ _).trans ((add_le_add ih (this.trans (?_ : _ ≤ 2 * ε))).trans_eq (by rw [card_insert_of_notMem ha]; push_cast; ring))
      have W : 0 ≤ Core.work (j * q) d (h + n * npHide P : ℕ) := sq_nonneg _
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      have : 0 ≤ Core.work (j * q) d (h + n * npHide P : ℕ) * n / 2 ^ 256 := by positivity
      calc _ = 2 * (Core.work (j * q) d (h + n * npHide P : ℕ) * n / 2 ^ 256) := by ring
        _ ≤ _ := by linarith
  simpa only [card_univ, card_Slot] using main univ
end Vrf.Vole.Cipher
