import Hiding.Proofs.CoprimeTest
import Hiding.Proofs.HopInterface
import Validator.ValidatorProofs.LeafDecode
import Statements
/-! The meaning and the law of plain. -/
open Finset Polynomial ClaimLayer
open scoped Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
namespace ByteValidator
attribute [local irreducible] tab Xt wt copr noRoot kws List.range
theorem ansOf_at (a : Ans) (i : Fin 512) (h : i.1 ≠ 0) : ansOf (a.out 32704 1) i = a i := Subtype.ext (by
  show List.take 64 _ = _
  rw [List.take_append_of_le_length (by simp [out_len]; omega), ← sl, sl_out a 1 (by omega)]
  refine Eq.trans (congrArg _ (funext fun t => ?_)) (congrArg Subtype.val ((wdE 64).left_inv (a i)))
  rw [byN, show Fin.ofNat 512 _ = i from Fin.ext (by simp only [Fin.val_ofNat]; omega), show (64 * 1 + 64 * (i.1 - 1) + t.1) % 64 = t by omega]; rfl)
theorem ansOf_out (a : Ans) {n j} (h : 0 < j ∧ j + (n + 63) / 64 ≤ 512) : (ansOf (a.out 32704 1)).out n j = a.out n j := by
  unfold Ans.out; refine congrArg (List.take n ·.flatten) (List.map_congr_left fun i m => congrArg _ (ansOf_at a _ ?_))
  have := List.mem_range.1 m; simp only [Fin.val_ofNat]; omega
theorem placesS_eq (a : Ans) : placesS (a.out 32704 1) = places a := by rw [placesS, places, places, ansOf_out a (by omega)]
attribute [local irreducible] Ans.out ansOf grad Xp ClaimLayer.Mod pol
theorem noRoot_iff (M) : noRoot M = true ↔ ∀ p < 65536, (Xr F 640 + nvP 640 (M[·]!)).eval (wt p) ≠ 0 := by
  simp only [noRoot, List.all_eq_true, List.mem_range, bne_iff_ne, dot_eq, eval_add, eval_nvP, eval_map_algebraMap]
  refine forall₂_congr fun p _ => ?_
  rw [Xt_get _ _ (by decide), one_mul, sum_congr rfl fun j m => by rw [Xt_get _ _ ((mem_range.1 m).trans (by decide)), one_mul]]
theorem wlaw0 {ι : Type} [Fintype ι] {σ : ι → ℕ} (h : Function.Injective σ) {n j} (l : ∀ x, 16 * σ x + 16 ≤ n ∧ 64 * j + n ≤ 32768) (E : (ι → F) → Prop) :
    PolyMultLevels.Pr (fun a : Ans => E fun x => ckw (a.out n j) (σ x)) = PolyMultLevels.Pr E := by
  have inj : Function.Injective fun z : ι × Fin 16 => ((Fin.ofNat 512 ((64 * j + 16 * σ z.1 + z.2) / 64), Fin.ofNat 64 (64 * j + 16 * σ z.1 + z.2)) : Fin 512 × Fin 64) := by
    rintro ⟨x, t⟩ ⟨y, u⟩ e
    have := l x; have := l y
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (b := 512) (by omega)] at e
    rw [h (by omega : σ x = σ y), Fin.ext (by omega : t.1 = u.1)]
  let e : (ι × Fin 16 → Byte) ≃ (ι → F) := (Equiv.curry _ _ _).trans (.piCongrRight fun _ => kwE)
  refine Eq.trans (congrArg _ (funext fun a => congrArg E (funext fun x => congrArg phi (word_out a j (l x).1)))) ?_
  exact (Pr_inst _ _ _).trans ((Pr_slice inj fun x => E (e x)).trans (PolyMultLevels.Pr_equiv e E))
theorem wle {s n j} (l : 16 * s ≤ n ∧ 64 * j + n ≤ 32768) (e : (Fin s → F) ≃ (Fin s → F)) {E ε} {i : Fintype (Fin s → F)} (h : @ClaimLayer.Pr _ i E ≤ ε) :
    PolyMultLevels.Pr (fun a : Ans => E (e fun x => ckw (a.out n j) x)) ≤ ε :=
  (wlaw0 Fin.val_injective (fun x => by omega) fun w => E (e w)).trans_le (((Pr_inst _ i _).trans (PolyMultLevels.Pr_equiv e E)).trans_le h)
theorem few64 {S : Finset F} (h : #S ≤ 2 ^ 64) : PolyMultLevels.Pr (· ∈ S) ≤ 1 / 2 ^ 64 :=
  (PolyMultLevels.Pr_le_of_card (n := 2 ^ 64) ((card_le_card fun _ m => (@mem_filter _ _ (_) _ _).1 m |>.2).trans h)).trans (by rw [F.card]; norm_num)
theorem first_rare {n k p} (l : 16 * (k + 4) ≤ n ∧ n ≤ 1000) {S : Finset F} (h : #S ≤ 2 ^ 64) (e : ∀ x, phi x ∉ S → p x) :
    PolyMultLevels.Pr (fun a : Ans => ¬ (first4 (a.out n 1) k p).isSome) ≤ 1 / 2 ^ 128 := by
  refine (PolyMultLevels.Pr_mono fun a x => ?_).trans ((wlaw0 (σ := fun i : Fin 2 => k + i) (j := 1) (n := n) (fun _ _ e => Fin.ext (by simpa using e)) (fun x => by omega)
    fun w => w 0 ∈ S ∧ w 1 ∈ S).trans_le (((Pr_inst _ _ _).trans (PolyMultLevels.Pr_equiv (finTwoArrowEquiv F) fun w => w.1 ∈ S ∧ w.2 ∈ S)).trans_le
      ((PolyMultLevels.Pr_both (E := (· ∈ S)) (E' := (· ∈ S))).trans ((mul_le_mul (few64 h) (few64 h) (PolyMultLevels.Pr_nonneg _) (by norm_num)).trans (by norm_num)))))
  have q : ∀ i < 4, ckw (a.out n 1) (k + i) ∈ S := fun i u => by_contra fun y => x (List.find?_isSome.2
    ⟨_, List.mem_map_of_mem (List.mem_range.2 u), by rw [sl, ← word_take]; exact e _ y⟩)
  exact ⟨q 0 (by omega), q 1 (by omega)⟩
theorem grad_nv (M : V) {w : Fin 640 → F} (h : ∀ j : Fin 640, M[j.1]! = w j) : grad (fun j : Fin 640 => Xr B16 j) w = nvP 640 (M[·]!) := by
  rw [nvP, sum_range, grad]; exact sum_congr rfl fun i _ => by rw [h, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
theorem Pi_eq {M S : ℕ → F} {m} {w : Fin 640 → F} (a : Xr F 640 + nvP 640 M = m) (b : ∀ j : Fin 640, S j = w j) :
    PiOf M S = m + m * grad (fun j : Fin 640 => Xr B16 (384 + j)) w /ₘ X ^ 1024 := by rw [← a, ← funext b]; rfl
theorem mod_e : ∃ e : (Fin 640 → F) ≃ (Fin 640 → F), ∀ c, Mod (e c) = Xr F 640 + grad (fun j : Fin 640 => Xr B16 j) c :=
  LayerProofs.spec_mod _ (fun _ => Xp_deg _ _) _ ((Xp_monic _).1.map _) (natDegree_eq_of_degree_eq_some (Xp_deg _ _))
theorem root_rare : PolyMultLevels.Pr (fun a : Ans => ¬ noRoot (kws (a.out 20480 1) 640)) ≤ 1 / 2 ^ 112 := by
  obtain ⟨e, h⟩ := mod_e
  refine (PolyMultLevels.Pr_mono fun a x y => x ((noRoot_iff _).2 fun p _ => ?_)).trans ((wle (j := 1) (n := 20480) (by omega) e (plain_root (B := B16))).trans
    (by rw [card16, F.card]; norm_num))
  have := y (wtB p)
  rwa [h, grad_nv _ fun j => kws_get _ j.2] at this
theorem copr_rare (M) : PolyMultLevels.Pr (fun a : Ans => ¬ copr M (kws (a.out 10240 8) 640)) ≤ 1 / 2 ^ 111 := by
  obtain ⟨e, h⟩ := mod_e
  obtain ⟨g, k⟩ := LayerProofs.spec_gam (e fun j => M[j.1]!) (X ^ 1024) (monic_X_pow _) (by simp) (fun j : Fin 640 => Xr B16 (384 + j)) fun j => by rw [natDegree_X_pow]; exact Xp_deg _ _
  have u := plain_coprime kaB tau 0 1 (fun l => by simp [tau, Finsupp.single_apply]) (by rw [card16, F.card]; norm_num) (e fun j => M[j.1]!)
  have w := wle (j := 8) (n := 10240) (by omega) g u
  refine (PolyMultLevels.Pr_mono fun a x => ?_).trans (w.trans (by rw [card16, F.card]; norm_num))
  intro y
  refine x ((copr_iff ..).2 ?_)
  rw [Pi_eq ((congrArg (Xr F 640 + ·) (grad_nv M fun _ => rfl).symm).trans (h _).symm) fun j => kws_get (a.out 10240 8) j.2, ← k]
  exact fun q v => y q fun l => by rw [C_1, one_mul]; exact v l
namespace Tables
variable {T : Tables} (k : T.Ok) (o : T.nO ≤ 160)
include k o
theorem coin_ans (a : Ans) (i) : T.coin i (ansOf (a.out 32704 1)) = T.coin i a := by
  have := k.n
  rcases i with _ | _ | _ | _ | _ | _ | i <;> simp (disch := omega) only [coin, ansOf_out, ← placesS_eq a, placesS]
/-- **A fresh coin is refused with chance at most 2^-110.** -/
theorem plain_law (cs) : PolyMultLevels.Pr (fun a : Ans => ¬ T.plain (cs ++ [a.out 32704 1])) ≤ 1 / 2 ^ 110 := by
  have m : T.m3 ≤ 129 := by have := k.n; unfold m3; omega
  have ax : ∀ n ≤ 129, PolyMultLevels.Pr (fun a : Ans => ¬ (first4 (a.out 64 1) 0 (offAxis n)).isSome) ≤ 1 / 2 ^ 128 := fun n l =>
    first_rare (by omega) (S := (range n).image wt) (card_image_le.trans (by simp; omega)) fun x y => by simpa [offAxis] using y
  have c : PolyMultLevels.Pr (fun a : Ans => ¬ (T.coin cs.length a).isSome) ≤ 1 / 2 ^ 128 := by
    rcases cs.length with _ | _ | _ | _ | _ | _ | n
    exacts [(PolyMultLevels.Pr_false fun _ x => x rfl).trans_le (by norm_num), (PolyMultLevels.Pr_false fun _ x => x rfl).trans_le (by norm_num), ax _ (by decide), ax _ (by decide), ax _ m,
      (PolyMultLevels.Pr_mono fun a x y => x (Option.isSome_map.trans y)).trans (first_rare (by omega) (S := univ.image (Subtype.val : Sub 64 → F))
        (card_image_le.trans (card_univ.trans card64).le) fun x y => by simpa [phi_mem64] using y), (PolyMultLevels.Pr_false fun _ x => x rfl).trans_le (by norm_num)]
  refine (PolyMultLevels.Pr_mono fun a x => ?_).trans ((PolyMultLevels.Pr_or_le _ _).trans ((add_le_add c ((PolyMultLevels.Pr_or_le _ _).trans
    (add_le_add root_rare (copr_rare (kws ((ansOf cs[0]!).out 20480 1) 640))))).trans (by norm_num)))
  simp only [plain, List.length_append, List.length_singleton, Nat.add_sub_cancel, show (cs ++ [a.out 32704 1])[cs.length]! = a.out 32704 1 by simp, coin_ans k o,
    ansOf_out a (show 0 < 8 ∧ 8 + (10240 + 63) / 64 ≤ 512 by omega), Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, not_and_or, not_or, not_not, or_assoc] at x
  refine x.imp_right (.imp (fun y => ?_) fun y => ?_) <;> cases cs
  exacts [ansOf_out a (show 0 < 1 ∧ 1 + (20480 + 63) / 64 ≤ 512 by omega) ▸ y.2, (nomatch y.1), (nomatch y.1), y.2]
omit k o
/-- **Six admitted coins are plain.** -/
theorem plain_ok {cs : List Str} (l : 6 ≤ cs.length) (h : ∀ i < 6, T.plain (cs.take (i + 1)) = true) : Mk.Plain T ((T.coS cs).take T.n6) := by
  obtain _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, t⟩⟩⟩⟩⟩⟩ := cs <;> try (simp at l; done)
  have h0 := h 0 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  simp only [plain, List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil, Nat.add_sub_cancel, List.getElem!_cons_succ, List.getElem!_cons_zero,
    Bool.and_eq_true, Option.isSome_iff_exists, Nat.reduceAdd, Nat.reduceSub, zero_add, Nat.reduceBNe, Bool.true_or, Bool.false_or, and_true] at h0 h2 h3 h4 h5
  obtain ⟨w2, c2⟩ := h2; obtain ⟨w3, c3⟩ := h3; obtain ⟨w4, c4⟩ := h4; obtain ⟨⟨w5, c5⟩, h5⟩ := h5
  have n0 : ((ansOf a0).out 20480 1).length = 16 * 1280 := out_len ..
  have n1 := out_len (ansOf a1) (16 * T.nv) 1
  have n2 : w2.length = 16 * 1 := coin_len (by decide) c2
  have n3 : w3.length = 16 * 1 := coin_len (by decide) c3
  have n4 : w4.length = 16 * 1 := coin_len (by decide) c4
  have n5 : w5.length = 32 + 2 * T.nO + 10240 := coin_len (by decide) c5
  obtain ⟨co, e, e'⟩ : ∃ co, co = (ansOf a0).out 20480 1 ++ ((ansOf a1).out (16 * T.nv) 1 ++ (w2 ++ (w3 ++ (w4 ++ w5)))) ∧ co.length = T.n6 :=
    ⟨_, rfl, by simp only [List.length_append, n6]; omega⟩
  rw [show T.coS _ = co ++ (t.zipIdx 6).flatMap fun z => (T.coin z.2 (ansOf z.1)).getD [] by
    simp only [coS, List.zipIdx_cons, List.flatMap_cons, zero_add, Nat.reduceAdd, c2, c3, c4, c5, Option.getD_some, e, List.append_assoc]; rfl, List.take_left' e']
  have sk : ∀ i j, j = 1280 + (T.nv + i) → ckw co j = ckw (w2 ++ (w3 ++ (w4 ++ w5))) i := fun i j q => by rw [q, e, ckw_skip _ n0, ckw_skip _ n1]
  have ax : ∀ {y n w}, first4 y 0 (offAxis n) = some w → ∀ a < n, ckw w 0 ≠ wt a := fun c a u => by
    have := (first4_mem c).1; simp only [offAxis, List.all_eq_true, List.mem_range, bne_iff_ne] at this; exact (this a u).symm
  have M : nvP 640 ((kws ((ansOf a0).out 20480 1) 640)[·]!) = nvP 640 ((T.cn co).M[·]!) := sum_congr rfl fun j m => by
    have := mem_range.1 m; beta_reduce; rw [kws_get _ this, cn_M _ _ this, e, ckw_app _ (by omega)]
  have r := T.cn_R co
  simp only [cR, Prod.mk.injEq] at r
  obtain ⟨z, x, rfl⟩ := Option.map_eq_some_iff.1 c5
  have lz := first4_len (by rw [out_len]; omega) x
  have l0 : (((ansOf a5).out (128 + 2 * T.nO) 1).take 16).length = 16 * 1 := by simp [out_len]; omega
  refine ⟨e', ?_, ⟨?_, ?_, ?_⟩, fun p u => ?_, ?_⟩
  · rw [cTh, sk (1 + (1 + (1 + (1 + 0)))) _ (by omega), ckw_skip _ n2, ckw_skip _ n3, ckw_skip _ n4, ckw_skip _ l0, ckw_app _ (by omega)]
    simpa [ckw, phi_mem64] using (first4_mem x).1
  · rw [r.1, sk 0 (1280 + T.nv) rfl, ckw_app _ (by omega)]; exact ax c2
  · rw [r.2.1, sk (1 + 0) _ (by omega), ckw_skip _ n2, ckw_app _ (by omega)]; exact ax c3
  · rw [r.2.2, sk (1 + (1 + 0)) _ (by omega), ckw_skip _ n2, ckw_skip _ n3, ckw_app _ (by omega)]; exact ax c4
  · have := (noRoot_iff _).2 (M ▸ (noRoot_iff _).1 h0.2)
    rw [noRoot, List.all_eq_true] at this
    exact bne_iff_ne.1 (this p (List.mem_range.2 u))
  · have s : ∀ j : Fin 640, (kws ((ansOf a5).out 10240 8) 640)[j.1]! = (T.cn co).S[j.1]! := fun j => by
      rw [kws_get _ j.2, cn_S _ _ j.2, e]; simp only [← List.append_assoc]; rw [List.drop_left' (by simp only [List.length_append, List.length_drop, out_len]; omega)]
    have := (copr_iff ..).1 h5
    rwa [Pi_eq (congrArg _ M) s] at this
end Tables
end ByteValidator
#print axioms ByteValidator.Tables.plain_law
#print axioms ByteValidator.Tables.plain_ok
