import Validator.ValidatorProofs.Inner
/-! The switch; the whole inner level. -/
open Finset Module Polynomial BlockRowFolds
open scoped Classical NNReal
set_option linter.deprecated false
namespace ByteValidator.SealLevels
open XP _root_.Seal
variable {v M : Lv} {h : Fine v} {X : Type} [Fintype X] {R : ℕ}
theorem sum_κ {k} (κ : X ≃ Fin (2 ^ R) × Fin k) (f : ℕ → ℕ → F) : ∑ x, f (κ x).1 (κ x).2 = ∑ J ∈ range (k * 2 ^ R), f (J / k) (J % k) := by
  rw [κ.sum_comp fun z => f z.1 z.2, Fintype.sum_prod_type, sum_mul_range, sum_range]
  exact sum_congr rfl fun r _ => (sum_range fun I => f r I).symm.trans (sum_congr rfl fun I m => by rw [div_of (mem_range.1 m), mod_of (mem_range.1 m)])
theorem firstW_sum {J : Type} [Fintype J] (q n) (es : J → F) (Ψ : J → X → F) (sg : V) (m) (T : X → F) :
    (∑ i ∈ range m, sg[i]! • firstW q n es Ψ i) T = ∑ i ∈ range m, sg[i]! * ∑ x, (∑ j, es j * Ψ j x ^ q ^ (n - i)) * T x := by
  simp [firstW, LinearMap.sum_apply]
theorem list_sum (f : ℕ → F) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, list_sum f n, sum_range_succ]; simp
theorem aeval_XB (x : F) (c) : aeval x (XB c) = aeval x (Xp c) := aeval_map_algebraMap _ _ _
include h in
theorem cmp_XB (c u) : (spl v.lm).cmp (XB c) u = if c % 2 ^ v.lm = Nat.ofBits u then XB (c / 2 ^ v.lm) else 0 := by
  have l := Nat.mod_lt c (Nat.two_pow_pos v.lm)
  have e : XB c = aeval (spl v.lm).sg (XB (c / 2 ^ v.lm)) * ((spl v.lm).b ((cubeE _).symm ⟨_, l⟩) : B32[X]) := by
    rw [spl_b, show Nat.ofBits ((cubeE _).symm ⟨_, l⟩) = c % 2 ^ v.lm from congrArg Fin.val ((cubeE _).apply_symm_apply _), ← comp_eq_aeval,
      mul_comm, show (spl v.lm).sg = (sP v.lm).map _ from rfl, ← map_comp, ← Polynomial.map_mul, ← Xp_split _ l, Nat.div_add_mod]
  rw [e]
  refine (BlockRowProofs.cmp_semi (lvl v h) _ _ u).trans ?_
  rw [BlockRowProofs.cmp_b (lvl v h), Pi.single_apply, mul_ite, mul_one, mul_zero]
  exact if_congr ((Equiv.eq_symm_apply _).trans (Fin.ext_iff.trans eq_comm)) rfl rfl
theorem left_zero (o : (lvl v h).End) {t} (x : Fin t → B32) (γ) : o.left x γ 0 = 0 := by
  have : ∀ u, (lvl v h).σ.cmp 0 u = 0 := fun u => by simpa using BlockRowProofs.cmp_semi (lvl v h) 0 0 u
  simp [Lvl.End.left, this]
theorem left_XB {x a} {o : (lvl v h).End} (tr : TR x a o) (q : V) (n0 : ℕ) (qs : List ℕ) (c) :
    o.left (fun i : Fin v.t => omB qs[i.1]!) (fun z => q[Sum.elim (n0 + ·.1) (·.1) z]!) (XB c) = ((⟨1, a.2.2.2[0]!, v.lm⟩ ::
      ((List.range v.t3).map (fun s => (⟨q[n0 + s]!, x[1 + s]!, 0⟩ : Eqn)) ++ (List.range v.t).map fun i => ⟨q[i]!, om qs[i]!, 0⟩)).map
      fun E => E.wt a.1 c).sum := by
  simp only [Lvl.End.left, List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_map, list_sum, Function.comp_def, Eqn.wt,
    sum_range, tr.χ, tr.ζ, tr.y, aeval_XB, Sum.elim_inl, Sum.elim_inr, cmp_XB (h := h), eqw_A o.out.1, pow_zero, Nat.div_one, one_mul]
  refine congrArg₂ _ ((sum_ofBits v.lm fun u => eqN _ _ u * aeval _ (if c % 2 ^ v.lm = u then _ else 0)).trans ?_)
    (congrArg₂ _ (sum_congr rfl fun _ _ => by simp [eqN, tenN]) (sum_congr rfl fun i _ => ?_))
  · rw [sum_eq_single_of_mem _ (mem_range.2 (Nat.mod_lt c (Nat.two_pow_pos _))) fun u _ n => by rw [if_neg n.symm, map_zero, mul_zero],
      if_pos rfl, aeval_XB]
  · rw [eval_map_algebraMap, ← aeval_algebraMap_apply, eqN, tenN, prod_range_zero, one_mul]; rfl
def nw (v : Lv) : ℕ := (v.k + 4 * 2 ^ v.lm + 8) / 4
variable (v) (κ : X ≃ Fin (2 ^ R) × Fin M.k)
/-- Cell j of word number J holds the coefficient of X_(4J + j). -/
noncomputable def bas (j : Fin 4) (x : X) : B32[X] := if M.k * (κ x).1 + (κ x).2 < nw v then XB (4 * (M.k * (κ x).1 + (κ x).2) + j) else 0
variable {v}
omit [Fintype X] in
theorem bas_deg (j x) : (bas v κ j x).degree < (lvl v h).N₁ := by
  rw [bas]; split
  · refine XB_lt ?_
    show _ < v.k + finrank B32 F * 2 ^ v.lm + 9 - 1
    rw [rank32]; unfold nw at *; omega
  · exact degree_zero.trans_lt (WithBot.bot_lt_coe _)
noncomputable def orc (v : Lv) (U : Orc) (x : B32) (b : Cube 4) : F := if Nat.ofBits b < v.w then word v.w (colsOf v U (pos x)) (Nat.ofBits b) else 0
theorem fold_orc (w : v.w ≤ 16) (U) (Y : Fin 4 → F) {q} (l : q < 2 ^ 32) : FoldTowerTests.foldAll true Y (orc v U (omB q)) =
    ByteValidator.sum v.w fun r => (eqt ((Array.ofFn Y)[·]!) 1 4)[r]! * word v.w (colsOf v U q) r := by
  rw [FoldTowerTests.foldAll_eq, sum_eq]
  refine (sum_congr rfl fun b _ => congrArg (· * _) (eqw_A Y b)).trans ((sum_ofBits 4 fun r => eqN _ 4 r * if r < v.w then word v.w
    (colsOf v U (pos (omB q))) r else 0).trans ((sum_subset (range_subset_range.2 w) fun r _ n => ?_).symm.trans (sum_congr rfl fun r m => ?_)))
  · rw [if_neg (by simpa using n), mul_zero]
  · rw [if_pos (mem_range.1 m), pos_om l, eqt_N _ ((mem_range.1 m).trans_le w)]
theorem sim_hand {εq : ℝ≥0} (hq : εq + 1 / Fintype.card F ≤ 2 ^ v.gq / 2 ^ 133) (w : v.w ≤ 16) (fit : nw v ≤ M.k * 2 ^ R) {Us : List Orc} {U U' : Orc}
    {x a} {o : (lvl v h).End} (tr : TR x a o) (Y : Fin 4 → F) :
    SimAt (Us ++ [U] ++ [U']) ((toX v).hand (toX M) Us.length (eqt ((Array.ofFn Y)[·]!) 1 4) a.1 a.2.1 x a.2.2.1 a.2.2.2)
      ((handOn o (fun x => FoldTowerTests.foldAll true Y (orc v U x)) εq (fun (q : Fin v.t → Hf) i => draw v.n (q i)) 2 (fun j : Fin 4 => THS[j.1]!) (bas v κ)).bind
        fun c => .done (∀ i, draw v.n (c.1 i) ∈ Dom v.n, c.2)) fun a Us' c => Us' = Us ++ [U] ++ [U'] ∧ CR κ M.lm a c := by
  have n0 : 0 < v.n := Nat.zero_lt_of_lt h.n.1
  rw [XL.hand, handOn, PolyMultLevels.Proto.bind]
  refine .round (fun c => (fun i => hf (.ofFn c) v.t i, fun z => (Array.ofFn c)[Sum.elim (v.t + (v.t + 1) / 2 + ·.1) (·.1) z]!)) hq
    (fun E => (PolyMultLevels.Pr_mono fun _ u => u.2).trans (Pr_halves (Nat.le_add_right _ _) (by rintro (a | a) (b | b) e <;> simp at e ⊢ <;> omega)
      (by rintro (a | a) <;> simp [toX]; omega) E).le) fun c _ => .cols fun cs hc => ?_
  generalize Array.ofFn c = q at *
  rw [List.getElem?_append_left (by simp)] at hc
  obtain rfl := cols_get (v := v) hc
  have p : (fun i : Fin v.t => draw v.n (hf q v.t i)) = fun i => omB (pts q v.t v.t v.n)[i.1]! := funext fun i => by rw [pts_get _ _ _ i.2]; rfl
  rw [PolyMultLevels.Proto.bind_assoc]
  refine (sim_switch 2 32 _ _ _ _ card32 ?_).bindAt fun s c e => .pure ⟨rfl, fun i => draw_mem n0 _, e.1, fun eY y g => ?_⟩
  · rw [p, Lvl.End.right, tr.ζ, tr.g, dot_Xt', sum_eq, sum_eq, sum_range, sum_range, rank32]
    refine congrArg _ (congrArg₂ _ (sum_congr rfl fun (s : Fin v.t3) _ => congrArg _ ?_) (sum_congr rfl fun (i : Fin v.t) _ => congrArg _ ?_))
    · simp only [sum_eq, conj_eq, lam_eq tr.Z, tr.χ, tr.p]
    · have l : (pts q v.t v.t v.n)[i.1]! < 2 ^ 32 := by rw [pts_get _ _ _ i.2]; exact (Nat.mod_lt _ n0).trans_le (h.n.2.trans (by norm_num))
      rw [trB_eq, lam_eq tr.Z, fold_orc w U Y l, show ((pts q (toX v).t (toX v).t (toX v).N).map (colsOf v U))[i.1]! =
        colsOf v U (pts q v.t v.t v.n)[i.1]! by simp [pts, toX]; rfl]
      rfl
  · refine Eq.trans ?_ (evUp_eq (nw := nw v) (fun E m => ?_) _ _ _ _ _).symm
    · show c.1 _ = _
      rw [e.2, firstW_sum, rank32, card32, p]
      refine sum_congr rfl fun i m => congrArg _ ((sum_κ κ fun r I => (∑ j : Fin 4, THS[j.1]! * o.left _ _ (if M.k * r + I < nw v then
        XB (4 * (M.k * r + I) + j) else 0) ^ (2 ^ 32) ^ (4 - i)) * cellT M.lm eY y g r I).trans
        ((sum_subset (range_subset_range.2 fit) fun J _ n => ?_).symm.trans (sum_congr rfl fun J m => ?_)))
      · simp only [Nat.div_add_mod, if_neg (show ¬ J < nw v by simpa using n), left_zero]
        rw [zero_pow (by positivity)]; simp
      · simp only [Nat.div_add_mod, if_pos (mem_range.1 m), left_XB tr, sum_range (n := 4)]; rfl
    · have := Nat.two_pow_pos v.lm
      simp only [List.mem_cons, List.mem_append, List.mem_map] at m
      rcases m with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp only [nw, toX] <;> omega
end ByteValidator.SealLevels
