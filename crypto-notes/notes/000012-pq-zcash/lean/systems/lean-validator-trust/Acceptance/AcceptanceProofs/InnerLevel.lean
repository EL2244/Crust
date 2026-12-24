import Acceptance.AcceptanceProofs.LastLevel
import Validator.ValidatorProofs.InnerSound
/-! An inner level accepts every table. -/
open Finset Module Polynomial BlockRowFolds
open scoped Classical NNReal
set_option linter.deprecated false
namespace ByteValidator.SealLevels
open XP _root_.Seal
variable {v M : Lv} {h : Fine v} {X β : Type} [Fintype X] {R : ℕ} {Us : List Tr} {co : V} {Z : β → List Tr → Prop}
theorem cz_folds (s : Small v) (n m) : ∀ i (vl sl : V) (z : (code v h).Pts 7 (n + 1)) a s w c (K : _ → XP β) good,
    (∀ p : Fin 7, vl[p.1]! = a p) → (∀ p : Fin 7, sl[p.1]! = s p) → (∀ (p : Fin 7) j, (z p).1 j = co[p * (toX v).sc + (i + j)]!) →
    (∀ Y (x vl' : V) c' (χ : Fin v.t3 → ZZ) a' ω, (∀ p : Fin 7, vl'[p.1]! = a' p) → (∀ j, (χ j : F) = x[1 + j.1]!) → (∀ g, ω g = w fun b => PolyMultLevels.eqw Y b • g) →
      ((lvl v h).tail 0 (fun t => (z t).2) a' (ω, c') χ).Complete (fun o => good (Y, o)) → Cz Z Us 0 (K (List.ofFn Y, x, vl', c')) m) →
    ((lvl v h).run 0 0 0 z a s w c).Complete good → ∃ u : V, u.size = 2 ∧ ∀ σ, Cz Z Us σ (((toX v).folds co n i u vl sl c).bind K) (16 + (25 * n + m)) := by
  induction n with
  | zero =>
    rintro i vl sl z a _ w c K good ha hs hz H ⟨u, k⟩
    refine ⟨#[u.1, u.2], rfl, fun σ => .round ⟨s.g.1, (by have := s.n; omega : 1 + v.t3 < 1022), le_rfl⟩ fun x _ o => ?_⟩
    have k := (PolyMultLevels.Proto.complete_bind _ _).1 (k (x[0]!, fun j => toZ x[1 + j.1]!))
    rw [show (lvl v h).nextVal u c _ = _ from next_eq #[u.1, u.2] c x[0]!] at k
    rw [XP.bind, Nat.mul_zero, Nat.zero_add]
    refine H ![x[0]!] x _ _ _ _ _ (move_eq ha hs fun p => hz p 0) (fun j => toZ_off o (by simp) (by simp [toX])) (fun g => ?_) k
    exact Eq.trans (congrArg (FoldTowerTests.foldW true x[0]! w) (funext fun b => by simp [PolyMultLevels.eqw])) (foldW_eq x[0]! w ![] g)
  | succ n ih =>
    rintro i vl sl z a _ w c K good ha hs hz H ⟨u, k⟩
    refine ⟨#[u.1, u.2], rfl, fun σ => .round ⟨s.g.1, by decide⟩ fun x _ _ => ?_⟩
    obtain ⟨s', k⟩ := k x[0]!
    obtain ⟨sl', l, rfl⟩ := onto_fn s'
    have k := (PolyMultLevels.Proto.complete_bind _ _).1 k
    rw [show (lvl v h).nextVal u c _ = _ from next_eq #[u.1, u.2] c x[0]!] at k
    obtain ⟨u', e, t⟩ := ih (i + 1) _ sl' _ _ _ _ _ (fun r => K (x[0]! :: r.1, r.2)) _ (move_eq ha hs fun p => hz p 0) (fun _ => rfl)
      (fun p j => (hz p j.succ).trans (by rw [Fin.val_succ, Nat.add_right_comm i 1 j, Nat.add_assoc i])) (fun Y x' vl' c' χ a' ω h1 h2 h3 h4 => by
        have := H (Fin.cons x[0]! Y) x' vl' c' χ a' ω h1 h2 (fun g => (h3 g).trans (foldW_eq _ w Y g)) h4
        rw [List.ofFn_succ] at this
        exact this) k
    refine Cz.le (n := 2 + (7 + (16 + (25 * n + m)))) (.send u' e (.send sl' l ?_)) (by omega)
    rw [XP.bind_assoc]
    exact t _
theorem cp_tail (s : Small v) {x eY vl : V} {c ev} {z : Fin 7 → Fin (v.lm + lg v.H) → F} {a ω} {χ : Fin v.t3 → ZZ} {W}
    (ha : ∀ p : Fin 7, vl[p.1]! = a p) (hz : ∀ p b, z p b = co[p * (toX v).sc + 4 + b]!) (hχ : ∀ j, (χ j : F) = x[1 + j.1]!)
    (hω : ∀ y g, ω (rowT v y g) = ev eY y g) (k : ((lvl v h).tail 0 z a (ω, c) χ).Complete fun o => o.Test ∧ ∃ G, o.Eqs G ∧ o.pass W G = univ) :
    Cp ((toX v).tail co eY vl c ev) (4 * v.t3 + (16 + (18 * v.lm + (v.H + (16 + 0))))) fun t => ∃ o : (lvl v h).End, TR x t o ∧ ∃ G, o.Eqs G ∧ o.pass W G = univ := by
  obtain ⟨p, k⟩ := k
  obtain ⟨fc, l, e⟩ : ∃ fc : V, fc.size = 4 * v.t3 ∧ ∀ j : Fin v.t3, ∀ i < 4, p j i = fc[4 * j.1 + i]! :=
    ⟨tab (4 * v.t3) fun i => if u : i / 4 < v.t3 then p ⟨_, u⟩ (i % 4) else 0, tab_size _ _, fun j i u => by
      rw [tab_get _ (by omega), dif_pos (by omega)]; exact congrArg₂ p (Fin.ext (div_of u).symm) (mod_of u).symm⟩
  refine .send fc l (.round (by decide) fun γ _ _ => (cs_sums _ _ (by rw [dot_eq, sum_range]; simp only [ha]) _
    ((PolyMultLevels.Proto.complete_bind _ _).1 (k fun t => γ[t.1]!))).bind ?_)
  rintro _ ⟨o, ⟨rfl, e2⟩, hh, k⟩
  obtain ⟨g, sg, rfl⟩ := onto_nv hh
  refine .send g sg (.test (beq_iff_eq.2 (Eq.trans (Eq.symm ?_) (k (toZ 0, 0)).1)) (.round ⟨s.g.2.1, by decide⟩ fun zz _ u => ?_))
  · show o.2.1 (nv v.H _) = _
    rw [e2]
    refine (part_eq _ o.1 g).trans ?_
    rw [sum_eq, sum_range, LinearMap.add_apply, LinearMap.sum_apply, hω]
    exact congrArg _ (sum_congr rfl fun p _ => congrArg _ (ext_eq (hz p) _ _))
  obtain ⟨k1, G, k2, k3⟩ := k (toZ zz[0]!, novE 9 fun i => zz[1 + i.1]!)
  refine .pure ⟨⟨(ω, c), fun j => χ j, fun j i => fc[4 * j.1 + i]!, o, _, toZ zz[0]!, _⟩, ⟨k1, rfl, rfl, fun _ _ => rfl, toZ_off u le_rfl one_pos,
    (poly_novE _).trans (nv_congr fun i l => ofFn_get _ l), hχ⟩, G, ⟨k2.1, k2.2.1, fun j => (k2.2.2 j).trans (sum_congr rfl fun i m => ?_)⟩, k3⟩
  exact congrArg (fun y => conj B32 _ (_ * y)) (e j i (rank32 ▸ mem_range.1 m))
variable (κ : X ≃ Fin (2 ^ R) × Fin M.k)
theorem cp_hand (s : Small v) (fit : nw v ≤ M.k * 2 ^ R) {U t'} {x a eY} {o : (lvl v h).End} (tr : TR x a o) {W ψ}
    (hW : ∀ q, W (omB q) = ByteValidator.sum v.w fun r => eY[r]! * word v.w ((tree v (Us.length + 1) U).at q) r)
    (k : (handOn o W 0 (fun (q : Fin v.t → Hf) i => draw v.n (q i)) 2 (fun j : Fin 4 => THS[j.1]!) (bas v κ)).Complete fun c => c.2.1 ψ = c.2.2) :
    CpAt (Us ++ [tree v (Us.length + 1) U] ++ [t']) ((toX v).hand (toX M) Us.length eY a.1 a.2.1 x a.2.2.1 a.2.2.2) (16 + (116 * v.t + (17 * 2 + 0)))
      fun a => ∃ c, CR κ M.lm a c ∧ c.2.1 ψ = c.2.2 := by
  have n0 : 0 < v.n := Nat.zero_lt_of_lt h.n.1
  refine .round ⟨s.g.2.2, (by have := s.n; omega : v.t + (v.t + 1) / 2 + v.t3 < 1022), Nat.zero_le _⟩ fun q _ _ => ?_
  have k := (PolyMultLevels.Proto.complete_bind _ _).1 (k (fun i => hf q v.t i, fun z => q[Sum.elim (v.t + (v.t + 1) / 2 + ·.1) (·.1) z]!))
  dsimp only at k
  have p : (fun i : Fin v.t => draw v.n (hf q v.t i)) = fun i => omB (pts q v.t v.t v.n)[i.1]! := funext fun i => by rw [pts_get _ _ _ i.2]; rfl
  rw [show 116 * v.t = 116 * (pts q v.t v.t v.n).length by rw [pts_len]]
  refine CpAt.cols (t := tree v (Us.length + 1) U) (by simp) (List.forall_mem_map.2 fun _ _ => Nat.mod_lt _ n0) ?_
  refine (cs_switch 2 32 _ _ _ _ card32 ?_ _ k _).bind fun s ⟨c, e, k⟩ => .pure ⟨(True, c), ⟨trivial, e.1, fun eY y g => ?_⟩, k⟩
  · rw [p, Lvl.End.right, tr.ζ, tr.g, dot_Xt', sum_eq, sum_eq, sum_range, sum_range, rank32]
    refine congrArg _ (congrArg₂ _ (sum_congr rfl fun (s : Fin v.t3) _ => congrArg _ ?_) (sum_congr rfl fun (i : Fin v.t) _ => congrArg _ ?_))
    · simp only [sum_eq, conj_eq, lam_eq tr.Z, tr.χ, tr.p]
    · rw [trB_eq, lam_eq tr.Z, hW, show ((pts q (toX v).t (toX v).t (toX v).N).map (tree v (Us.length + 1) U).at)[i.1]! =
        (tree v (Us.length + 1) U).at (pts q v.t v.t v.n)[i.1]! by simp [pts, toX]; rfl]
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
theorem span_ex (w : M.w ≤ 2 ^ R) (fit : v.k + 4 * 2 ^ v.lm + 8 ≤ 4 * (M.w * M.k)) {G : B32[X]} (d : G.degree < (lvl v h).N₁) :
    ∃ ψ : X → F, (∀ y, M.w ≤ (κ y).1 → ψ y = 0) ∧ readG x4 (bas v κ) ψ = G := by
  obtain ⟨n, e⟩ : 2 ^ 2 ∣ v.k := (pow_dvd_pow 2 h.lm).mul_right _
  have d : G.degree < (4 * nw v : ℕ) := d.trans_eq (congrArg Nat.cast (by
    show v.k + finrank B32 F * 2 ^ v.lm + 9 - 1 = _
    rw [rank32, nw]; omega))
  have := Nat.mul_le_mul_right M.k w
  refine ⟨fun y => ∑ j : Fin 4, cf B32 (4 * (M.k * (κ y).1 + (κ y).2) + j) G • x4 j, fun y u => sum_eq_zero fun j _ => ?_, ?_⟩
  · have := Nat.mul_le_mul_right M.k u
    rw [cf_ge d (by rw [nw, Nat.mul_comm M.k]; omega), zero_smul]
  have u : ∑ J ∈ range (M.k * 2 ^ R), ∑ j : Fin 4, cf B32 (4 * J + j) G • (if J < nw v then XB (4 * J + j) else 0) = G := by
    rw [← sum_subset (range_subset_range.2 (by rw [nw, Nat.mul_comm M.k]; omega : nw v ≤ M.k * 2 ^ R)) fun J _ n => by simp [show ¬ J < nw v by simpa using n]]
    refine Eq.trans ?_ (nov_expand d).symm
    rw [sum_mul_range]
    exact sum_congr rfl fun J m => by simp only [if_pos (mem_range.1 m), sum_range, smul_eq_C_mul]
  refine Eq.trans ?_ u
  rw [readG, sum_comm, sum_mul_range, sum_range]
  simp only [Basis.repr_sum_self, sum_range (n := M.k)]
  exact (κ.sum_comp fun z => ∑ j : Fin 4, cf B32 (4 * (M.k * z.1 + z.2) + j) G • if M.k * z.1 + z.2 < nw v then XB (4 * (M.k * z.1 + z.2) + j) else 0).trans
    (Fintype.sum_prod_type _)
noncomputable def rowU (h : Fine v) (T : FoldTowerTests.Tab 4 (code v h).Row) (q r : ℕ) : F :=
  if l : r < 2 ^ 4 then ((code v h).poly (T ((cubeE 4).symm ⟨r, l⟩))).eval (om q) else 0
theorem fold_tree (w : v.w ≤ 16) {T : FoldTowerTests.Tab 4 (code v h).Row} (hT : ∀ b I, v.w ≤ Nat.ofBits b → T b I = 0) (Y l q) :
    (FoldTowerTests.foldAll true Y fun b => ((code v h).poly (T b)).eval (algebraMap B32 F (omB q))) =
      ByteValidator.sum v.w fun r => (eqt ((Array.ofFn Y)[·]!) 1 4)[r]! * word v.w ((tree v l (rowU h T)).at q) r := by
  rw [FoldTowerTests.foldAll_eq, sum_eq]
  refine (sum_congr rfl fun b _ => congrArg₂ (· * ·) (eqw_A Y b) ?_).trans ((sum_ofBits 4 fun r => eqN _ 4 r * rowU h T q r).trans
    ((sum_subset (range_subset_range.2 w) fun r l n => ?_).symm.trans (sum_congr rfl fun r m => ?_)))
  · exact ((dif_pos (Nat.ofBits_lt_two_pow b)).trans (congrArg (fun b => ((code v h).poly (T b)).eval (om q)) ((cubeE 4).symm_apply_apply b))).symm
  · rw [show rowU h T q r = _ from dif_pos (mem_range.1 l), code_poly v h (a := 0) fun I => (hT _ I ((by simpa using n : v.w ≤ r).trans_eq
      (congrArg Fin.val ((cubeE 4).apply_symm_apply ⟨r, mem_range.1 l⟩)).symm)).symm]
    simp [nv]
  · rw [tree_word _ _ _ _ (mem_range.1 m), eqt_N _ ((mem_range.1 m).trans_le w)]
theorem inner_done (s : Small v) (w : v.w ≤ 16) (np : M.w ≤ 2 ^ R) (fit : v.k + 4 * 2 ^ v.lm + 8 ≤ 4 * (M.w * M.k)) (h : Fine v) {x n} (hup : RunsC M κ x n) :
    RunsC v (innκ v) (fun j cl => (toX v).inner (toX M) j cl (x (j + 1))) (n + 7000) := by
  intro Us cl φ m σ Z hZ hφ hcl hσ
  have n0 : 0 < v.n := Nat.zero_lt_of_lt h.n.1
  have := s.n
  have : lg v.H ≤ 8 := lg_le' s.n.2.2.2.2
  let T : FoldTowerTests.Tab 4 (code v h).Row := fun b I => φ (b, I)
  refine Cz.le (n := 32 + (16 + (7 + (7 + (m + (2 + (16 + (25 * 3 + (4 * v.t3 + (16 + (18 * v.lm + (v.H + (16 + 0)))) +
    (16 + (116 * v.t + (17 * 2 + 0)) + n)))))))))) ?_ (by omega)
  refine .root (tree v (Us.length + 1) (rowU h T)) rfl hσ (tree_ok h _ _) (.round ⟨s.g.1, (by omega : 7 * (4 + (v.lm + lg v.H)) < 1022), Nat.zero_le _⟩ fun co _ _ => ?_)
  let z : (code v h).Pts 7 4 := fun p => (fun j => co[p * (toX v).sc + (0 + j)]!, fun b => co[p * (toX v).sc + 4 + b]!)
  obtain ⟨vl, s1, e1⟩ := onto_fn fun t => (code v h).val (z t) T
  obtain ⟨sl, s2, e2⟩ := onto_fn fun t => (code v h).val ((code v h).rest z t) (FoldTowerTests.slope true T)
  refine .send vl s1 (.send sl s2 (.bind (hcl _) le_rfl ?_))
  rintro a σ ⟨c, ⟨-, c2, c3⟩, c4⟩ -
  have k := StageTowerChecks.run_complete (lvl v h) (by decide : 0 < 9) 0 0 0 z T (c.2.1.comp BlockRowFolds.words)
  rw [show (c.2.1.comp BlockRowFolds.words) T = a.v from c4.trans c2.symm] at k
  refine (cz_folds (h := h) s 3 _ 0 vl sl z _ _ _ _ _ _ (congrFun e1.symm) (congrFun e2.symm) (fun _ _ => rfl) (fun Y y vl' c' χ a' ω h1 h2 h3 k => ?_) k).elim
    fun u t => .send u t.1 (t.2 _)
  dsimp only
  rw [List.toArray_ofFn]
  have hω : ∀ y g, ω (rowT v y g) = a.ev (eqt ((Array.ofFn Y)[·]!) 1 4) y g := fun y g => by
    rw [h3, ← c3]
    refine congrArg c.2.1 (funext fun z => ?_)
    show PolyMultLevels.eqw Y z.1 * rowT v y g z.2 = cellT v.lm _ y g (Nat.ofBits z.1) z.2
    rw [cellT, eqt_N _ (Nat.ofBits_lt_two_pow z.1), eqw_A, rowT]
  have k := cp_tail (h := h) (co := co) (z := fun t => (z t).2) (W := fun x => FoldTowerTests.foldAll true Y ((code v h).col T x)) s h1 (fun _ _ => rfl) h2 hω k
  refine Cz.bind (k _) zero_le_one ?_
  rintro t σ ⟨o, tr, G, g1, g2⟩ hσ
  obtain ⟨ψ, p, rfl⟩ := span_ex κ np fit g1.1
  have := hup (Us ++ [tree v (Us.length + 1) (rowU h T)]) _ ψ _ σ (fun l => Z ((toX v).tree 1 (tab 10 (t.2.2.2[·]!) ++ eqt ((Array.ofFn Y)[·]!) 1 4) :: l))
    (fun t' Os _ _ _ u => (List.append_assoc Us _ _).symm ▸ hZ _ (t' :: Os) _ _ ⟨⟨rfl, rfl⟩, fun q r l => (tree_word _ _ _ _ l).trans
    ((dif_pos (l.trans_le w)).trans (congrArg _ (code_poly v h fun I => dif_pos ⟨l.trans_le w, I.2⟩)))⟩ (congrArg (· + 1) u)) p (fun t' => cp_hand κ s (by
    have := Nat.mul_le_mul_right M.k np; rw [Nat.mul_comm, nw]; omega) (t' := t') (eY := eqt ((Array.ofFn Y)[·]!) 1 4) tr (fold_tree w (fun b I => hφ (b, I)) Y _)
    (StageTowerChecks.hand_complete 0 o (fun x => FoldTowerTests.foldAll true Y fun b => ((code v h).poly (T b)).eval (algebraMap B32 F x)) _ (fun _ _ => draw_mem n0 _) rank32 x4 _
      (fun j j' => by convert x4_dual j j') _ ψ g1 g2)) hσ
  rw [List.length_append] at this
  exact this.fin _
end ByteValidator.SealLevels
