import TowerProofs.ClosedStatement
import TowerProofs.BuiltBasis
import TowerProofs.SealCommitValues
/-! The seal's commitment: pinned levels, then a last level with a seeded pin, checked in clear; uniform queries on any length. -/
open Finset Polynomial Classical
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP SeededPinCounts ReferenceVerifier.VO
attribute [local irreducible] instFintypeQ
variable {Msg Cell S α : Type} [Fintype Cell] (dK : Msg → ℕ → Q)
def tr (n : ℕ) (m : Msg) : ℕ → Q := trunc n (dK m)
structure Sp (Cell S : Type) extends Lv Q Cell S where
  (r As : ℕ)
  sd : Cell → Option (Fin (r + 1) → TowerProofs.Q × TowerProofs.Q)
  qc : Cell → Option Q
theorem IOP.safe_all {ε} (e : 0 ≤ ε) {φ : Prop} (h : φ) (p : IOP Msg Cell S α) (T) : p.Safe ε (fun _ _ => φ) T := by
  induction p generalizing T with
  | coin _ k ih => simp only [IOP.Safe, ih, not_true, filter_false, card_empty, Nat.cast_zero]; positivity
  | ret => exact h
  | rej => trivial
  | send _ _ ih => exact fun _ => ih _ _
  | commit _ _ ih => exact fun _ => ih _
  | read _ _ _ ih => exact fun _ _ => ih _ _
namespace Sp
variable (L : Sp Cell S)
abbrev Y := (Fin (L.r + 1) → TowerProofs.Q × TowerProofs.Q) × (ℕ → TowerProofs.Q)
def comS (k : L.Y → IOP Msg Cell S α) : IOP Msg Cell S α := .commit 0 ((chal L.sd fun s => send 0 fun m => .ret (s, tr dK (L.c.k + L.r) m)).andThen k)
def Ag (y : L.Y) (x : ℕ) (c : ℕ → TowerProofs.Q) : Prop := (cmb XP (L.c.k + L.r) y.2).eval (om cbQ x) = ∑ i ∈ range (2 ^ L.R), zv XP id y.1 i (om cbQ x) * c i
noncomputable def last (l : ℕ) (y : L.Y) (A : ℕ → TowerProofs.Q) (v : TowerProofs.Q) : IOP Msg Cell S Unit := (qrounds (tr dK 2) L.fch L.R v).andThen fun a => .send 0 fun m => (chal L.qc .ret).andThen fun w => L.reads l (L.ps w) fun cs =>
  if (∀ z ∈ (L.ps w).zip cs, L.Ag y z.1 z.2 ∧ mle a.1 z.2 = L.c.enc z.1 (tr dK L.c.k m)) ∧ a.2 = ip L.nv (folds a.1 A) (tr dK L.c.k m) then .ret () else .rej
noncomputable def set (u : Orc TowerProofs.Q) (y : L.Y) : Finset (Fin L.c.n) := {x | ∃ c, u x = some c ∧ L.Ag y x c}
def Fit (u : Orc TowerProofs.Q) (y : L.Y) (f : ℕ → TowerProofs.Q) : Prop := #(L.set u y \ L.c.ag L.R u (trunc (2 ^ L.R * L.c.k) f)) ≤ L.r
/-- unique decoding on the points where the seeded row agrees -/
noncomputable def cand (u : Orc TowerProofs.Q) (y : L.Y) : ℕ → TowerProofs.Q := trunc (2 ^ L.R * L.c.k) (epsilon (L.Fit u y))
def Good (u : Orc TowerProofs.Q) (y : L.Y) : Prop := L.As ≤ #(L.set u y) → ∃ D, ∀ i : Fin (2 ^ L.R), ∃ P, Sol (fun x : Fin L.c.n => om cbQ x) L.c.k L.r (L.set u y) (fun x => ((u x).getD 0) i) D P
structure OK (ε : ℝ) : Prop where
  e0 : 0 ≤ ε
  c : L.c = rs cbQ L.c.n L.c.k L.nv ∧ L.c.n ≤ 2 ^ 32 ∧ L.c.k ≤ 2 ^ L.nv
  As : L.c.k + 2 * L.r + 1 ≤ L.As ∧ L.c.k + 3 * L.r ≤ L.As
  sd : Draw ε ((((2 ^ L.R : ℕ) : ℝ) / Fintype.card TowerProofs.Q) ^ (L.r + 1) * L.c.n.choose (L.c.k + 2 * L.r + 1) / (L.As - (L.r + 1)).choose (L.c.k + L.r)) L.sd
  fch : Draw ε (2 / Fintype.card TowerProofs.Q) L.fch
  qc : ∃ μ, (∀ I : Finset (Fin L.c.n), #I < L.As → (pr fun w => ∀ x ∈ L.ps w, x ∈ I) ≤ μ) ∧ Draw ε μ L.qc
variable {L} {ε : ℝ} (o : L.OK ε)
include o
theorem pt_inj : Function.Injective fun x : Fin L.c.n => om cbQ x := fun x y e => Fin.ext (om_inj cantorQ 32 le_rfl _ (x.2.trans_le o.c.2.1) _ (y.2.trans_le o.c.2.1) e)
theorem enc_eq (x : Fin L.c.n) (g) : L.c.enc x g = (cmb XP L.c.k g).eval (om cbQ x) := by
  have := x.2.trans_le o.c.2.1
  rw [cmb, eval_finset_sum]; exact sum_congr rfl fun i m => by rw [eval_C_mul, XP_om cantorQ L.nv i ((mem_range.mp m).trans_le o.c.2.2) _ this, congrArg Code.gen o.c.1]; exact congrArg _ (if_pos this)
theorem comS_safe {Φ T} {k : L.Y → IOP Msg Cell S α} (h : ∀ u y, L.Good (L.orc (T ++ [u]) T.length) y → IOP.Safe ε Φ (k y) (T ++ [u])) : IOP.Safe ε Φ (L.comS dK k) T := fun u => by
  have As := o.As
  have cnt := (Nat.cast_le (α := ℝ)).mpr (pin_basis (K := TowerProofs.Q) (AlgebraicClosure TowerProofs.Q) XP_mon (pt_inj o) (fun (i : Fin (2 ^ L.R)) x => ((L.orc (T ++ [u]) T.length x).getD 0) i) 0 L.c.k L.r L.As As.1 As.2 Function.injective_id)
  rw [Nat.cast_mul, card_pr] at cnt
  have q : 0 < Fintype.card TowerProofs.Q := Fintype.card_pos
  refine (safe_andThen _ _).mpr (safe_chal o.sd _ ((le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).mpr (le_of_mul_le_mul_right
    ((mul_right_comm _ _ _).le.trans (cnt.trans (le_of_eq ?_))) (Nat.cast_pos.mpr Fintype.card_pos))) fun s n m => h u _ fun a => by_contra fun z => n ⟨_, cmb_deg XP_mon _ (tr dK (L.c.k + L.r) m), _, a, fun x m => ?_, z⟩)
  · have : (0 : ℝ) < Fintype.card TowerProofs.Q := Nat.cast_pos.mpr q
    rw [← one_add_mul, show 1 + (2 ^ L.R - 1) = 2 ^ L.R by have := Nat.two_pow_pos L.R; omega]; simp [div_pow, mul_pow]; field_simp
  · obtain ⟨c, e, a⟩ := (mem_filter.mp m).2
    rw [Ag, sum_range] at a; simpa [e] using a
theorem last_safe {T l y} (g : L.Good (L.orc T l) y) (A v) : IOP.Safe ε (fun _ _ => ip (L.R + L.nv) A (L.cand (L.orc T l) y) = v) (L.last dK l y A v) T := by
  by_cases e : ip (L.R + L.nv) A (L.cand (L.orc T l) y) = v; exact IOP.safe_all o.e0 e _ _
  obtain ⟨μ, hq, hd⟩ := o.qc; have As := o.As
  refine Safe.andThen (φ := fun a => ∀ F, Sup L.c.k F → a.2 = ip L.nv (folds a.1 A) F → #(L.set (L.orc T l) y ∩ L.c.ag 0 (ofolds a.1 (L.orc T l)) F) < L.As) ?_ fun a z m => ?_; swap
  · by_cases c : a.2 = ip L.nv (folds a.1 A) (tr dK L.c.k m)
    · refine (safe_andThen _ _).mpr (safe_chal hd _ (hq _ (z _ (fun i hi => if_neg (by omega)) c)) fun w n => Lv.reads_safe _ fun p => ?_)
      split; swap; trivial
      next t => exact (n fun x m => have ⟨s, es⟩ := Option.ne_none_iff_exists'.mp (p x m); have := t.1 (x, s) (by rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map]; exact List.mem_map.2 ⟨x, m, by simp [es]⟩)
                  mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, s, es, this.1⟩, (Code.mem_ag _).2 ⟨_, by rw [ofolds, es]; rfl, fun ρ r => by obtain rfl : ρ = 0 := by omega
                                                                                                                                      simp only [Code.col, pow_zero, one_mul, zero_add]; exact this.2.symm⟩⟩).elim
    · exact (safe_andThen _ _).mpr (safe_chal0 o.e0 fun w => Lv.reads_safe _ fun _ => by rw [if_neg fun t => c t.2]; trivial)
  generalize L.orc T l = u at *
  by_cases hS : L.As ≤ #(L.set u y); swap; exact safe_true o.e0 _ fun _ _ _ _ => (card_le_card inter_subset_left).trans_lt (not_le.mp hS)
  obtain ⟨D, hD⟩ := g hS; choose p hp using hD
  obtain ⟨D0, dD, -⟩ := hp ⟨0, Nat.two_pow_pos _⟩
  have rts : ∀ (q : TowerProofs.Q[X]) (I : Finset (Fin L.c.n)) (n : ℕ), q ≠ 0 → q.degree < n → (∀ x ∈ I, q.eval (om cbQ x) = 0) → #I < n := fun q I n a b c => by
    by_contra z; exact a (eq_zero_of_degree_lt_of_eval_index_eq_zero I (pt_inj o).injOn (b.trans_le (by exact_mod_cast not_lt.mp z)) c)
  have dg : ∀ F, (D * cmb XP L.c.k F).degree < ((L.c.k + L.r : ℕ) : WithBot ℕ) := fun F => by
    rw [degree_mul, add_comm, Nat.cast_add]; exact WithBot.add_lt_add_of_lt_of_le (degree_ne_bot.mpr D0) (cmb_deg XP_mon _ _) (degree_le_of_natDegree_le dD)
  refine Safe.mono (φ := fun a => a.1.length = L.R ∧ ∀ F, Sup L.c.k F → a.2 = ip L.nv (folds a.1 A) F → ∑ i, eqT a.1 i.1 • p i ≠ D * cmb XP L.c.k F) ?_ fun a z F s c =>
    (rts _ _ (L.c.k + L.r) (sub_ne_zero.mpr (z.2 F s c)) ((degree_sub_le _ _).trans_lt (max_lt ((degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i _ => (degree_smul_le _ _).trans_lt (hp i).2.2.1)) (dg F))) fun x m => ?_).trans_le (by omega); swap
  · obtain ⟨_, e1, e2⟩ := (Code.mem_ag _).1 (mem_inter.1 m).2
    obtain ⟨c, e0, rfl⟩ := Option.map_eq_some_iff.1 e1
    have := e2 0 one_pos
    simp only [Code.col, pow_zero, one_mul, zero_add, enc_eq o, ← mle.eq_1, mle_eq, z.1, ip, sum_range] at this
    simp only [eval_sub, eval_finset_sum, eval_smul, eval_mul, this, ← fun i => (hp i).2.2.2 x (mem_inter.1 m).1, e0, Option.getD_some, mul_sum, smul_eq_mul, mul_left_comm, sub_self]
  by_cases W : ∃ f, L.Fit u y f
  · have fit : #(_ \ L.c.ag L.R u (L.cand u y)) ≤ _ := epsilon_spec W
    have sf : Sup (2 ^ L.R * L.c.k) (L.cand u y) := fun i hi => if_neg (by omega)
    generalize L.cand u y = f at *
    have : ∀ i, p i = D * cmb XP L.c.k fun I => f (i + 2 ^ L.R * I) := fun i => by
      by_contra n
      have := rts _ (L.set u y ∩ L.c.ag L.R u f) _ (sub_ne_zero.mpr n) ((degree_sub_le _ _).trans_lt (max_lt (hp i).2.2.1 (dg _))) fun x m => by
        obtain ⟨c, e1, e2⟩ := (Code.mem_ag _).1 (mem_inter.1 m).2
        rw [eval_sub, eval_mul, ← enc_eq o, ← (hp i).2.2.2 x (mem_inter.1 m).1, ← Code.col, e2 i i.2]; simp [e1]
      have := card_sdiff_add_card_inter (L.set u y) (L.c.ag L.R u f); omega
    refine (qrounds_safe _ o.fch (fun n rs => ip (n + L.nv) (folds rs A) (folds rs f)) (fun n rs => by simpa using ip_deg _ _ _) (fun n rs => by simpa [add_right_comm n] using ip_succ _ _ _) (Ne.symm e)).mono fun a z => ⟨z.2, fun F s c t => z.1 ?_⟩
    have k := cmb_inj XP_mon L.c.k (fun I => folds a.1 f I - F I) (mul_left_cancel₀ D0 (by
      rw [mul_zero, ← sub_eq_zero.mpr t]; simp only [this, cmb, folds_eq, z.2, sum_range (n := 2 ^ L.R), C_sub, sub_mul, sum_sub_distrib, mul_sub, map_sum, C_mul, sum_mul, mul_sum, smul_eq_C_mul]
      rw [sum_comm]; exact congrArg (· - _) (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)))
    rw [c, zero_add]; congr; funext I
    by_cases l : I < L.c.k; exact (sub_eq_zero.mp (k I l)).symm
    rw [s I (not_lt.mp l), folds_eq, z.2]; exact (sum_eq_zero fun i _ => by rw [sf _ (by have := Nat.mul_le_mul_left (2 ^ L.R) (not_lt.mp l); omega), mul_zero]).symm
  obtain ⟨i, n⟩ : ∃ i, p i ∉ (degreeLT TowerProofs.Q L.c.k).map (LinearMap.mulLeft TowerProofs.Q D) := by
    by_contra n; push Not at n
    choose g hg using fun i => show ∃ t, D * cmb XP L.c.k t = p i from have ⟨q, a, b⟩ := n i; have ⟨t, x⟩ := cmb_ex XP_mon _ q (mem_degreeLT.mp a); ⟨t, x ▸ b⟩
    refine W ⟨fun j => g ⟨j % 2 ^ L.R, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ (j / 2 ^ L.R), Nat.le_of_lt_succ (rts D _ _ D0 ((degree_le_of_natDegree_le dD).trans_lt (by exact_mod_cast Nat.lt_succ_self _)) fun x m => by_contra fun z => (mem_sdiff.1 m).2 ?_)⟩
    obtain ⟨c, e1, -⟩ := (mem_filter.1 (mem_sdiff.1 m).1).2
    refine (Code.mem_ag _).2 ⟨c, e1, fun ρ r => mul_left_cancel₀ z ?_⟩
    have := (hp ⟨ρ, r⟩).2.2.2 x (mem_sdiff.1 m).1
    simp only [e1, Option.getD_some, ← hg, eval_mul, ← enc_eq o] at this
    rw [this, Code.col, Code.enc, Code.enc]
    exact congrArg _ (sum_congr rfl fun I m => by have := Nat.mul_le_mul_left (2 ^ L.R) (Nat.succ_le_of_lt (mem_range.mp m)); simp only [trunc, dm r]; rw [if_pos (by rw [Nat.mul_succ] at this; omega)])
  obtain ⟨φ, f1, f2⟩ := Submodule.exists_le_ker_of_notMem n
  refine (safe_rounds (o.fch.le (δ' := 1 / Fintype.card TowerProofs.Q) (by gcongr; norm_num)) (fun n rs _ => ∃ j < 2 ^ n, folds rs (fun j => if h : j < 2 ^ L.R then φ (p ⟨j, h⟩) else 0) j ≠ 0) (fun n rs _ _ h => by simpa using fold_nz (pow_succ' 2 n ▸ h)) _ [] _ ⟨i, i.2, by simpa using f1⟩).mono
    fun a z => ⟨by simpa using z.2, fun F _ _ t => ?_⟩
  have l : a.1.length = L.R := by simpa using z.2
  have : φ _ = 0 := f2 ⟨_, mem_degreeLT.mpr (cmb_deg XP_mon _ F), t.symm⟩
  have y := z.1; simp [folds_eq, l, sum_range] at y this; exact y this
end Sp
variable (Z : Sp Cell S)
noncomputable def opnA : List (Lv Q Cell S) → Lv Q Cell S → ℕ → ℕ → Pd Q → (ℕ → Q) → Q → IOP Msg Cell S (List (List Q) × Z.Y)
  | [], L, l, n, P, A, v => (L.foldP (tr dK (2 + L.np)) P v).andThen fun a => Z.comS dK fun y => L.qry l P a.1 (folds a.1 A) a.2.1 a.2.2 fun A v => (Z.last dK n y A v).bind fun _ => .ret ([a.1], y)
  | L' :: r, L, l, n, P, A, v => (L.foldP (tr dK (2 + L.np)) P v).andThen fun a => L'.com (tr dK (2 * L'.np)) fun P' =>
      L.qry l P a.1 (folds a.1 A) a.2.1 a.2.2 fun A v => (opnA r L' n (n + 1) P' A v).bind fun o => .ret (a.1 :: o.1, o.2)
noncomputable def extA (T : List (Tab S)) (y : Z.Y) : List (Lv Q Cell S) → Lv Q Cell S → ℕ → ℕ → List (List Q) → ℕ → Q
  | [], L, l, n, z => L.decode (L.orc T l) (L.c.ag 0 (ofolds (z.headD []) (L.orc T l)) (Z.cand (Z.orc T n) y))
  | L' :: r, L, l, n, z => L.decode (L.orc T l) (L.c.ag 0 (ofolds (z.headD []) (L.orc T l)) (extA T y r L' n (n + 1) z.tail))
def ChainA (ε : ℝ) : Lv Q Cell S → List (Lv Q Cell S) → Prop
  | L, [] => L.c.k = 2 ^ Z.R * Z.c.k ∧ L.nv = Z.R + Z.nv
  | L, L' :: r => L.c.k = 2 ^ L'.R * L'.c.k ∧ L.nv = L'.R + L'.nv ∧ (∃ θ, L'.OK ε θ) ∧ ChainA ε L' r
theorem opnA_safe {ε} (z : Z.OK ε) : ∀ (r : List (Lv Q Cell S)) (L : Lv Q Cell S) {θ} (_ : L.OK ε θ) (_ : ChainA Z ε L r) {T l n P f} (_ : T.length = n ∧ l < n) (_ : L.Pinned θ (L.orc T l) P f) (A v),
    IOP.Safe ε (fun T' o => ip (L.R + L.nv) A f = v ∧ extA Z T' o.2 r L l n o.1 = f ∧ L.c.k ≤ #(L.c.ag L.R (L.orc T l) f)) (opnA dK Z r L l n P A v) T
  | [], L, _, o, ⟨c1, c2⟩, T, l, n, P, f, hT, hp, A, v => (Lv.foldP_safe _ o hp A v).andThen fun a x => Sp.comS_safe dK z fun u y hg => by
    rw [hT.1] at hg
    have sg : Sup L.c.k (Z.cand (Z.orc (T ++ [u]) n) y) := fun i hi => if_neg (by omega)
    refine IOP.Safe.mono le_rfl ?_ (Lv.qry_safe (X := fun _ o => o = ([a.1], y)) o hp.1 sg fun A v => (IOP.safe_bind _ _ _).mpr (IOP.Safe.mono le_rfl (fun _ _ _ y => ⟨c2 ▸ y, rfl⟩) (Sp.last_safe dK z hg A v)))
    rintro T' b p ⟨⟨y1, y2, y3⟩, rfl⟩
    rw [Lv.orc_pre (List.prefix_append _ _) (by omega)] at y1
    obtain ⟨b1, b2, b3⟩ := x.2 _ sg y1 y2 y3
    simp only [extA, List.headD_cons, Lv.orc_pre ((List.prefix_append _ _).trans p) (l := l) (by omega), Lv.orc_pre p (l := n) (by simp [hT.1])]
    exact ⟨b1, Lv.close o (hp.sup o) x.1 y1 b2 b3⟩
  | L' :: r, L, _, o, ⟨c1, c2, ⟨_, o'⟩, c3⟩, T, l, n, P, f, hT, hp, A, v => (Lv.foldP_safe _ o hp A v).andThen fun a x => Lv.com_safe _ o' fun u P' g hg => by
    have sg : Sup L.c.k g := c1 ▸ hg.sup o'
    rw [hT.1] at hg
    refine IOP.Safe.mono le_rfl ?_ (Lv.qry_safe (X := fun T' o => o.1.headD [] = a.1 ∧ extA Z T' o.2 r L' n (n + 1) o.1.tail = g) o hp.1 sg fun A v =>
      (IOP.safe_bind _ _ _).mpr (IOP.Safe.mono le_rfl (fun _ _ _ y => ⟨c2 ▸ y.1, rfl, y.2.1⟩) (opnA_safe z r L' o' c3 (by simp [hT.1]) hg A v)))
    rintro T' b p ⟨⟨y1, y2, y3⟩, e1, e2⟩
    rw [Lv.orc_pre (List.prefix_append _ _) (by omega)] at y1
    obtain ⟨b1, b2, b3⟩ := x.2 _ sg y1 y2 y3
    simp only [extA, e1, e2, Lv.orc_pre ((List.prefix_append _ _).trans p) (l := l) (by omega)]
    exact ⟨b1, Lv.close o (hp.sup o) x.1 y1 b2 b3⟩
def psU (t N : ℕ) (w : Fin ((t + 1) / 2) → Q) : List (Fin (N + 1)) := List.ofFn fun i : Fin t => .ofNat _ (u64 (w ⟨i / 2, by omega⟩) (i % 2))
/-- uniform queries on any length -/
theorem psU_pr {t N} (a) (I : Finset (Fin (N + 1))) (hI : #I < a) : (pr fun w => ∀ x ∈ psU t N w, x ∈ I) ≤ ((a - 1 : ℕ) * (((2 ^ 64 + (N + 1) : ℕ) : ℝ) / ((N + 1) * 2 ^ 64 : ℕ))) ^ t := by
  have one : (pr fun b : Fin 64 → Bool => Fin.ofNat (N + 1) (Nat.ofBits b) ∈ I) ≤ (a - 1 : ℕ) * (((2 ^ 64 + (N + 1) : ℕ) : ℝ) / ((N + 1) * 2 ^ 64 : ℕ)) := by
    refine (pr_card (a := #(I ×ˢ range (2 ^ 64 / (N + 1) + 1))) (Nat.cast_le.mpr (card_le_card_of_injOn (fun b => (Fin.ofNat (N + 1) (Nat.ofBits b), Nat.ofBits b / (N + 1)))
      (fun b m => mem_product.2 ⟨(mem_filter.1 m).2, mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.ofBits_lt_two_pow b).le))⟩) fun b _ b' _ e => funext fun i => ?_))).trans ?_
    · have e := Prod.mk.inj e
      rw [← Nat.testBit_ofBits_lt b i i.2, ← Nat.testBit_ofBits_lt b' i i.2, ← Nat.div_add_mod (Nat.ofBits b) (N + 1), e.2, show _ % _ = _ % _ from congrArg Fin.val e.1, Nat.div_add_mod]
    · rw [card_product, card_range, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, mul_div_assoc, Nat.cast_mul, ← div_div]
      gcongr; omega
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast (by have := Nat.div_mul_le_self (2 ^ 64) (N + 1); rw [add_mul]; omega : (2 ^ 64 / (N + 1) + 1) * (N + 1) ≤ 2 ^ 64 + (N + 1))
  have := unif_bits (fun x : Fin t × Fin 64 => ((⟨x.1 / 2, by omega⟩ : Fin ((t + 1) / 2)), (⟨64 * (x.1 % 2) + x.2, by omega⟩ : Fin 128))) (fun x y e => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at e; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) fun b => ∀ i, Fin.ofNat (N + 1) (Nat.ofBits (Equiv.curry _ _ _ b i)) ∈ I
  rw [pr_equiv (Equiv.curry _ _ _) fun b : Fin t → Fin 64 → Bool => ∀ i, Fin.ofNat (N + 1) (Nat.ofBits (b i)) ∈ I, pr_pi fun (_ : Fin t) (b : Fin 64 → Bool) => Fin.ofNat (N + 1) (Nat.ofBits b) ∈ I, prod_const, card_univ, Fintype.card_fin] at this
  exact ((pr_mono fun w z i => z _ (List.mem_ofFn.2 ⟨i, rfl⟩)).trans this.le).trans (pow_le_pow_left₀ (pr_nonneg _) one t)
#print axioms opnA_safe
#print axioms psU_pr
end TowerProofs
