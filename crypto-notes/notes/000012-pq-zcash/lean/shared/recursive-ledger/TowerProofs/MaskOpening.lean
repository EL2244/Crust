import TowerProofs.FixedNode
/-! The mask: values as affine functions of pads; the opening with padded folds, residuals and the eighth fold. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
variable {K Msg Cell S α β γ δ σ σ' C : Type} [Field K] [Fintype K] [CharP K 2]
/-- a value held by the verifier: public part F 0, dual part cf F -/
abbrev Val (K : Type) := (ℕ → K) → K
def cf (F : Val K) (p : ℕ) : K := F (Pi.single p 1) + F 0
def Aff (n : ℕ) (F : Val K) : Prop := ∀ d, F d = F 0 + ip n (cf F) d
theorem Aff.const (n) (a : K) : Aff n fun _ => a := fun d => by simp [cf, ip, CharTwo.add_self_eq_zero]
theorem Aff.pad (n p) : Aff n fun d : ℕ → K => trunc (2 ^ n) d p := fun d => by simp only [cf, ip, trunc]; split_ifs with h <;> simp [Pi.single_apply, h]
theorem Aff.add {n} {F G : Val K} (a : Aff n F) (b : Aff n G) : Aff n fun d => F d + G d := fun d => by
  have := a d; have := b d; simp only [cf, ip, add_mul, sum_add_distrib] at *; linear_combination ‹F d = _› + this
theorem Aff.cmul {n} {F : Val K} (c : K) (a : Aff n F) : Aff n fun d => c * F d := fun d => by
  have := a d; simp only [cf, ip, ← mul_add, mul_assoc, ← mul_sum] at *; rw [← this]
theorem Aff.sum {n} {ι : Type} (s : Finset ι) {F : ι → Val K} (h : ∀ i, Aff n (F i)) : Aff n fun d => ∑ i ∈ s, F i d := by
  induction s using Finset.induction_on with
  | empty => simpa using Aff.const n (0 : K)
  | insert a s m ih => simpa [sum_insert m] using (h a).add ih
/-- word i of a message whose first pad has number k; sw = the place of a pad -/
def pm (n : ℕ) (sw : ℕ → ℕ) (k : ℕ) (m : ℕ → K) (d : ℕ → K) (i : ℕ) : K := m i + trunc (2 ^ n) d (sw (k + i))
theorem Aff.pm (n sw k) (m : ℕ → K) (i) : Aff n (pm n sw k m · i) := (Aff.const _ _).add (Aff.pad _ _)
theorem Aff.quad {n} {F G H : Val K} (a : Aff n F) (b : Aff n G) (c : Aff n H) (r) : Aff n fun d => quad (F d) (G d) (H d) r := by
  simpa only [TowerProofs.quad, CharTwo.sub_eq_add] using b.add (((a.add (b.cmul 2)).add c).add (c.cmul r) |>.cmul r)
def comb (be : K) (v : Val K) (n : ℕ) (r : ℕ → Val K) : Val K := fun d => ∑ i ∈ range n, be ^ (i + 1) * r i d + v d
theorem comb_pr {n} {v t : K} {r : ℕ → K} (h : v ≠ t ∨ ∃ i < n, r i ≠ 0) : (pr fun be : K => ∑ i ∈ range n, be ^ (i + 1) * r i + v = t) ≤ n / Fintype.card K :=
  (pr_mono fun x e => by rw [sum_range_succ']; simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel, pow_zero, one_mul]; linear_combination e).trans
    (pow_pr n (fun i => if i = 0 then v - t else r (i - 1)) (h.elim (fun h => ⟨0, by omega, by simpa [sub_eq_zero] using h⟩) fun ⟨i, l, h⟩ => ⟨i + 1, l, by simpa using h⟩))
variable (dK : Msg → ℕ → K) (L : Lv K Cell S)
/-- lower rows and the mask row of an array of 2^8 rows -/
def lo (f : ℕ → K) (i : ℕ) : K := f (i % 128 + 256 * (i / 128))
def up (f : ℕ → K) (i : ℕ) : K := f (128 + 256 * i)
/-- seven padded folds, residuals, the eighth fold; output: coins, weight, value, pin values -/
noncomputable def mfold (cb : Cell → Option K) (sw : ℕ → ℕ) (k : ℕ) (P : Pd K) (A : ℕ → K) (v : K) (n : ℕ) (rs : ℕ → Val K) : IP Msg Cell (List K × (ℕ → K) × K × (ℕ → K)) :=
  (rounds L.fch 0 (fun z (s : Val K × (ℕ → K)) m r => (fun d => quad (s.1 d) (pm L.nv sw (k + 2 * z.length) (dK m) d 0) (pm L.nv sw (k + 2 * z.length) (dK m) d 1) r,
    fun p => s.2 p + (r - (P.eta p).getD z.length 0) * (if z = [] then P.de p else dK m (2 + p)))) 7 [] (fun _ => v, P.al)).bind fun a => chal cb fun be => send 0 fun m => chal L.fch fun z =>
  .ret (a.1 ++ [z], fun i => folds a.1 A i + z * (cf (comb be a.2.1 n rs) i - folds a.1 A i), quad (comb be a.2.1 n rs 0) (dK m 0) (dK m 1) z,
    fun p => a.2.2 p + (z - (P.eta p).getD 7 0) * dK m (2 + p))
variable [Fintype Cell] {ε : ℝ} {L} {θ : ℕ → ℝ}
/-- proximity alone: what fits after the folds is the fold of the pinned array -/
def Prox (L : Lv K Cell S) (θ : ℕ → ℝ) (u : Orc K) (P : Pd K) (f : ℕ → K) (n : ℕ) (rs : List K) (al : ℕ → K) : Prop :=
  n + rs.length = L.R ∧ L.Unlucky θ P.eta n (ofolds rs u) ∧ (rs = [] → al = P.al) ∧ (rs ≠ [] → ∀ g, Sup (2 ^ n * L.c.k) g → L.a0 + rs.length * L.d ≤ #(L.c.ag n (ofolds rs u) g) + L.d →
    (∀ p < L.np, mle ((P.eta p).drop rs.length) g = al p) → folds rs f = g ∧ #(L.c.ag n (ofolds rs u) g) ≤ #(L.c.ag L.R u f) + rs.length * L.d)
theorem prox_step (o : L.OK ε θ) {u P f} (hp : L.Pinned θ u P f) {n rs al} (de : ℕ → K) (h : Prox L θ u P f (n + 1) rs al) :
    (pr fun z => ¬ Prox L θ u P f n (rs ++ [z]) fun p => al p + (z - (P.eta p).getD rs.length 0) * (if rs = [] then P.de p else de p)) ≤
      (L.c.n / (L.d + 1) + L.D + 2) / Fintype.card K + ∑ h ∈ range L.R, θ h := by
  obtain ⟨e, un, i0, i1⟩ := h
  obtain ⟨l, hl, el⟩ : ∃ l, IsLine L.c L.a0 L.D L.G L.np n (fun p => (P.eta p).drop (rs.length + 1)) (ofolds rs u)
      (fun p => al p - (P.eta p).getD rs.length 0 * (if rs = [] then P.de p else de p)) (fun p => if rs = [] then P.de p else de p) l ∧ (rs = [] → l = f) := by
    by_cases z : rs = []
    · subst z; refine ⟨f, ?_, fun _ => rfl⟩
      obtain rfl : n = L.R - 1 := by simp at e; omega
      simpa [i0 rfl, ofolds_nil] using hp.2.2
    · have := un n (by omega)
      rw [show n + 1 - 1 - n = 0 by omega, show L.R - n = rs.length + 1 by omega] at this
      obtain ⟨l, hl⟩ := this _ _
      exact ⟨l, hl, fun x => absurd x z⟩
  refine le_trans (pr_or fun z x => ?_) (add_le_add (fold_step hl L.d 0 o.G 0 0 0 0) (Lv.unlucky_step o (by omega) un))
  by_contra y; simp only [not_or, not_not] at y
  refine x ⟨by simp; omega, by rw [ofolds_snoc]; exact y.2, by simp, fun _ g sg a p => ?_⟩
  simp only [ofolds_snoc, folds_snoc, List.length_append, List.length_singleton, add_mul, one_mul] at a p ⊢
  obtain ⟨rfl, -, p1, a1⟩ := y.1 g ⟨sg, by omega, fun q hq => by rw [p q hq]; ring⟩ (by simp [ip, fold, quad])
  by_cases z : rs = []
  · obtain rfl := el z
    subst z
    simp only [ofolds_nil, List.length_nil, add_zero, folds_nil] at *
    rw [← e]; exact ⟨trivial, by omega⟩
  · obtain ⟨b2, b3⟩ := i1 z l hl.1 (by omega) fun q hq => by rw [Lv.drop_cons (by rw [hp.1 q hq]; omega), p1 q hq]; ring
    exact ⟨by rw [b2], by omega⟩
theorem mfold_safe (o : L.OK ε θ) (he : 0 ≤ ε) (R8 : L.R = 8) (hf : Draw ε ((L.c.n / (L.d + 1) + L.D + 2) / Fintype.card K + ∑ h ∈ range L.R, θ h + 2 / Fintype.card K) L.fch)
    {cb n} (hb : Draw ε ((n : ℕ) / Fintype.card K) cb) {u P f} (hp : L.Pinned θ u P f) {sw k A v rs} (ar : ∀ i, Aff L.nv (rs i)) :
    Safe ε (fun a => Prox L θ u P f 0 a.1 a.2.2.2 ∧ ((∀ ρ < 128, ∀ i, f (ρ + 128 + 256 * i) = up f i) → (v ≠ ip (7 + L.nv) A (lo f) ∨ ∃ i < n, rs i (up f) ≠ 0) →
      a.2.2.1 ≠ ip L.nv a.2.1 (folds a.1 f))) (mfold dK L cb sw k P A v n rs) := by
  refine (safe_rounds hf (fun j z s => Prox L θ u P f (j + 1) z s.2 ∧ Aff L.nv s.1 ∧ (v ≠ ip (7 + L.nv) A (lo f) → s.1 (up f) ≠ ip (j + L.nv) (folds z A) (folds z (lo f))))
    (fun j z s m i => ?_) 7 [] _ ⟨⟨R8.symm, by rw [ofolds_nil]; exact (show L.R = 7 + 1 from R8) ▸ hp.2.1, fun _ => rfl, fun x => absurd rfl x⟩, Aff.const _ _, id⟩).bind fun a x => ?_
  · refine le_trans (pr_or (q := fun r => v ≠ ip (7 + L.nv) A (lo f) ∧ quad (s.1 (up f)) (pm L.nv sw (k + 2 * z.length) (dK m) (up f) 0) (pm L.nv sw (k + 2 * z.length) (dK m) (up f) 1) r =
      ip (j + L.nv) (folds (z ++ [r]) A) (folds (z ++ [r]) (lo f))) fun r y => ?_) (add_le_add (prox_step o hp (fun p => dK m (2 + p)) i.1) ?_)
    · by_contra c; rw [not_or, not_not, not_and] at c
      exact y ⟨c.1, i.2.1.quad (Aff.pm _ _ _ _ _) (Aff.pm _ _ _ _ _) r, c.2⟩
    · by_cases e : v = ip (7 + L.nv) A (lo f)
      · rw [pr_false fun _ y => y.1 e]; positivity
      · simp only [folds_snoc]
        exact (pr_mono fun _ y => y.2).trans (quad_pr (ip_deg _ _ _) (by rw [← ip_succ, add_right_comm]; exact i.2.2 e) _ _)
  have l7 : a.1.length = 7 := by simpa using x.2
  have ne : a.1 ≠ [] := fun z => by simp [z] at l7
  have ps := fun m => prox_step o hp (fun p => dK m (2 + p)) x.1.1
  simp only [if_neg ne, l7] at ps
  by_cases b : (∀ ρ < 128, ∀ i, f (ρ + 128 + 256 * i) = up f i) ∧ (v ≠ ip (7 + L.nv) A (lo f) ∨ ∃ i < n, rs i (up f) ≠ 0)
  swap
  · exact safe_chal0 he fun be m => safe_chal hf _ ((ps m).trans (le_add_of_nonneg_right (by positivity))) fun z y => ⟨not_not.mp y, fun c d => absurd ⟨c, d⟩ b⟩
  refine safe_chal hb _ (comb_pr (b.2.imp_left x.1.2.2)) fun be y m => safe_chal hf _ ((pr_or fun _ c => c).trans (add_le_add (ps m) (quad_pr (t := fun z =>
    ip L.nv (fun i => folds a.1 A i + z * (cf (comb be a.2.1 n rs) i - folds a.1 A i)) (fold z (folds a.1 f))) (v := comb be a.2.1 n rs 0)
    (Deg.sum _ fun i _ => (Deg.lin _ _).mul (fold_deg _ i)) (fun e => y ?_) (dK m 0) (dK m 1)))) fun z c => ⟨not_not.mp (not_or.mp c).1, fun _ _ => by rw [folds_snoc]; exact (not_or.mp c).2⟩
  have e0 : fold 0 (folds a.1 f) = folds a.1 (lo f) := funext fun i => by
    simp only [fold_zero, folds_eq, l7, lo]; exact sum_congr rfl fun j m => by have := mem_range.mp m; congr 2; omega
  have e1 : fold 1 (folds a.1 f) = up f := funext fun i => by
    have := mle_cmul a.1 (up f i) fun _ => 1
    rw [mle_one, mul_one, mle_eq, ip] at this
    rw [fold_one, folds_eq, ← this]; exact sum_congr rfl fun j m => by rw [l7] at m ⊢; rw [← b.1 j (mem_range.mp m) i]; congr 2; omega
  simp only [e0, e1, zero_mul, add_zero, one_mul, add_sub_cancel] at e
  have := ((Aff.sum (range n) fun i => (ar i).cmul (be ^ (i + 1))).add x.1.2.1) (up f)
  rw [zero_add]; unfold comb at e
  linear_combination this + e + ip L.nv (cf fun d => ∑ i ∈ range n, be ^ (i + 1) * rs i d + a.2.1 d) (up f) * two0 (K := K)
noncomputable def mopn (tch cb : Cell → Option K) (sw : ℕ → ℕ) (k : ℕ) (L L' : Lv K Cell S) (r : List (Lv K Cell S)) (P : Pd K) (A : ℕ → K) (v : K) (n : ℕ) (rs : ℕ → Val K) :
    IOP Msg Cell S (List (List K) × (ℕ → K)) :=
  (mfold dK L cb sw k P A v n rs).andThen fun a => L'.com dK fun P' => L.qry 0 P a.1 a.2.1 a.2.2.1 a.2.2.2 fun A v => (opn dK tch r L' 2 3 P' A v).bind fun o => .ret (a.1 :: o.1, o.2)
/-- the opening at R = 8 with pads: the claim on the lower rows is true, the residuals vanish at the mask row, the extractor finds the array -/
theorem mopn_safe (o : L.OK ε θ) (he : 0 ≤ ε) (R8 : L.R = 8) (hf : Draw ε ((L.c.n / (L.d + 1) + L.D + 2) / Fintype.card K + ∑ h ∈ range L.R, θ h + 2 / Fintype.card K) L.fch)
    {tch cb n} (ht : Draw ε (2 / Fintype.card K) tch) (hb : Draw ε ((n : ℕ) / Fintype.card K) cb) (hd : ∀ t, ∀ ρ < 128, L.dec t (ρ + 128) = L.dec t 128) {L' r} (c : Chain ε L (L' :: r))
    {T P f} (hT : T.length = 2) (hp : L.Pinned θ (L.orc T 0) P f) {sw k A v rs} (ar : ∀ i, Aff L.nv (rs i)) :
    IOP.Safe ε (fun T' o => (v = ip (7 + L.nv) A (lo f) ∧ ∀ i < n, rs i (up f) = 0) ∧ ext T' o.2 (L' :: r) L 0 2 o.1 = f ∧ L.c.k ≤ #(L.c.ag L.R (L.orc T 0) f)) (mopn dK tch cb sw k L L' r P A v n rs) T := by
  obtain ⟨c1, c2, ⟨_, o'⟩, c3⟩ := c
  refine (mfold_safe dK o he R8 hf hb hp ar).andThen fun a x => Lv.com_safe dK o' fun u P' g hg => ?_
  have sg : Sup L.c.k g := c1 ▸ hg.sup o'
  rw [hT] at hg
  refine IOP.Safe.mono le_rfl ?_ (Lv.qry_safe (X := fun T' o => o.1.headD [] = a.1 ∧ ext T' o.2 r L' 2 3 o.1.tail = g) o hp.1 sg fun A v =>
    (IOP.safe_bind _ _ _).mpr (IOP.Safe.mono le_rfl (fun _ _ _ y => ⟨c2 ▸ y.1, rfl, y.2.1⟩) (opn_safe dK he ht r L' o' c3 (by simp [hT]) hg A v)))
  rintro T' b p ⟨⟨y1, y2, y3⟩, e1, e2⟩
  rw [Lv.orc_pre (List.prefix_append _ _) (by omega)] at y1
  have l : a.1.length = L.R := by simpa using x.1.1
  obtain ⟨b2, b3⟩ := x.1.2.2.2 (fun z => by simp [z, R8] at l) g (by simpa using sg) (l ▸ y1) (l ▸ y3)
  simp only [ext, e1, e2, Lv.orc_pre ((List.prefix_append _ _).trans p) (l := 0) (by omega)]
  have cl := Lv.close o (hp.sup o) l y1 b2 (l ▸ b3)
  refine ⟨by_contra fun z => x.2 (fun ρ h i => ?_) (by by_contra w; push Not at w; exact z w) (b2 ▸ y2.symm), cl⟩
  have s := hp.sup o; rw [R8] at s cl
  by_cases ik : i < L.c.k
  swap
  · rw [up, s _ (by omega), s _ (by omega)]
  by_contra w
  refine absurd (o.dist (fun i => f (ρ + 128 + 256 * i) - up f i) ⟨i, ik, sub_ne_zero.mpr w⟩) (not_lt.mpr (cl.2.trans (card_le_card fun y m => mem_filter.mpr ⟨mem_univ _, ?_⟩)))
  obtain ⟨_, e, q⟩ := L.c.mem_ag.mp m
  obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp e
  simpa only [Code.col, Code.enc, sub_mul, sum_sub_distrib, sub_eq_zero, up, show 2 ^ 8 = 256 by norm_num] using ((q _ (by omega)).trans (hd t ρ h)).trans (q 128 (by norm_num)).symm
#print axioms mopn_safe
end TowerProofs
