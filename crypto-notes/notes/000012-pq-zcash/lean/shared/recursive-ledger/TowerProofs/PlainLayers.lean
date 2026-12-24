import TowerProofs.SuccinctForms
/-! Plain layers and the node over any layer argument. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2]
namespace Sys
variable (dK : Msg → ℕ → K) (s : Src K Cell) (Y : Sys K) (ni : ℕ) (fi : ℕ → ℕ × ℕ × ℕ)
def pf (r : List K) (T : T4 K) (x : ℕ) : K := mle r fun I => T (fi I).1 (fi I).2.1 (fi I).2.2 x
noncomputable def pfront (l : ℕ) (c : List K) (v : K) : IP Msg Cell (Mid K) :=
  (rounds (s.ch 1) 4 (fun rs v m r => v + c.getD rs.length 0 * (dK m 0 + dK m 1) + r * (dK m 0 + r * dK m 1)) (ni + 13) [] v).bind fun a => send 6 fun m =>
  check (a.2 = dK m 0 * dK m 1 + dK m 2) <| chal (s.ch 2) fun al => let p := a.1.drop ni
  .ret ⟨0, a.1.take ni, tp (Y.w l) al p, fun x => tp (Y.t l) al p x + al ^ 3 * if Y.out x then eqT p x else 0, dK m 2 + al * (dK m 0 + al * dK m 1) + ip 7 (tp (Y.c l) al p) (pf fi (a.1.take ni) (Y.ct l))⟩
noncomputable def pslot (l : ℕ) (a : Mid K) (v : K) : IP Msg Cell (Claim K) :=
  (qrounds dK (s.ch 1) (Y.ns l) v).bind fun b => .ret ⟨b.2, folds b.1 a.U, push (range (2 ^ Y.ns l) ×ˢ range (2 ^ ni)) (fun x => eqT b.1 x.1 * eqT a.r x.2) fun x => Y.pl l (fi x.2).1 (fi x.2).2.1 (fi x.2).2.2 x.1⟩
noncomputable def players : ℕ → List K → K → IP Msg Cell (ℕ → Claim K)
  | 0, c, v => (Y.pfront dK s ni fi 0 c v).bind fun a => (Y.pslot dK s ni fi 0 a a.v).bind fun c => .ret fun _ => c
  | l + 1, c, v => (Y.pfront dK s ni fi (l + 1) c v).bind fun a => send 2 fun m => (qrounds dK (s.ch 1) 13 (dK m 0)).bind fun q => send 2 fun b => check (q.2 = mle q.1 a.UW * dK b 0) <|
      (Y.pslot dK s ni fi (l + 1) a (a.v + dK m 0)).bind fun c => (players l (a.r ++ q.1) (dK b 0)).bind fun o => .ret fun j => if j = l + 1 then c else o j
def fT (T : T4 K) (y : ℕ) : K := T (fi (y % 2 ^ ni)).1 (fi (y % 2 ^ ni)).2.1 (fi (y % 2 ^ ni)).2.2 (y / 2 ^ ni)
variable {ni fi Y s} [Fintype Cell] {ε : ℝ} (hs : s.OK ε) {nJ : ℕ} {W : T2 K}
theorem fT_mle {a : List K} (b) (h : a.length = ni) (T : T4 K) : mle (a ++ b) (fT ni fi T) = mle b (pf fi a T) := by
  subst h; exact (folds_flat a b (fun I x => T (fi I).1 (fi I).2.1 (fi I).2.2 x) 0).trans (by unfold pf; simp only [mle_eq a, ip]; rfl)
theorem fT_nz (hf : ∀ i < 4, ∀ d < 128, ∀ e < 2 ^ Y.ne, ∃ I < 2 ^ ni, fi I = (i, d, e)) {T} (h : Y.Nz T) : ∃ y < 2 ^ (ni + 13), fT ni fi T y ≠ 0 := by
  obtain ⟨i, hi, d, hd, e, he, x, hx, h⟩ := h
  obtain ⟨I, l, q⟩ := hf i hi d hd e he
  exact ⟨I + 2 ^ ni * x, by rw [pow_add]; nlinarith, by rwa [fT, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt l, zero_add, q]⟩
theorem pfront_len (l c v) : Safe 0 (fun a => a.r.length = ni) (Y.pfront dK s ni fi l c v) :=
  (safe_rounds0 le_rfl _ _ _).bind fun a x _ => safe_check fun _ => safe_chal0 le_rfl fun _ => by simp [Safe, x]
include hs
theorem pfront_safe {l c v} (lc : c.length = ni + 13) (h : v ≠ mle c (fT ni fi (Y.low nJ W (l + 1))) ∨ ∃ y < 2 ^ (ni + 13), fT ni fi (Y.outs (Y.low nJ W l)) y ≠ 0) :
    Safe ε (fun a => a.v ≠ ip (Y.ns l + 11) a.U (pf fi a.r (Y.wv nJ W l)) + ip 13 a.UW (pf fi a.r (Y.low nJ W l))) (Y.pfront dK s ni fi l c v) := by
  let F := fun k => fT ni fi (Y.form nJ W l k (Y.low nJ W l))
  refine Safe.bind (φ := fun a => a.1.length = ni + 13 ∧ (a.2 ≠ mle a.1 (F 0) * mle a.1 (F 1) + mle a.1 (F 2) ∨ mle a.1 (fT ni fi (Y.outs (Y.low nJ W l))) ≠ 0)) ?_ fun a x m => safe_check fun c1 =>
    safe_chal (hs.d 2) _ (pow_ne (n := 4) (a := ([dK m 2, dK m 0, dK m 1, 0].getD · 0)) (b := ([mle a.1 (F 2), mle a.1 (F 0), mle a.1 (F 1), mle a.1 (fT ni fi (Y.outs (Y.low nJ W l)))].getD · 0)) (m := 3) ?_ (by norm_num))
    fun al y e => y ?_
  · rcases h with h | h
    · refine (safe_rounds (hs.d 1 (a := (2 : ℕ))) (fun k rs v => k + rs.length = c.length ∧ v ≠ eqv c (fun f : ℕ → K => f 0 * f 1 + f 2) F k rs) (fun k rs v m i => ?_) _ [] _
        ⟨lc.symm, fun z => h (by rw [z, mle_eq, lc]; rfl)⟩).mono fun a y => ⟨by simpa using y.2, .inl (by rw [← eqv_end (c := c) (fun f : ℕ → K => f 0 * f 1 + f 2) F (by simpa using y.1.1)]; exact y.1.2)⟩
      refine le_trans (pr_mono fun z e => ?_) (eq_step (d := 2) (h := fun r => v + c.getD rs.length 0 * (dK m 0 + dK m 1) + r * (dK m 0 + r * dK m 1))
        (fun f hf => ((hf _).mul (hf _)).add ((hf _).le (by norm_num))) (by omega) ((Deg.const _).add (Deg.id.mul (Deg.lin _ _))) ?_ i.2)
      · by_contra n; exact e ⟨by simp; omega, n⟩
      · linear_combination (c.getD rs.length 0 * (dK m 0 + dK m 1)) * two0 (K := K)
    · exact (safe_rounds (hs.d 1 (a := 1)) (fun k rs _ => ∃ y < 2 ^ k, folds rs (fT ni fi (Y.outs (Y.low nJ W l))) y ≠ 0) (fun k rs v m i => by
        simp only [folds_snoc]; exact fold_nz (by rwa [pow_succ'] at i)) _ [] _ h).mono fun a y => ⟨by simpa using y.2, .inr (by simpa [mle] using y.1)⟩
  · by_contra n; push Not at n
    exact x.2.elim (fun z => z (c1.trans (congrArg₂ _ (congrArg₂ _ (n 1 (by norm_num)) (n 2 (by norm_num))) (n 0 (by norm_num))))) fun z => z (n 3 (by norm_num)).symm
  · have t : ∀ T, mle a.1 (fT ni fi T) = ∑ x ∈ range (2 ^ 13), eqT (a.1.drop ni) x * pf fi (a.1.take ni) T x := fun T => by
      have := fT_mle (fi := fi) (ni := ni) (a := a.1.take ni) (a.1.drop ni) (by simp [x.1]) T
      rwa [List.take_append_drop, mle_eq (a.1.drop ni), show (a.1.drop ni).length = 13 by simp [x.1]] at this
    have o : ∀ r T x, pf fi r (Y.outs T) x = (if Y.out x then 1 else 0) * pf fi r T x := fun r T x => by simp only [pf, outs, ← mle_cmul, ite_mul, one_mul, zero_mul]
    have f : ∀ r k T x, pf fi r (Y.form nJ W l k T) x = ip (Y.ns l + 11) (Y.w l k x) (pf fi r (Y.wv nJ W l)) + ip 13 (Y.t l k x) (pf fi r T) + ip 7 (Y.c l k x) (pf fi r (Y.ct l)) :=
      fun r k T x => by simp only [pf, form, ip, mle, mle_add, folds_sum]
    have u : ∀ (A B S : ℕ → K), ip 13 (fun x => A x + al ^ 3 * if Y.out x then B x else 0) S = ip 13 A S + al ^ 3 * ∑ x ∈ range (2 ^ 13), B x * ((if Y.out x then 1 else 0) * S x) := fun A B S => by
      simp only [ip, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by split_ifs <;> ring
    simp only [u, ip_tp, mul_add, sum_add_distrib, mul_left_comm _ al, ← mul_sum] at e
    simp only [sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, List.getD_cons_succ, List.getD_cons_zero, F, t, f, o, mul_add, sum_add_distrib]
    generalize range (2 ^ 13) = R, pf fi (a.1.take ni) (Y.ct l) = Z at *
    linear_combination e - (∑ x ∈ R, eqT (a.1.drop ni) x * ip 7 (Y.c l 2 x) Z + al * ∑ x ∈ R, eqT (a.1.drop ni) x * ip 7 (Y.c l 0 x) Z + al ^ 2 * ∑ x ∈ R, eqT (a.1.drop ni) x * ip 7 (Y.c l 1 x) Z) * two0 (K := K)
theorem pslot_safe {l} {a : Mid K} {v} (r : a.r.length = ni) (h : v ≠ ip (Y.ns l + 11) a.U (pf fi a.r (Y.wv nJ W l))) : Safe ε (Claim.False nJ W) (Y.pslot dK s ni fi l a v) := by
  refine (ip_rounds dK (hs.d 1) h).bind fun b x e => x.1 (e.trans ?_)
  congr 1; funext u
  simp only [Sf_push, sum_product, folds_eq b.1, x.2, pf, mle_eq, ip, r, mul_sum, wv]
  refine sum_congr rfl fun t ht => sum_congr rfl fun d _ => ?_
  have := mem_range.mp ht
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, zero_add]; ring
theorem players_safe : ∀ l c v, c.length = ni + 13 → (v ≠ mle c (fT ni fi (Y.low nJ W (l + 1))) ∨ ∃ j ≤ l, ∃ y < 2 ^ (ni + 13), fT ni fi (Y.outs (Y.low nJ W j)) y ≠ 0) →
    Safe ε (fun c => ∃ j ≤ l, (c j).False nJ W) (Y.players dK s ni fi l c v)
  | 0, c, v, e, h => (Leafs.Safe.and (pfront_safe dK hs e (by simpa using h)) (pfront_len dK _ _ _)).bind fun a x =>
      (pslot_safe dK hs x.2 (by simpa [low, ip, pf, mle_eq] using x.1)).bind fun c y => ⟨0, le_rfl, y⟩
  | l + 1, c, v, e, h => by
    have up : ∀ (c : Claim K) (o : ℕ → Claim K), (∃ j ≤ l, (o j).False nJ W) → ∃ j ≤ l + 1, (if j = l + 1 then c else o j).False nJ W :=
      fun c o ⟨j, hj, f⟩ => ⟨j, by omega, by rwa [if_neg (by omega)]⟩
    by_cases lo : ∃ j ≤ l, ∃ y < 2 ^ (ni + 13), fT ni fi (Y.outs (Y.low nJ W j)) y ≠ 0
    · exact (Leafs.Safe.and (safe_true hs.1 _ fun _ => trivial) (pfront_len dK _ _ _)).bind fun a x m => (safe_rounds0 hs.1 _ _ _).bind fun q y b => safe_check fun _ =>
        (safe_true hs.1 _ fun _ => trivial).bind fun c _ => (players_safe l _ _ (by simp [x.2, y]) (.inr lo)).bind (up c)
    refine (Leafs.Safe.and (pfront_safe dK hs e (h.imp_right (by
      rintro ⟨j, hj, n⟩
      obtain rfl : j = l + 1 := by by_contra y; exact lo ⟨j, by omega, n⟩
      exact n))) (pfront_len dK _ _ _)).bind fun a x m => ?_
    by_cases e : dK m 0 = ip (13 + 0) a.UW (pf fi a.r (Y.low nJ W (l + 1)))
    · refine (safe_true hs.1 _ fun _ => trivial).bind fun q _ b => safe_check fun _ => (pslot_safe dK hs x.2 fun y => x.1 ?_).bind fun c f =>
        (safe_true hs.1 _ fun _ => trivial).bind fun o _ => ⟨l + 1, le_rfl, by simpa using f⟩
      rw [← y, ← e]; linear_combination -dK m 0 * two0 (K := K)
    exact (ip_rounds dK (hs.d 1) e).bind fun q y b => safe_check fun c1 => (safe_true hs.1 _ fun _ => trivial).bind fun c _ =>
      (players_safe l _ _ (by simp [x.2, y.2]) (.inl fun z => y.1 (by rw [c1, z, fT_mle _ x.2]; simp [ip, mle]))).bind (up c)
/-- soundness of the plain layers -/
theorem plain_safe (hf : ∀ i < 4, ∀ d < 128, ∀ e < 2 ^ Y.ne, ∃ I < 2 ^ ni, fi I = (i, d, e)) {top : Cell → Option (Fin (ni + 13) → K)} (ht : Draw ε ((ni + 13 : ℕ) / Fintype.card K) top) {n}
    (h : ¬ Y.Rows nJ W n) : Safe ε (fun c => ∃ j ≤ n, (c j).False nJ W) (chal top fun c => Y.players dK s ni fi n (List.ofFn c) 0) := by
  by_cases lo : ∃ j ≤ n, Y.Nz (Y.outs (Y.low nJ W j))
  · exact safe_chal0 hs.1 fun c => players_safe dK hs _ _ _ (by simp) (.inr (lo.imp fun _ a => ⟨a.1, fT_nz hf a.2⟩))
  exact safe_chal ht _ (eq_nz (fT_nz hf (by by_contra y; exact h ⟨y, fun l hl z => lo ⟨l, hl, z⟩⟩))) fun c y => players_safe dK hs _ _ _ (by simp)
    (.inl fun e => y (by simpa [mle_eq, ip] using e.symm))
end Sys
namespace Core
variable (N : Core K Msg Cell S) (mid : S → IP Msg Cell (ℕ → Cl2 K))
noncomputable def VG (lay : IP Msg Cell (ℕ → Claim K)) : IOP Msg Cell S (S × List (List K) × (ℕ → K)) :=
  N.L0.com N.dK fun P => lay.andThen fun c => .commit 1 <| .read 1 0 fun x => ((mid x).bind fun g =>
    batch N.dK N.s N.sp N.TF (N.nl + (N.dp + 1)) (N.nl + (N.dp + 1)) (fun k => if k < N.nl then (g k).v else (c (k - N.nl)).v) (N.pair g c)).andThen fun b =>
    (opn N.dK (N.s.ch 1) N.Ls N.L0 0 2 P b.1 b.2).bind fun o => .ret (x, o)
variable [Fintype Cell] {N mid} {ε : ℝ} (h : N.OK ε)
include h
theorem soundG {lay} (hl : ∀ W, (∀ J u, Bit (W J u)) → ¬ N.Y.Rows N.nJ W N.dp → Safe ε (fun c => ∃ j ≤ N.dp, (c j).False N.nJ W) lay) {R : S → T2 K → Prop} (hm : ∀ W, (∀ J u, Bit (W J u)) → ∀ x, ¬ R x W → Safe ε (fun g => ∃ l < N.nl, (g l).False N.nJ W) (mid x)) :
    IOP.Safe ε (fun T o => (T[1]?.bind fun t => t 0) = some o.1 ∧ N.Y.Rows N.nJ (N.X T o) N.dp ∧ R o.1 (N.X T o)) (N.VG mid lay) [] := by
  obtain ⟨θ, o⟩ := h.L0
  refine Lv.com_safe _ o fun u P f hp => ?_
  have op := fun t => opn_safe N.dK h.s.1 (h.s.d 1) N.Ls N.L0 o h.Ls (T := [] ++ [u] ++ [t]) (l := 0) (n := 2) ⟨rfl, two_pos⟩ hp
  by_cases hf : ∀ i, f i ^ 2 ^ 32 = f i
  swap
  · exact (safe_true h.s.1 _ fun _ => trivial).andThen fun _ _ t m _ => (safe_true h.s.1 _ fun _ => trivial).andThen fun b _ => (IOP.safe_bind _ _ _).mpr
      (IOP.Safe.mono le_rfl (fun T a _ y => absurd (sub h (hp.sup o) y.2.2) hf) (op _ _ _))
  have hW : ∀ J u, Bit (N.bits f J u) := fun _ _ => h.cd _ _
  refine Safe.andThen (φ := fun c => ¬ N.Y.Rows N.nJ (N.bits f) N.dp → ∃ j ≤ N.dp, (c j).False N.nJ (N.bits f)) ?_ fun c x t m em =>
    Safe.andThen (φ := fun b => ¬ (N.Y.Rows N.nJ (N.bits f) N.dp ∧ R m (N.bits f)) → b.2 ≠ ip (6 + N.nJ) b.1 f)
      (Safe.bind (φ := fun g => ¬ R m (N.bits f) → ∃ l < N.nl, (g l).False N.nJ (N.bits f)) ?_ fun g y => ?_)
      fun b x => (IOP.safe_bind _ _ _).mpr (IOP.Safe.mono le_rfl (fun T a p y => ?_) (op _ _ _))
  · by_cases a : N.Y.Rows N.nJ (N.bits f) N.dp
    · exact safe_true h.s.1 _ fun _ x => absurd a x
    · exact (hl _ hW a).mono fun _ x _ => x
  · by_cases a : R m (N.bits f)
    · exact safe_true h.s.1 _ fun _ x => absurd a x
    · exact (hm _ hW m a).mono fun _ x _ => x
  swap
  · obtain ⟨_, rfl⟩ := p
    refine ⟨em, ?_⟩
    show N.Y.Rows _ (N.bits (ext _ a.2 N.Ls N.L0 0 2 a.1)) _ ∧ R _ (N.bits (ext _ a.2 N.Ls N.L0 0 2 a.1))
    rw [y.2.1]; by_contra n; exact x n (h.nv ▸ y.1.symm)
  by_cases r : N.Y.Rows N.nJ (N.bits f) N.dp ∧ R m (N.bits f)
  · exact safe_true h.s.1 _ fun _ x => absurd r x
  have pc : ∀ k, (N.pair g c k).c = k := fun k => by unfold pair; split_ifs <;> rfl
  refine (batch_safe _ _ _ h.s h.TF h.np h.np (fun k hk => by rwa [pc]) (B := fun J g c => N.cd (f (g + 64 * J)) c)
    (fun _ _ _ => h.cd _ _) (fun i => by rw [Nat.mod_add_div]; exact h.span _ (hf i)) ?_).mono fun _ z _ => z
  simp only [pc, filter_eq']
  rcases not_and_or.mp r with a | a
  · obtain ⟨j, hj, e⟩ := x a
    refine ⟨N.nl + j, by omega, ?_⟩
    simp [pair, hj]; exact e
  · obtain ⟨l, hl, e⟩ := y a
    refine ⟨l, by omega, ?_⟩
    simp [pair, hl, show l < N.nl + (N.dp + 1) by omega]; exact e
end Core
#print axioms Sys.plain_safe
#print axioms Core.soundG
end TowerProofs
