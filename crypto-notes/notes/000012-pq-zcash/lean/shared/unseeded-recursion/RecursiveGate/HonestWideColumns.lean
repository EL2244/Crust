import RecursiveGate.HonestTrees
/-! The honest log, wide shapes: honest columns in every tree make the committed table THE named one. The pinned tree is as for narrow shapes. -/
open Finset Polynomial Classical
set_option linter.deprecated false
set_option linter.ambiguousOpen false
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep SeededPinCounts
open HiddenFolds (ek ptE xw cmb_ev)
/-- words of a run: roots, row coins of each list level, seeds, g -/
structure Hv where
  rt : ℕ → Rows.D
  rr : ℕ → List K
  (sd g : List K)
variable (h : Hv) (s : Shp) (w : Shw) (t : ℕ → ℕ → K) (L : ℕ → ℕ → List K)
/-- the rows of level l start at segment c + 2 -/
def Hv.OfL (G : Sg) : List Ln → ℕ → ℕ → Prop
  | [], _, c => (∀ j < 2 * (s.r + 1), h.sd.getD j 0 = cw (G.getD c default).2 j) ∧ h.g = (G.getD (c + 1) default).1.take (2 ^ s.mm * s.H + s.r + 1)
  | n :: r, l, c => Rn n.R (dE (h.rr l)) = cns G (c + 2) n.R ∧ h.rt (l + 1) = w4 (G.getD (c + 2 + n.R) default).1 0 ∧ OfL G r (l + 1) (c + 2 + n.R)
def Hv.Of (G : Sg) : Prop := h.rt 0 = w4 (G.getD 1 default).1 0 ∧ h.OfL w.s G (w.l0 :: w.ls) 0 (2 * w.s.nb + 21)
noncomputable def Hv.cl : List Ln → ℕ → List (List FF)
  | [], _ => []
  | n :: r, l => Rn n.R (dE (h.rr l)) :: cl r (l + 1)
def Col (n R k : ℕ) (L : ℕ → List K) (f : ℕ → FF) : Prop := ∀ X < n, ∀ ρ < 2 ^ R, dE (L X) ρ = ∑ i ∈ range k, xw (ptE X) i * f (ρ + 2 ^ R * i)
/-- tree l encodes the message f, the next ones its folds -/
def ColL : List Ln → ℕ → (ℕ → FF) → Prop
  | [], l, f => Col (s.t1 * 2 ^ s.d1) s.kk (2 ^ s.mm * s.H) (L l) f ∧ s.As ≤ s.t1 * 2 ^ s.d1 ∧ ∀ X < s.As, enc (2 ^ s.mm * s.H + s.r) (h.g.getD · 0) X =
    ∑ i ∈ range (3 * 2 ^ s.kk), (∑ j ∈ range (s.r + 1), ek (h.sd.getD (2 * j) 0) * ek (h.sd.getD (2 * j + 1) 0) ^ i * xw (ptE X) j) * ek ((L l X).getD i 0)
  | n :: r, l, f => Col (n.t * 2 ^ n.d) n.R n.k (L l) f ∧ ColL r (l + 1) fun i => mle (Rn n.R (dE (h.rr l))) fun ρ => f (ρ + 2 ^ n.R * i)
def tb0 (a i : ℕ) : K := if a < w.s.R ∧ i < w.l0.k then t a i else 0
/-- t a i: rows of tree 0; the table's words -/
def tvW : Asg := fun y => tb0 w t (y % 256 / 2 ^ (8 - w.l0.R)) (y % 2 ^ (8 - w.l0.R) + 2 ^ (8 - w.l0.R) * (y / 256))
def ColsW : Prop := (∀ X < w.l0.t * 2 ^ w.l0.d, ∀ a < w.s.R, ek ((L 0 X).getD a 0) = enc w.l0.k (t a) X) ∧ ColL h w.s L w.ls 1 fun i => mle (Rn w.l0.R (dE (h.rr 0))) fun a => ek (tb0 w t a i)
variable {h s w t L} {U : List (Tab (List K))}
theorem tk {n i} (c : List K) (l : i < n) : (c.take n).getD i 0 = c.getD i 0 := by simp [l]
theorem dE_tk {R ρ} (c : List K) (l : ρ < 2 ^ R) : dE (c.take (3 * 2 ^ R)) ρ = dE c ρ := by rw [dE, tk _ (by omega), tk _ (by omega), tk _ (by omega)]; rfl
theorem on_of {n : Ln} {e de u rs C} {G : ℕ → ℕ → FF} (k : n.okC e C) (z : ∀ ρ i, 2 ^ n.R ≤ ρ ∨ n.k ≤ i → G ρ i = 0) (l : List.length rs = n.R)
    (c : ∀ X < n.t * 2 ^ n.d, ∃ c, u X = some c ∧ ∀ ρ < 2 ^ n.R, de c ρ = ∑ i ∈ range n.k, xw (ptE X) i * G ρ i) : s.pn.On (n.lw de) u rs (fun i => mle rs (G · i)) G := by
  have p : s.pn.pK = ptE := funext pt_eq
  have ag : ∀ x, x ∈ ag s.pn.pK (n.t * 2 ^ n.d) n.k (2 ^ n.R) (fun y => (u y).map de) G := fun x => have ⟨_, a, b⟩ := c _ x.2
    mem_filter.2 ⟨mem_univ _, _, congrArg (Option.map de) a, fun ρ m => by rw [p, cmb_ev, b ρ m]⟩
  have an : ∀ I : Finset (Fin (n.t * 2 ^ n.d)), (∀ x, x ∈ I) → n.a ≤ #I := fun I i => by rw [eq_univ_of_forall i, card_fin]; exact k.2.2.2.2.2.1
  refine ⟨⟨z, an _ ag⟩, an _ fun x => ?_, fun x _ => ag x⟩
  obtain ⟨_, a, b⟩ := c _ x.2
  exact mem_filter.2 ⟨mem_univ _, _, a, by rw [mle_cg (l ▸ b), mle_s, p, ip, sub_eq_zero]; exact sum_subset (range_mono k.2.1.1) fun i _ m => by simp only [z _ i (.inr (by simpa using m)), mle_c, mul_zero]⟩
theorem ms_of {sd} (e : ∀ j : Fin (s.r + 1), sd j = (iK (h.sd.getD (2 * j) 0), iK (h.sd.getD (2 * j + 1) 0))) : ∀ r (n : Ln) l f, chain s r n → Sup n.k f → ColL h s L r l f →
    (∀ j ≤ r.length, ∀ X < (r.map (·.t) ++ [s.t1]).getD j 0 * 2 ^ (r.map (·.d) ++ [s.d1]).getD j 0, U.getD (l + j) (fun _ => none) X = some ((L (l + j) X).take ((r.map (fun n : Ln => 3 * 2 ^ n.R) ++ [3 * 2 ^ s.kk]).getD j 0))) →
    s.pn.Ms U sd h.g (r.map (·.lw dE)) l (h.cl r l) f
  | [], n, l, f, k, z, ⟨c, a, g⟩, u => by
    have hv : ∀ X < s.t1 * 2 ^ s.d1, U.getD l (fun _ => none) X = some ((L l X).take (3 * 2 ^ s.kk)) := u 0 le_rfl
    refine ⟨k.2.1 ▸ z, le_trans (by rw [card_map, card_fin]) (card_le_card (s := univ.map (Fin.castLEEmb a)) fun x m => ?_), ?_⟩
    · obtain ⟨y, -, rfl⟩ := mem_map.1 m
      refine mem_filter.2 ⟨mem_univ _, _, hv _ (Fin.castLE a y).2, (algebraMap KK FF).injective ?_⟩
      have := g y y.2
      rw [← eval_map_apply, cmb_map, pt_eq, map_sum]; rw [enc, cmb_ev, sum_range (n := 3 * _)] at this
      refine Eq.trans (sum_congr rfl fun _ _ => mul_comm ..) (this.trans (sum_congr rfl fun i _ => ?_))
      rw [map_mul, ← tk _ i.2]; refine congrArg₂ (· * ·) ?_ (io_eq _).symm
      simp only [zv, id, e, map_sum, map_mul, map_pow, sum_range]
      exact sum_congr rfl fun j _ => by rw [io_eq, io_eq, ← pt_eq, xw_map, Algebra.algebraMap_self_apply, xw]; rfl
    rw [filter_false_of_mem, card_empty]; omega
    rintro x - ⟨_, q, -, ρ, m, v⟩; cases (hv _ x.2).symm.trans q; refine v ?_
    rw [pt_eq, cmb_ev]; refine (c _ x.2 ρ m).symm.trans ((dE_tk _ m).symm.trans ?_)
    simp only [Pn.row, sum_range_succ, sum_range_zero, dE, dF, iF, io_eq]; unfold ek; ring_nf
  | m :: r, n, l, f, k, z, ⟨c, g⟩, u => by
    have p := Nat.two_pow_pos m.R
    have y : ∀ ρ i, m.k ≤ i → f (ρ + 2 ^ m.R * i) = 0 := fun ρ i v => z _ (k.2.1 ▸ (Nat.mul_le_mul_left _ v).trans (Nat.le_add_left ..))
    have q : ∀ i, (mle (Rn m.R (dE (h.rr l))) fun ρ => f (ρ + 2 ^ m.R * i)) = mle (Rn m.R (dE (h.rr l))) fun ρ => if ρ < 2 ^ m.R then f (ρ + 2 ^ m.R * i) else 0 := fun i => mle_cg fun ρ v => (if_pos (by simpa [Rn] using v)).symm
    obtain ⟨_, o⟩ : ∃ e, m.ok e := by cases r <;> exact ⟨_, k.2.2.2.2.1⟩
    exact ⟨_, fun ρ i => if ρ < 2 ^ m.R then f (ρ + 2 ^ m.R * i) else 0, ms_of e r m _ _ k.2.2.2.2 (fun i v => by simp only [y _ i v, mle_c]) g fun j v => by rw [add_assoc, add_comm 1]; exact u (j + 1) (Nat.succ_le_succ v),
      funext q ▸ on_of o (fun ρ i v => by split; exacts [y _ _ (by omega), rfl]) (by simp [Rn, Hv.cl]) fun X v => ⟨_, u 0 (Nat.zero_le _) X v, fun ρ a => by simp only [if_pos a]; exact (dE_tk _ a).trans (c X v ρ a)⟩,
      funext fun i => ((if_pos (Nat.mod_lt _ p)).trans (congrArg f (Nat.mod_add_div ..))).symm⟩
theorem tbW_of {o : Ov} (k : w.ok) (l : w.s.R ≤ 2 ^ w.l0.R) (c : ColsW h w t L) (u : ∀ j < w.ls.length + 2, ∀ X < (w.sh 0).t j * 2 ^ (w.sh 0).d j, U.getD j (fun _ => none) X = some ((L j X).take ((w.sh 0).w j)))
    (e : o.2.1 = h.cl (w.l0 :: w.ls) 0 ∧ (∀ j : Fin (w.s.r + 1), o.2.2.1 j = (iK (h.sd.getD (2 * j) 0), iK (h.sd.getD (2 * j + 1) 0))) ∧ o.2.2.2 = h.g) : w.Tb U o (tvW w t) := by
  have z : ∀ a i, 2 ^ w.l0.R ≤ a ∨ w.l0.k ≤ i → ek (tb0 w t a i) = 0 := fun a i v => by rw [tb0, if_neg (by omega)]; exact HiddenFolds.ek_0
  obtain ⟨_, p⟩ : ∃ e, w.l0.ok e := by have := k.2.1; cases y : w.ls <;> rw [y] at this <;> exact ⟨_, this.1⟩
  refine ⟨fun a i => ek (tb0 w t a i), ⟨_, ?_, on_of p z (by simp [e.1, Rn, Hv.cl]) fun X v => ⟨_, u 0 (by omega) X v, fun a _ => ?_⟩⟩, fun i => by rw [Shp.zb, if_neg (by simp [k.2.2.2.1.1])]; rfl⟩
  · dsimp only; rw [e.1, e.2.2]; exact ms_of e.2.1 _ _ _ _ k.2.1 (fun i v => by simp only [z _ i (.inr v), mle_c]) c.2 fun j v => by rw [add_comm]; exact u (j + 1) (by omega)
  rw [Shw.d0, TowerProofs.trunc]; split
  · rw [show (w.sh 0).w 0 = w.s.R from rfl, tk _ ‹_›, c.1 X v a ‹_›, enc, cmb_ev]; exact sum_congr rfl fun i m => by rw [tb0, if_pos ⟨‹_›, mem_range.1 m⟩]
  · exact (sum_eq_zero fun i _ => by rw [tb0, if_neg (by omega)]; exact mul_eq_zero_of_right _ HiddenFolds.ek_0).symm
#print axioms tbW_of
end RecursiveGate
