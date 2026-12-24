import UnpinnedLevels.UnpinnedShapeNumbers
import RecursiveGate.HonestWideTrees
/-! The honest log, unpinned shapes: honest columns in every tree and the folded last message make the committed table THE named one; outputs and roots read off the run. -/
open Finset Polynomial Classical
set_option linter.deprecated false
set_option linter.ambiguousOpen false
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep SeededPinCounts
open HiddenFolds (ek ptE xw cmb_ev)
variable (h : Hv) (e l3 : List K) (w : Shw) (t : ℕ → ℕ → K) (L : ℕ → ℕ → List K) (G : Sg)
/-- segment c holds root l, or the last message h.g; o = place of a fold coin -/
def Hv.OfU (o : ℕ) : List Ln → ℕ → ℕ → ℕ → Prop
  | [], k, _, c => h.g = (G.getD c default).1.take (3 * k + 1)
  | n :: r, _, l, c => h.rt l = w4 (G.getD c default).1 0 ∧ Rn n.R (dE (h.rr l)) = cnf G o (c + 2) n.R ∧ OfU o r n.k (l + 1) (c + 2 + n.R)
/-- first row round -/
def aU : ℕ := if w.s.k0 = 7 then 2 * w.s.nb + 23 else 21 + w.s.nb + 2 * w.s.zk.toNat
def Hv.Un : Prop := let s := w.s; let a := aU w; let o := min s.gf 1; h.rt 0 = w4 (G.getD 1 default).1 0 ∧ e = ((G.getD 1 default).1.drop 4).take (if s.zk then s.R + 2 + s.ns else 0) ∧ Rn s.k0 (dE (h.rr 0)) = cnf G o a s.k0 ∧
  dE l3 0 = (if s.zk then cn G (a + s.k0) o else 1) ∧ h.OfU G o w.ls w.l0.k 1 (a + s.k0 + s.zk.toNat)
def ColU : List Ln → ℕ → ℕ → (ℕ → FF) → Prop
  | [], k, _, f => ∀ i < k, f i = dE h.g i
  | n :: r, _, l, f => Col (n.t * 2 ^ n.d) n.R n.k (L l) f ∧ ColU r n.k (l + 1) fun i => mle (Rn n.R (dE (h.rr l))) fun ρ => f (ρ + 2 ^ n.R * i)
/-- the fold of tree 0 -/
noncomputable def fU : ℕ → FF := trunc w.l0.k fun p => mle (Rn w.s.k0 (dE (h.rr 0))) (trunc w.s.R fun a => ek (t a p)) + if w.s.zk then dE l3 0 * iF ⟨t w.s.R p, t (w.s.R + 1) p, t (w.s.R + 2) p⟩ else 0
def ColsU : Prop := (∀ X < w.l0.t * 2 ^ w.l0.d, ∀ a < w.s.R + 3 * w.s.zk.toNat, w.s.un e (L 0 X) a = enc w.l0.k (t a) X) ∧ ColU h L w.ls w.l0.k 1 (fU h l3 w t)
def tvU : Asg := fun y => tvW w t (y + 256 * w.s.zb)
/-- what the run returns -/
def OutU (o : Ov) : Prop := o.1.2 = e ∧ o.2.1 = Rn w.s.k0 (dE (h.rr 0)) :: ((if w.s.k0 = 7 then [] else [[dE l3 0]]) ++ h.cl w.ls 1) ∧ o.2.2.2 = h.g
variable {h e l3 w t L G} {U : List (Tab (List K))}
theorem okU_hd : ∀ {r n}, chainU r n → ∃ e, n.okU e
  | [], _, k => ⟨_, k⟩
  | _ :: _, _, k => ⟨_, k.1⟩
theorem mu_of : ∀ r (n : Ln) l f, chainU r n → Sup n.k f → ColU h L r n.k l f → (∀ j m, r[j]? = some m → ∀ X < m.t * 2 ^ m.d, U.getD (l + j) (fun _ => none) X = some ((L (l + j) X).take (3 * 2 ^ m.R))) →
    w.pU.Mu U h.g (r.map (·.lw dE)) n.k l (h.cl r l) f
  | [], n, l, f, _, z, c, _ => funext fun i => by unfold TowerProofs.trunc; split; exacts [c i ‹_›, z i (not_lt.1 ‹_›)]
  | m :: r, n, l, f, k, z, ⟨c, g⟩, u => by
    have p := Nat.two_pow_pos m.R
    have y : ∀ ρ i, m.k ≤ i → f (ρ + 2 ^ m.R * i) = 0 := fun ρ i v => z _ (k.2.1 ▸ (Nat.mul_le_mul_left _ v).trans (Nat.le_add_left ..))
    have q : ∀ i, (mle (Rn m.R (dE (h.rr l))) fun ρ => f (ρ + 2 ^ m.R * i)) = mle (Rn m.R (dE (h.rr l))) fun ρ => if ρ < 2 ^ m.R then f (ρ + 2 ^ m.R * i) else 0 := fun i => mle_cg fun ρ v => (if_pos (by simpa [Rn] using v)).symm
    obtain ⟨_, o⟩ := okU_hd k.2.2.2.2
    exact ⟨_, fun ρ i => if ρ < 2 ^ m.R then f (ρ + 2 ^ m.R * i) else 0, mu_of r m _ _ k.2.2.2.2 (fun i v => by simp only [y _ i v, mle_c]) g fun j _ v => by rw [add_assoc, add_comm 1]; exact u (j + 1) _ v,
      funext q ▸ on_of (s := w.s) o (fun ρ i v => by split; exacts [y _ _ (by omega), rfl]) (by simp [Rn, Hv.cl]) fun X v => ⟨_, u 0 _ rfl X v, fun ρ a => by simp only [if_pos a]; exact (dE_tk _ a).trans (c X v ρ a)⟩,
      funext fun i => ((if_pos (Nat.mod_lt _ p)).trans (congrArg f (Nat.mod_add_div ..))).symm⟩
theorem tbU_of {kl} {o : Ov} (k : w.okU) (l : w.s.R ≤ 2 ^ w.s.k0 ∧ (w.s.k0 = 7 → w.s.ns = 0)) (c : ColsU h e l3 w t L) (hu : ∀ X < w.l0.t * 2 ^ w.l0.d, U.getD 0 (fun _ => none) X = some ((L 0 X).take (w.s.ns + w.s.R + 3 * w.s.zk.toNat)))
    (u : ∀ j m, w.ls[j]? = some m → ∀ X < m.t * 2 ^ m.d, U.getD (1 + j) (fun _ => none) X = some ((L (1 + j) X).take (3 * 2 ^ m.R))) (q : OutU h e l3 w o) : w.TbU kl U o (tvU w t) := by
  obtain ⟨e1, e2, e3⟩ := q; obtain ⟨_, p⟩ := okU_hd k.1; have r := k.2.1.1; have mu := mu_of (w := w) _ _ _ _ k.1 (fun i v => if_neg (not_lt.2 v)) c.2 u
  have un : ∀ X < w.l0.t * 2 ^ w.l0.d, ∀ a < w.s.R + 3 * w.s.zk.toNat, w.s.un e ((L 0 X).take (w.s.ns + w.s.R + 3 * w.s.zk.toNat)) a = ∑ i ∈ range w.l0.k, xw (ptE X) i * ek (t a i) := fun X m a n => by
    rw [← enc_eq, ← c.1 X m a n, Shp.un, Shp.un, gt _ (by omega)]; exact congrArg _ (sum_congr rfl fun i m => by rw [gt _ (by have := mem_range.1 m; omega)])
  unfold Shw.TbU; by_cases y : w.s.k0 = 7 <;> simp only [y, if_true, if_false] <;> rw [e2, e3]
  · have zk := ((if_pos y).mp k.2.2).1; have z : ∀ a i, 2 ^ w.l0.R ≤ a ∨ w.l0.k ≤ i → ek (tb0 w t a i) = 0 := fun a i v => by rw [tb0, if_neg (by rw [r] at v; omega)]; exact HiddenFolds.ek_0
    refine ⟨fun a i => ek (tb0 w t a i), ⟨_, ?_, on_of (s := w.s) p z (by simp [Rn, r]) fun X v => ⟨_, hu X v, fun a _ => ?_⟩⟩, fun i => rfl⟩
    · rw [if_pos y]; refine (funext fun i => ?_ : (fun i => mle (Rn w.s.k0 (dE (h.rr 0))) fun a => ek (tb0 w t a i)) = fU h l3 w t) ▸ mu; rw [fU, TowerProofs.trunc, zk]; split
      · exact (congrArg (mle _) (_root_.funext fun a => by simp only [TowerProofs.trunc, tb0, ‹i < _›, and_true, apply_ite ek, show ek 0 = 0 from HiddenFolds.ek_0])).trans (add_zero _).symm
      · simp only [z _ i (.inr (not_lt.1 ‹_›)), mle_c]
    rw [Shw.d0, TowerProofs.trunc]; split
    · have := un X v a (by omega); rw [Shp.un, l.2 y, sum_range_zero, add_zero, zero_add a] at this; rw [l.2 y, this]; exact sum_congr rfl fun i m => by rw [tb0, if_pos ⟨‹_›, mem_range.1 m⟩]
    · exact (sum_eq_zero fun i _ => by rw [tb0, if_neg (by omega)]; exact mul_eq_zero_of_right _ HiddenFolds.ek_0).symm
  let f : ℕ → ℕ → FF := fun ρ => trunc w.l0.k fun i => if ρ = 0 then (if w.s.zk then iF ⟨t w.s.R i, t (w.s.R + 1) i, t (w.s.R + 2) i⟩ else 0) else trunc w.s.R (fun a => ek (t a i)) (ρ - 1)
  have ev : ∀ X < w.l0.t * 2 ^ w.l0.d, ∀ ρ, ∑ i ∈ range w.l0.k, xw (ptE X) i * f ρ i = w.s.dc e ((L 0 X).take (w.s.ns + w.s.R + 3 * w.s.zk.toNat)) ρ := fun X m ρ => by
    rw [sum_congr rfl fun i m => by rw [show f ρ i = _ from if_pos (mem_range.1 m)], Shp.dc]; unfold TowerProofs.trunc; split_ifs with p z z
    · have : w.s.zk.toNat = 1 := by rw [z]; rfl
      rw [sum_range_succ, sum_range_succ, sum_range_one, un X m _ (by omega), un X m _ (by omega), un X m _ (by omega)]; simp only [iF3, mul_sum, ← sum_add_distrib, add_zero]; exact sum_congr rfl fun _ _ => by ring
    · simp
    · rw [un X m _ (by omega)]
    · simp
  have hd : U.headD (fun _ => none) = U.getD 0 fun _ => none := by cases U <;> rfl
  have ag : ∀ x, x ∈ ag ptE (w.l0.t * 2 ^ w.l0.d) w.l0.k (2 ^ w.s.k0 + 1) (fun x => (U.getD 0 (fun _ => none) x).map (w.s.dc e)) f := fun x =>
    mem_filter.2 ⟨mem_univ _, _, congrArg (Option.map _) (hu _ x.2), fun ρ _ => by rw [cmb_ev]; exact ev _ x.2 ρ⟩
  have an : ∀ I : Finset (Fin (w.l0.t * 2 ^ w.l0.d)), (∀ x, x ∈ I) → w.l0.a ≤ #I := fun I i => by rw [eq_univ_of_forall i, card_fin]; exact p.2.2.2.2.2.1
  refine ⟨f, ?_, fun y => ?_⟩
  · simp only [NarrowIop.DecU, NarrowIop.Cd, show ∀ mb, (w.bU mb).kd = w.l0.k by simp [NarrowIop.kd, Pn.k], show ∀ mb, (w.bU mb).pt = ptE from fun _ => funext pt_eq, hd, e1, if_neg y]
    refine ⟨⟨fun ρ i m => ?_, an _ ag⟩, _, mu, an _ fun x => mem_filter.2 ⟨mem_univ _, _, hu _ x.2, ?_⟩, fun x _ => ag x⟩
    · simp only [f, TowerProofs.trunc]; split_ifs <;> first | rfl | omega
    rw [sub_eq_zero, ip, ← sum_subset (range_mono p.2.1.1) fun i _ m => mul_eq_zero_of_right _ (if_neg (by simpa using m)), show w.pU.pK = ptE from funext pt_eq]
    simp only [NarrowIop.col, List.singleton_append, List.getD_cons_zero, List.getD_cons_succ, ← ev _ x.2, mle_s, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i m => by simp only [fU, f, TowerProofs.trunc.eq_1 w.l0.k, mem_range.1 m, if_true, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, mul_add, mul_ite, mul_zero, mul_left_comm]
  · simp only [NarrowIop.wd, f, tvU, tvW, tb0, r, TowerProofs.trunc, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]; split_ifs <;> first | (exfalso; omega) | with_reducible rfl | exact HiddenFolds.ek_0.symm
#print axioms tbU_of
end RecursiveGate
