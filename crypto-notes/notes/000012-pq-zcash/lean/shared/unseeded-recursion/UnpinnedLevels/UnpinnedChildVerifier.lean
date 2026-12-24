import Unseeded.UnpinnedChildVerifier
import UnpinnedLevels.UnpinnedTextAccepted
import RecursiveGate.LayerHistory
import RecursiveGate.Shape
/-! UNPINNED SHAPES: the child's text is a verifier, in any layout of whole messages that has its trees. -/
namespace RecursiveGate
open CompiledCircuits TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.WholeMessageStep
open TowerProofs (mle)
attribute [local irreducible] Wp
variable (w : Shw) (N : Fr FF TowerProofs.ChildLayoutSteps.Cell) (p : Pt)
noncomputable def cfU (j : ℕ) : FF := (if w.s.k0 = 7 ∧ (j = 2 ∨ j = 8) then p.al ^ 9 else 1) * N.cf p.mu p.al p.xz j
/-- both claims are true, as Rg.Tru -/
def TruU (v1 v2 : FF) : Prop := v1 = ∑ c ∈ Finset.range 64, mle p.rl (fun j => (if w.s.k0 = 7 then (wf N (w.s.nb - 11)).M p.al p.gp else N.M (p.gp.headD 0) p.al p.xz) (j + 256 * c)) * p.s c ∧
  v2 = mle p.rw fun y => ∑ j ∈ Finset.range 32, cfU w N p j * mle (p.xz.drop 6) (N.Mg j · y)
variable {w N p} {P : Hp} {ρ : Env} {B : ℕ → NodeText.Cu → Prop} {Ms} {O : P.Ok ρ B Ms} {Y : WholeMessageStep.Lay} {x : Y.X} {t : Tw P}
theorem wp_cf (i : O.Inv Y x t) (g a n) : Wp ρ B (t.cf g a n) fun l => vs ρ l = cnf (O.hist t) (min g 1) a n := (wp_need _).bind fun _ l => .pure <| (map_R ..).trans <| R_cg fun j c => by
  have l : a + j < t.hs.length := by have := of_decide_eq_true l; omega
  have := (i.2 _ (getElem_mem l)).2
  simp only [cn, Hp.Ok.hist, getD_eq_getElem?_getD, getElem?_map, getElem?_eq_getElem l, Option.map_some, Option.getD_some]
  obtain e | e : min g 1 = 0 ∨ min g 1 = 1 := by omega
  all_goals rw [e]
  exacts [congrArg iF (T.ext (congrArg (·.a) this) (congrArg (·.b) this) (congrArg (·.c) this)).symm, congrArg iF (T.ext (congrArg (·.b) this) (congrArg (·.c) this) (congrArg (·.d) this)).symm]
theorem wp_ru (i : O.Inv Y x t) (g) : ∀ (l : List Ln) n a, Wp ρ B (t.ru g (l.map lq) (lq n) a) fun r => vs ρ r = ru (O.hist t) (min g 1) l n a
  | [], _, _ => wp_cs i ..
  | _ :: l, _, _ => (wp_cf i ..).bind fun _ p => (wp_ru i g l ..).bind fun _ q => .pure ((vs_app ..).trans (congrArg₂ _ p q))
theorem wp_end (i : O.Inv Y x t) (d n a y) : Wp ρ B (t.end w.s.gf (NodeText.sp w.s d) (lq w.l0) (w.ls.map lq) n a y) fun u => let G := O.hist t; let z := w.s.zk.toNat; let r := ru G (min w.s.gf 1) w.ls w.l0 (a + 10 + z + w.s.k0 + z)
    u = (y, t.hs) ∧ t.n = n ∧ NodeText.ev ρ y.al = cn G a ∧ vs ρ y.rl = cns G (a + 1) 8 ∧ vs ρ y.s = Rn 64 (dE (G.getD (a + 9 + z) default).1) ∧ vs ρ y.rw = r.take (8 - w.s.k0) ++ cnf G (min w.s.gf 1) (a + 10 + z) w.s.k0 ++ r.drop (8 - w.s.k0) := by
  unfold Tw.end
  wp wp_need _ with -, l; wp wp_cs i .. with _, a1; wp wp_tie .. with -, b1; wp wp_cs i .. with _, a2; wp wp_tie .. with -, b2; wp wp_tie .. with -, b3; wp wp_cf i .. with _, a3; wp wp_ru i .. with _, a4; wp wp_tie .. with -, b4
  exact .pure ⟨rfl, of_decide_eq_true l, (cons.inj (b1.trans a1)).1, b2.trans a2, b3.trans (ms_eq O ..), by rw [b4, vs_app, vs_app, vs_take, vs_drop, a3, a4]; rfl⟩
theorem lvu {H : Hl} {Ω : H.Ok ρ B} : ∀ (ls : List Ln) n l W, chainU ls n → (∀ j t, Ω.Lv (l + j) (((n :: ls).map (·.d)).getD j 0) t ((W :: ls.map fun n : Ln => 3 * 2 ^ n.R).getD j 0)) → Lvu Ω (ls.getLastD n).k ls n l W
  | [], _, _, _, c, h => ⟨h 0 _, c.1.2.1, rfl⟩
  | _ :: r, _, l, _, c, h => ⟨h 0 _, c.2.2.1, by rw [getLastD_cons]; exact lvu r _ _ _ c.2.2.2.2 fun j t => Nat.add_right_comm l j 1 ▸ h (j + 1) t⟩
attribute [local irreducible] mle Wf.M Finset.sum in
/-- L = the number of steps -/
theorem ver_u (O : P.Ok ρ B Ms) (o : w.okU) (z : SzU w) {d ky xs} {z0 : List Tm → List Tm} (L kl Gm) (e : ∀ l, Y.rt x l = route (((w.l0 :: w.ls).map (·.d)).getD l 0) ∧ Y.nw x l = ((NodeText.sp w.s d).w0 :: w.ls.map fun n : Ln => 3 * 2 ^ n.R).getD l 0)
    (f : ∀ m z, (∀ t ∈ z0 m, t.v ρ = 0) → (ms z).drop 4 = (vk ρ m).take 124 → Y.hd z = x) (k : D4 ρ ky = Y.key) :
    Wp ρ B (verUH (qU w) w.s.gf (NodeText.sp w.s d) (lq w.l0) (w.ls.map lq) P (Y.en x) (Y.cm x) z0 L ky xs) fun u => let y := u.1; let G := u.2.map fun u => (vk ρ u.1, O.cl u.2.2); let p := ptU w G; let N := w.N kl Gm (vk ρ xs)
      (Y.Run Ms x L G (D4 ρ y.st) ∧ (G.headD default).1 = vk ρ xs ∧ (G.map fun y => (y.2 0).lo).getLastD Y.key = D4 ρ y.st) ∧
      ((NodeText.ev ρ y.al = p.al ∧ NodeText.ev ρ y.a2 = p.al ^ 2) ∧ vs ρ y.gp = p.gp ∧ vs ρ y.xz = p.xz ∧ vs ρ y.rl = p.rl ∧ vs ρ y.rw = p.rw) ∧
      (vs ρ y.s = Rn 64 p.s ∧ vs ρ y.cf = Rn 32 (cfU w N p) ∧ (w.s.k0 ≠ 7 → NodeText.ev ρ y.s6 = N.s6 (p.gp.headD 0) ∧ NodeText.ev ρ y.s6 ≠ 0)) ∧ (TruU w N p (NodeText.ev ρ y.v1) (NodeText.ev ρ y.v2) → ∃ e a, Y.Acc Ms x (w.VU kl Gm) G ((vk ρ xs, e), a)) := by
  have f' := f; have lv := lvu (Ω := O.whole Y x f) _ _ 0 _ o.1 fun j _ => by rw [zero_add]; exact e j
  have hd : ∀ {t u v : Tw P}, (O.whole Y x f).Ini ky t → Hed (O.whole Y x f) xs t u v → O.Inv Y x v → (Y.Run Ms x v.n (O.hist v) (D4 ρ v.st) ∧ ((O.hist v).headD default).1 = vk ρ xs ∧ ((O.hist v).map fun y => (y.2 0).lo).getLastD Y.key = D4 ρ v.st) ∧
      O.Co u ((O.hist v).getD 1 default).2 := fun {t _ _} t0 ⟨_, _, s1, s2, s3⟩ i => by
    obtain ⟨r1, ⟨q, r2⟩, r3⟩ := reach s2 s3 Y.key; rw [s1.2.2.2.1, show O.hist t = [] from congrArg (map _) t0.2.2.2] at r2; rw [s1.2.2.1, t0.1] at r1
    exact ⟨⟨i.1 (r1 ▸ k), r2 ▸ rfl, r3⟩, r2 ▸ s2.2.1⟩
  have sm : ∀ {l : List E} {s} (F : ℕ → FF), vs ρ l = Rn 64 s → ∑ c ∈ Finset.range 64, F c * s c = ∑ c ∈ Finset.range 64, F c * fn ρ l c := fun F b => Finset.sum_congr rfl fun j m => congrArg _ ((congrFun (fn_of b).2 j).trans (if_pos (Finset.mem_range.1 m))).symm
  rw [verUH]; unfold SzU at z; unfold ptU TruU cfU; refine .ite (fun c : w.s.k0 = 7 => ?_) fun c : ¬ w.s.k0 = 7 => ?_
  · unfold verUW; rw [if_pos c] at z; have zk : w.s.zk = false := by have := o.2.2; rw [if_pos c] at this; exact this.1
    wp wp_verWU kl xs o ky ⟨c, z.1, z.2.1⟩ (by omega) ((show (NodeText.sp w.s d).w0 = w.s.R by simp [Sp.w0, NodeText.sp, zk, z.2.2.1]) ▸ lv) with ⟨f, rw, v2, v⟩, ⟨⟨-, i⟩, t, u, t0, ⟨s, mu⟩, a, h⟩
    wp wp_cs i .. with _, a2; wp wp_tie .. with -, b2; wp wp_cs i .. with _, a3; wp wp_cs i .. with _, a4; wp wp_tie .. with -, b3
    refine (wp_end i ..).mono ?_; rintro _ ⟨rfl, n, b1, b4, b6, b5⟩; obtain ⟨r, s⟩ := hd t0 s i; obtain ⟨h, hv⟩ := h Gm; rw [vs_app, a3, a4] at b3; rw [a2] at b2; replace mu := (mu _ s).trans (congrArg (· ^ _) (show _ = cn (O.hist v) 1 4 from rfl))
    simp only [eq_true c, true_and, NodeText.sp, Hp.Ok.hist, if_true] at b1 b2 b3 b4 b5 b6 mu ⊢; rw [← b1, ← b2, ← b3, ← b4, ← b5, ← mu]
    exact ⟨n ▸ r, ⟨⟨rfl, (fn_vs ..).trans (by rw [h.sel]; rfl)⟩, rfl, rfl, rfl, rfl⟩, ⟨b6, by rw [vs_eq, h.cf.1]; exact R_cg h.cf.2, (absurd c ·)⟩, fun c => ⟨_, _, (Hp.Ok.Kp.acc O t0 k (hv (c.1.trans (sm _ b6)) c.2)).1⟩⟩
  · unfold verUN; rw [if_neg c] at z
    wp wp_verU kl xs o ky z lv with ⟨f, rw, v2, v⟩, ⟨⟨-, i⟩, h, t, u, t0, ⟨s, mu⟩, e, a, hv⟩
    wp wp_cs i .. with _, a2; wp wp_tie .. with -, b2; wp wp_cs i .. with _, a3; wp wp_tie .. with -, b3
    refine (wp_end i ..).mono ?_; rintro _ ⟨rfl, n, b1, b4, b6, b5⟩; obtain ⟨r, s⟩ := hd t0 s i; rw [a3] at b3; rw [a2] at b2; replace mu := mu.trans (congrArg (· ^ _) (show cn (O.hist v) 1 0 = _ from Option.some.inj (co_ch (Ω := O.whole Y x f') s)).symm)
    simp only [eq_false c, false_and, one_mul, NodeText.sp, Hp.Ok.hist, if_false] at b1 b2 b3 b4 b5 b6 mu ⊢; rw [← b1, ← b2, ← b3, ← b4, ← b5, ← mu]
    exact ⟨n ▸ r, ⟨⟨rfl, (fn_vs ..).trans (by rw [h.sel]; rfl)⟩, rfl, rfl, rfl, rfl⟩, ⟨b6, by rw [vs_eq, h.cf.1]; exact R_cg h.cf.2, fun _ => h.s6⟩, fun c => ⟨_, _, (Hp.Ok.Kp.acc O t0 k (hv Gm (c.1.trans (sm _ b6)) c.2)).1⟩⟩
#print axioms ver_u
end RecursiveGate
