import TowerZeroKnowledge.ProductTreeListPhase
/-! On ANY table the written-out prover of the top stays in step with the verifier up to the eighth fold. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1)
variable {K Msg Cell S A α β γ δ V : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
  {enc : List K → Msg} {g : Tg K → K} {s : Src K Cell} {dK : Msg → ℕ → K} {n : ℕ} {sw : ℕ → ℕ} {sp : ℕ → ℕ → ℕ}
abbrev AL (enc : List K → Msg) (g : A → K) (p : PT A Cell β) (W : IP Msg Cell α) := Fq enc g (fun _ _ => True) p W
theorem rT_al {σ : Type} {π : Cell → Option K} {D w ix k N T u l} {st : List K → σ → Msg → K → σ} {v} :
    Fq enc g (fun a b => b.1 = a ∧ True) (rT π D w ix k N T u) (IP.rounds π l st N [] v) :=
  rq_fq (fun _ _ _ => True) (fun _ _ _ _ _ => trivial) _ _ _ trivial
theorem al_resid {φ : β → α → Prop} {p : QT K Cell β} {W : IP Msg Cell (α × List V)} {r} (a : Fq enc g (fun b o => φ b o.1) p W) :
    Fq enc g (fun b o => φ b o.1) p (resid r W) := Fq.mono a fun _ _ z => z
theorem al_bind {φ : β → α → Prop} {ψ : γ → δ → Prop} {p : QT K Cell β} {W : IP Msg Cell (α × List V)} {f k}
    (a : Fq enc g (fun b o => φ b o.1) p W) (t : ∀ b a, φ b a → Fq enc g (fun b o => ψ b o.1) (f b) (k a)) :
    Fq enc g (fun b o => ψ b o.1) (p.bind f) (bindR W k) := Fq.bind a fun b o z => Fq.mono (t b o.1 z) fun _ _ y => y
theorem qtree_al {kt kp} (F : ℕ → K) : ∀ k x (v : AV K n),
    Fq enc g (fun b o => (fun b (a : List K × AV K n) => a.1 = b) b o.1) (qtree s kt kp F k x) (mptree dK s sw sp kt kp k x v)
  | 0, _, _ => .ret rfl
  | k + 1, x, v => by
    refine Fq.bind rT_al ?_
    rintro _ ⟨r, w⟩ ⟨rfl, -⟩
    exact .send (al_resid (φ := fun b (a : List K × AV K n) => a.1 = b) (.chal fun y => qtree_al F k _ _))
theorem qlayers_al {Y : Sys K} {ni fi nJ W kl} : ∀ l x x' (v : AV K n),
    AL enc g (Y.qlayers s ni fi nJ W kl l x) (Y.mlayers dK s sw sp ni fi kl l x' v) := by
  have f : ∀ k l x x' (v : AV K n), AL enc g (Y.qfront s ni fi nJ W k l x) (Y.mfront dK s sw sp ni fi k l x' v) :=
    fun _ _ _ _ _ => Fq.bind rT_al fun _ _ _ => .send (al_resid (φ := fun _ _ => True) (.chal fun _ => .ret trivial))
  have q : ∀ k l a a' (v : AV K n), AL enc g (Y.qslot s ni fi nJ W k l a) (Y.mslot dK s sw ni fi k l a' v) :=
    fun _ _ _ _ _ => Fq.bind rT_al fun _ _ _ => .ret trivial
  intro l; induction l with
  | zero =>
    intro _ _ _; rw [Sys.qlayers, Sys.mlayers]
    exact al_bind (φ := fun _ _ => True) (ψ := fun _ _ => True) (f _ _ _ _ _) fun _ _ _ =>
      al_bind (φ := fun _ _ => True) (ψ := fun _ _ => True) (q _ _ _ _ _) fun _ _ _ => .ret trivial
  | succ l ih =>
    intro _ _ _; rw [Sys.qlayers, Sys.mlayers]
    exact al_bind (φ := fun _ _ => True) (ψ := fun _ _ => True) (f _ _ _ _ _) fun _ _ _ => .send (Fq.bind rT_al fun _ _ _ => .send
      (al_resid (φ := fun _ _ => True) (al_bind (φ := fun _ _ => True) (ψ := fun _ _ => True) (q _ _ _ _ _) fun _ _ _ =>
        al_bind (φ := fun _ _ => True) (ψ := fun _ _ => True) (ih _ _ _) fun _ _ _ => .ret trivial)))
theorem qpostG_al {P : Slot K} {x nJ W T0 t b m t' b' m'} {v : AV K n} :
    AL enc g (P.qpostG s x nJ W T0 t b m) (P.mpostG dK s sw x t' b' m' v) := by
  refine Fq.bind rT_al fun _ _ _ => ?_
  unfold Slot.qtail Slot.mtailG
  exact Fq.bind rT_al fun _ _ _ => .test fun _ => .send (al_resid (φ := fun _ _ => True)
    (.chal fun _ => Fq.bind rT_al fun _ _ _ => .ret trivial))
theorem qbatch_al {t : Split K} {TF k np nJ} {CL : ℕ → AV K n} {P P' : ℕ → Pair K} {B} :
    AL enc g (qbatch s t k np nJ P B) (mbatch dK s sw t TF k np CL P') :=
  .chal fun _ => Fq.bind rT_al fun _ _ _ => .send (al_resid (φ := fun _ _ => True) (.chal fun _ => .send
    (al_resid (φ := fun _ _ => True) (.chal fun _ => .ret trivial))))
theorem preS_al {P : Slot K} {a lb la L T c0 k0 p0 k1 kt kp} (U) :
    AL enc g ((P.preS s a lb la T c0 k0 p0 k1 kt kp).q U) (P.msort (n := n) a lb la L T dK s c0 sw sp k0 p0 k1 kt kp) := by
  refine .chal fun _ => al_bind (φ := fun b (a : List K × AV K n) => a.1 = b) (ψ := fun _ _ => True) (qtree_al _ _ _ _) ?_
  rintro _ ⟨c, v0⟩ rfl
  exact .send (Fq.bind rT_al fun _ _ _ => .send (al_resid (φ := fun _ _ => True)
    (al_bind (φ := fun b (a : List K × AV K n) => a.1 = b) (ψ := fun _ _ => True) (qtree_al _ _ _ _) fun _ _ _ => .ret trivial)))
namespace MkG
variable {P : Slot K} {Z : MkG K Cell P} {N : Core K Msg Cell S} {dX : S → T3 K} {pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))}
  {Y : Pre K Cell} {x : S} {T0 : List K → Prop} {f p : ℕ → K} {sl : List K → ℕ → K}
  (ha : ∀ g U, AL enc g (Y.q U) (pre x)) (hr : RL Y.r (pre x))
include ha hr
theorem q1_al {W} : Fq enc g (fun _ a => (a.1.2 ++ a.2.2).length = 7 + Y.r) (Z.q1 N dX Y x W) (Z.V1 N pre x) :=
  Fq.bind (.chal fun _ => Fq.safe (qlayers_al 3 _ _ _) (mlayers_rl _ _ _)) fun _ _ y =>
    Fq.bind (Fq.safe (ha _ _) hr) fun _ _ z => .ret (by simp [y.2, z.2])
theorem P0_al (nr : 7 + Y.r + 4 + Z.nc ≤ Z.nr) (D) : AL enc id (Z.P0 N dX pre Y x T0 enc f p sl) (Z.V7 N dX pre x D) := by
  have e : ∀ g : _ → IP Msg Cell (List K × (ℕ → K) × Val K × (ℕ → K)), (Z.mid N dX pre x).bind g = (Z.V1 N pre x).bind fun o => IP.bind (IP.send 8 fun u => IP.check ((o.1.2 ++ o.2.2).length + 4 + Z.nc ≤ Z.nr) <| IP.chal Z.c1 fun b =>
      let r := (o.1.2 ++ o.2.2).length
      bindR (P.mpostG N.dK N.s Z.sq (dX x) (Z.nc + 1) (fun k => if k < Z.nc then b.1.1 ^ (r + 4 + k + 1) else 1)
        (fun k => if k < Z.nc then (o.2.1 k).1 else ⟨List.ofFn b.2, fun p => ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn b.1.2) q * Z.Mx q p, cf (Z.FF o b.1.1).1⟩)
        (c ((Z.FF o b.1.1).1 0) + AV.sum (r + 4 + Z.nc) fun i => b.1.1 ^ (i + 1) • if i < r then c 0 else if i < r + 4 then M Z.sq 0 (N.dK u) (i - r) else c 0)) fun g =>
      mbatch N.dK N.s Z.sq N.sp N.TF Z.k3 6 (fun i => if i = 0 then g.2 else if i = 1 then c 0 else M Z.sq 0 (N.dK u) (i - 2))
        fun i => if i = 0 then ⟨i, g.1.1.U, g.1.1.w, g.1.1.pb⟩ else if i = 1 then ⟨i, 0, Z.w1 g.1.2, 0⟩ else ⟨i, (o.1.1 (i - 2)).1.U, (o.1.1 (i - 2)).1.w, 0⟩) g := fun g => by
    simp only [mid, V1, IP.assoc, IP.chal_b]; rfl
  rw [V7, IP.assoc, e]
  refine (q1_al ha hr).map.join.1.bind ?_
  rintro ⟨⟨l, t⟩, o⟩ _ ⟨rfl, r⟩
  dsimp only at r ⊢
  refine Fq.map (Fq.bind (φ := fun _ a => True ∧ a.2.length = 1 + 2) (.send ?_) ?_)
  · rw [IP.check, if_pos (by omega)]
    refine .chal fun b => Fq.safe ?_ (RL.bind (RL.any _ fun _ => RL.any _ fun _ _ => RL.resid (k := 0) (IP.safe_chal0 le_rfl fun _ => RL.any _ fun _ => rfl))
      fun _ => IP.safe_chal0 le_rfl fun _ => RL.any _ fun _ _ => RL.resid (IP.safe_chal0 le_rfl fun _ _ => RL.resid (k := 0) (IP.safe_chal0 le_rfl fun _ => rfl)))
    exact al_bind (φ := fun _ _ => True) (ψ := fun _ _ => True) qpostG_al fun _ _ _ => Fq.left qbatch_al
  rintro e ⟨⟨_, v⟩, rs⟩ ⟨-, w⟩
  rw [IP.check, if_pos w.le, IP.bind]
  exact Fq.bind rT_al fun _ _ _ => .chal fun _ => .ret trivial
end MkG
end TowerProofs
