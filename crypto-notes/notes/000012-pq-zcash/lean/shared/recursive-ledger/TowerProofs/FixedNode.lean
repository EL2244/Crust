import TowerProofs.PlainLayers
/-! The fixed node: the statement follows the pins; skip or plain layers; computable term VF and its theorem. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
variable {K Msg Cell S α : Type} [Field K]
section
variable [DecidableEq K] (dK : Msg → ℕ → K) (s : Src K Cell) (X : ℕ)
structure PlE (K : Type) where
  C : ℕ → K → List K → List K → K
  (W U : ℕ → K → List K → Ev K)
  w : ℕ → List K → List K → ℕ → Ev K
def pfrontX (ni : ℕ) (e : PlE K) (l : ℕ) (c : List K) (v : K) : IP Msg Cell (List K × List K × K × K) :=
  (roundsL (1 + X + 64) (s.ch 1) (fun _ => 4) (fun rs v m r => v + c.getD rs.length 0 * (dK m 0 + dK m 1) + r * (dK m 0 + r * dK m 1)) (ni + 13) [] v).bind fun a => send 6 fun m =>
  check (a.2 = dK m 0 * dK m 1 + dK m 2) <| chalL (2 + X + 64) (s.ch 2) fun al => .ret (a.1.take ni, a.1.drop ni, al, dK m 2 + al * (dK m 0 + al * dK m 1) + e.C l al (a.1.drop ni) (a.1.take ni))
def pslotX (ns : ℕ → ℕ) (e : PlE K) (l : ℕ) (a : List K × List K × K × K) (v : K) : IP Msg Cell (ClX K) :=
  (qr dK s X (ns l) v).bind fun b => .ret ⟨b.2, fun r => e.U l a.2.2.1 a.2.1 (b.1 ++ r), e.w l a.1 b.1, fun _ => 0⟩
def playersX (ni : ℕ) (ns : ℕ → ℕ) (e : PlE K) : ℕ → List K → K → IP Msg Cell (ℕ → ClX K)
  | 0, c, v => (pfrontX dK s X ni e 0 c v).bind fun a => (pslotX dK s X ns e 0 a a.2.2.2).bind fun c => .ret fun _ => c
  | l + 1, c, v => (pfrontX dK s X ni e (l + 1) c v).bind fun a => send 2 fun m => (qr dK s X 13 (dK m 0)).bind fun q => send 2 fun b => check (q.2 = e.W (l + 1) a.2.2.1 a.2.1 q.1 * dK b 0) <|
      (pslotX dK s X ns e (l + 1) a (a.2.2.2 + dK m 0)).bind fun c => (playersX ni ns e l (a.1 ++ q.1) (dK b 0)).bind fun o => .ret fun j => if j = l + 1 then c else o j
/-- The verifier of the fixed unmasked formats -/
def VF (lay : IP Msg Cell (ℕ → ClX K)) (dp nl lag : ℕ) (xg xc : List K → List K) (TF : ℕ → K) (L0 : LvX K Cell S) (Ls : List (LvX K Cell S)) (mid : S → IP Msg Cell (ℕ → ClX K)) :
    IOP Msg Cell S (S × List (List K) × (ℕ → K)) :=
  L0.comX dK fun P => .commit 1 <| .read 1 0 fun x => .send lag fun _ => lay.andThen fun c => ((mid x).bind fun g =>
    batchX dK s X xg xc TF (nl + (dp + 1)) fun k => if k < nl then g k else c (k - nl)).andThen fun b => (opnX dK s X Ls L0 0 2 P b.1 b.2).bind fun o => .ret (x, o)
end
variable [Fintype K] [CharP K 2]
namespace Core
open Classical
variable (N : Core K Msg Cell S) (mid : S → IP Msg Cell (ℕ → Cl2 K))
noncomputable def VS (lay : IP Msg Cell (ℕ → Claim K)) : IOP Msg Cell S (S × List (List K) × (ℕ → K)) :=
  N.L0.com N.dK fun P => .commit 1 <| .read 1 0 fun x => lay.andThen fun c => ((mid x).bind fun g =>
    batch N.dK N.s N.sp N.TF (N.nl + (N.dp + 1)) (N.nl + (N.dp + 1)) (fun k => if k < N.nl then (g k).v else (c (k - N.nl)).v) (N.pair g c)).andThen fun b =>
    (opn N.dK (N.s.ch 1) N.Ls N.L0 0 2 P b.1 b.2).bind fun o => .ret (x, o)
variable [Fintype Cell] {N mid} {ε : ℝ} (h : N.OK ε)
include h
theorem soundS {lay} (hl : ∀ W, (∀ J u, Bit (W J u)) → ¬ N.Y.Rows N.nJ W N.dp → Safe ε (fun c => ∃ j ≤ N.dp, (c j).False N.nJ W) lay) {R : S → T2 K → Prop} (hm : ∀ W, (∀ J u, Bit (W J u)) → ∀ x, ¬ R x W → Safe ε (fun g => ∃ l < N.nl, (g l).False N.nJ W) (mid x)) :
    IOP.Safe ε (fun T o => (T[1]?.bind fun t => t 0) = some o.1 ∧ N.Y.Rows N.nJ (N.X T o) N.dp ∧ R o.1 (N.X T o)) (N.VS mid lay) [] := by
  obtain ⟨θ, o⟩ := h.L0
  refine Lv.com_safe _ o fun u P f hp t m em => ?_
  have op := fun t => opn_safe N.dK h.s.1 (h.s.d 1) N.Ls N.L0 o h.Ls (T := [] ++ [u] ++ [t]) (l := 0) (n := 2) ⟨rfl, two_pos⟩ hp
  by_cases hf : ∀ i, f i ^ 2 ^ 32 = f i
  swap
  · exact (safe_true h.s.1 _ fun _ => trivial).andThen fun _ _ => (safe_true h.s.1 _ fun _ => trivial).andThen fun b _ => (IOP.safe_bind _ _ _).mpr
      (IOP.Safe.mono le_rfl (fun T a _ y => absurd (sub h (hp.sup o) y.2.2) hf) (op _ _ _))
  have hW : ∀ J u, Bit (N.bits f J u) := fun _ _ => h.cd _ _
  refine Safe.andThen (φ := fun c => ¬ N.Y.Rows N.nJ (N.bits f) N.dp → ∃ j ≤ N.dp, (c j).False N.nJ (N.bits f)) ?_ fun c x =>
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
variable [DecidableEq K] [Fintype Cell] {dK : Msg → ℕ → K} {s : Src K Cell} {X : ℕ}
structure PlE.Exact (e : PlE K) (Y : Sys K) (ni : ℕ) (fi : ℕ → ℕ × ℕ × ℕ) (nJ : ℕ) : Prop where
  c : ∀ l al p r, p.length = 13 → r.length = ni → e.C l al p r = ip 7 (Sys.tp (Y.c l) al p) (Sys.pf fi r (Y.ct l))
  W : ∀ l al p, p.length = 13 → Ext 13 (e.W l al p) fun x => Sys.tp (Y.t l) al p x + al ^ 3 * if Y.out x then eqT p x else 0
  U : ∀ l al p, p.length = 13 → Ext (Y.ns l + 11) (e.U l al p) (Sys.tp (Y.w l) al p)
  w : ∀ l r b j, r.length = ni → b.length = Y.ns l → Ext nJ (e.w l r b j) fun J =>
    push (range (2 ^ Y.ns l) ×ˢ range (2 ^ ni)) (fun x => eqT b x.1 * eqT r x.2) (fun x => Y.pl l (fi x.2).1 (fi x.2).2.1 (fi x.2).2.2 x.1) J ^ 2 ^ j
theorem players_sim {e : PlE K} {Y : Sys K} {ni fi nJ} (he : e.Exact Y ni fi nJ) (l) : ∀ c v,
    Sim (fun a b => ∀ j, (a j).Rep nJ (b j).v (b j).U (b j).w 0) (playersX dK s X ni Y.ns e l c v) (Y.players dK s ni fi l c v) := by
  have f : ∀ l c v, Sim (fun a b => a.2.1.length = 13 ∧ a.1.length = ni ∧ b = ⟨0, a.1, Sys.tp (Y.w l) a.2.2.1 a.2.1,
      fun x => Sys.tp (Y.t l) a.2.2.1 a.2.1 x + a.2.2.1 ^ 3 * if Y.out x then eqT a.2.1 x else 0, a.2.2.2⟩) (pfrontX dK s X ni e l c v) (Y.pfront dK s ni fi l c v) := fun l c v =>
    sim_rounds fun a x => sim_send fun _ => sim_check id fun _ => sim_chal fun _ => sim_ret ⟨by simp [x], by simp [x], by simp only; rw [he.c _ _ _ _ (by simp [x]) (by simp [x])]⟩
  have g : ∀ l a v UW v', a.2.1.length = 13 → a.1.length = ni → Sim (fun a b => a.Rep nJ b.v b.U b.w 0) (pslotX dK s X Y.ns e l a v)
      (Y.pslot dK s ni fi l ⟨0, a.1, Sys.tp (Y.w l) a.2.2.1 a.2.1, UW, v'⟩ v) := fun l a v _ _ h h' =>
    sim_rounds fun b hb => sim_ret ⟨rfl, fun r hr => by simp only; rw [he.U _ _ _ h _ (by simp [hb, hr]), mle, mle, folds_append], fun j => he.w _ _ _ j h' hb, fun r _ => by simp [mle_eq, ip]⟩
  induction l with
  | zero => exact fun c v => (f 0 c v).bind fun a b x => by rw [x.2.2]; exact (g _ _ _ _ _ x.1 x.2.1).bind fun _ _ y => sim_ret fun _ => y
  | succ l ih =>
    refine fun c v => (f _ c v).bind fun a b x => ?_
    rw [x.2.2]
    exact sim_send fun m => sim_rounds fun q hq => sim_send fun b => sim_check (fun y => by rwa [he.W _ _ _ x.1 _ hq] at y) fun _ =>
      (g _ _ _ _ _ x.1 x.2.1).bind fun _ _ y => (ih _ _).bind fun _ _ z => sim_ret fun j => by split_ifs; exacts [y, z j]
theorem vf_sim {ε} {N : Core K Msg Cell S} (h : N.OK ε) (hx : ∀ r, r.length = 11 → (N.sp.xg r).length = 6)
    {L0 : LvX K Cell S} {Ls} (e0 : N.L0 = L0.toLv) (e1 : N.Ls = Ls.map (·.toLv)) (hL : ∀ L ∈ L0 :: Ls, L.Exact) {mid mid' lag lay lay'}
    (hl : Sim (fun a b => ∀ j, (a j).Rep N.nJ (b j).v (b j).U (b j).w 0) lay lay') (hm : ∀ x, Sim (fun a b => ∀ l, (a l).Rep N.nJ (b l).v (b l).U (b l).w (b l).pb) (mid x) (mid' x)) :
    OSim (VF N.dK N.s X lay N.dp N.nl lag N.sp.xg N.sp.xc N.TF L0 Ls mid) (N.VS mid' lay') := by
  have c := h.Ls; have nv := h.nv
  unfold Core.VS VF; rw [e0, e1] at *
  refine LvX.com_sim (hL L0 (by simp)) fun P hP => osim_stmt fun x => osim_skip (hl.andThen fun c c' rc => Sim.andThen ((hm x).bind fun g g' rg =>
    batch_sim (nJ := N.nJ) hx fun k => ?_) fun b b' rb => ?_)
  · unfold Core.pair; split_ifs; exacts [⟨rg k, rfl⟩, ⟨rc _, rfl⟩]
  · rw [rb.2]; exact (opn_sim Ls L0 hL ‹_› hP (nv ▸ rb.1)).bind _
#print axioms vf_sim
#print axioms Core.soundS
end TowerProofs
