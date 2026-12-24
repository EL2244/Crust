import SailArm.LanesBase
import Armv9.Fetch
/-! # SVE: registers, predicates, every vector length -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

variable {T : Setup}

def AtVL (σ : St) (VL : Nat) : Prop := isVL VL ∧ CurrentVL_read () σ = .ok (VL : Int) σ
theorem atVL (h : Cfg σ) : ∃ VL, AtVL σ VL := by
  obtain ⟨v, τ, e, hv, rfl⟩ := (vl_spec (Q := fun v τ => isVL v ∧ τ = σ) (F := never) h fun v hv => ⟨hv, rfl⟩).run
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (a := v) (by unfold isVL at hv; omega)
  exact ⟨n, hv, e⟩
theorem AtVL.cases (h : AtVL σ VL) : VL = 128 ∨ VL = 256 ∨ VL = 512 ∨ VL = 1024 ∨ VL = 2048 := by have := h.1; unfold isVL at this; omega
def BodyVL (m : Nat → SailM Unit) (i : Ins) : Prop :=
  ∀ (s s' : State) (e : Event) (μ : Micro) ops sym u, A64.sem i ops = some μ → μ.step sym (s.rip + 4) u s = some (s', e) →
    ∀ (T : Setup) (σ : St), Mid T s σ → Need.sve2.holds T σ → ∀ VL, AtVL σ VL → WP (m VL) σ (fun _ τ => Post T s s' e σ τ) never
theorem BodyVL.body (b : BodyVL m i) (h : ∀ {T : Setup} σ, Cfg σ → Need.sve2.holds T σ → ∀ VL, AtVL σ VL → ∀ Q, WP (m VL) σ Q never → WP m' σ Q never) : Body m' [.sve2] i none :=
  fun _ _ _ _ _ _ _ _ x y T σ M F _ _ => let ⟨VL, v⟩ := atVL M.sys.toCfg
    h σ M.sys.toCfg (F _ (.head _)) VL v _ (b _ _ _ _ _ _ _ x y T σ M (F _ (.head _)) VL v)

theorem sveOn_spec (h : Cfg σ) (f : Need.sve2.holds T σ) : CheckSVEEnabled () σ = .ok () σ := WP.eq (by
  obtain ⟨f1, f2, z1, z2, z3⟩ := f
  have a := h.fp1; have b := h.fp2
  cases e : inHost σ <;> cases e1 : feat σ .FEAT_VHE <;> cases e2 : _get_HCR_EL2_Type_E2H (get σ HCR_EL2) == 1#1 <;> simp [e, e1, e2] at a b z1 z2 <;>
  sail_run! [h.el, h.sm, h.fp3, *] <;> sail_rfl)
theorem sveOnNs_spec (h : Cfg σ) (f : Need.sve2.holds T σ) : CheckNonStreamingSVEEnabled () σ = .ok () σ := WP.eq (by
  sail_run! [h.sm] using [sveOn_spec h f] <;> sail_rfl)

def Zr (σ : St) (n VL : Nat) : BitVec VL := ((get σ _Z)[n]!).extractLsb' 0 VL
def Pr (σ : St) (n PL : Nat) : BitVec PL := ((get σ _P)[n]!).extractLsb' 0 PL
theorem Zr_low (h : lo + k ≤ 128) (h' : 128 ≤ VL) : (Zr σ n VL).extractLsb' lo k = (V σ n).extractLsb' lo k := by
  unfold Zr V; rw [slice_slice _ (by omega), slice_slice _ h]
theorem Pr_low (h : lo + k ≤ 16) (h' : 16 ≤ PL) : (Pr σ n PL).extractLsb' lo k = (P σ n).extractLsb' lo k := by
  unfold Pr P; rw [slice_slice _ (by omega), slice_slice _ h]
theorem zread_spec {n : Nat} (h : Total σ) (v : AtVL σ VL) (hn : n < 32) : Z_read n VL σ = .ok (Zr σ n VL) σ := WP.eq (by
  have := v.cases
  sail_run using [v.2]; exact ⟨rfl, rfl⟩)
theorem pread_spec {n : Nat} (h : Total σ) (v : AtVL σ VL) (hn : n < 32) : P_read n (VL / 8) σ = .ok (Pr σ n (VL / 8)) σ := WP.eq (by
  have := v.cases
  sail_run [show Int.ediv VL 8 = (VL / 8 : Nat) from rfl] using [v.2]; exact ⟨rfl, rfl⟩)
theorem zset_spec {n : Nat} {x : BitVec VL} (h : Total σ) (v : AtVL σ VL) (hn : n < 32) (q : ∀ z : BitVec 2048, z.extractLsb' 0 128 = x.extractLsb' 0 128 → Q () (setZ σ n z)) :
    WP (Z_set n VL x) σ Q F := by
  have := v.cases
  unfold setZ at q
  sail_run using [v.2]
  refine q _ ?_
  simp (disch := omega) only [sail_simp, slice_upd_in]
theorem pset_spec {n : Nat} {x : BitVec (VL / 8)} (h : Total σ) (v : AtVL σ VL) (hn : n < 16) (q : ∀ z : BitVec 256, z.extractLsb' 0 16 = x.extractLsb' 0 16 → Q () (setP σ n z)) :
    WP (P_set n (VL / 8) x) σ Q F := by
  have := v.cases
  unfold setP at q
  sail_run [show Int.ediv VL 8 = (VL / 8 : Nat) from rfl] using [v.2]
  refine q _ ?_
  simp (disch := omega) only [sail_simp, slice_upd_in]

@[sail_spec] theorem active_spec {N : Nat} {m : BitVec N} {e : Nat} (h : e * 8 < N) : ActivePredicateElement m e 64 σ = .ok (m.extractLsb' (e * 8) 1 == 1#1) σ := WP.eq (by
  sail_run [show ((e : Int) * 8).toNat = e * 8 by omega]; sail_rfl)
theorem WPE.imp {m : SailME ρ α} (a : WPE m σ K R F) (h : ∀ x τ, K x τ → Q x τ) : WPE m σ Q R F := by
  unfold WPE at *; split at a
  · exact h _ _ a
  all_goals exact a
theorem down_loop {ρ : Type} {f : Int → Unit → SailME ρ (ForInStep Unit)} {Q : Unit → St → Prop} {R : ρ → St → Prop} (I : Nat → Prop) (hi : Int) (h) (k : Nat) (hs) (l : (k : Int) - 1 ≤ hi)
    (st : ∀ j : Nat, j < k → WPE (f j ()) σ (fun r τ => r = .yield () ∧ τ = σ ∧ I j) R F) (q : (∀ j < k, I j) → Q () σ) :
    WPE (IntRange.forIn'.loop { start := hi, stop := 0, step := -1, step_pos := h } (fun i _ => f i) () ((k : Int) - 1) hs) σ Q R F := by
  induction k with
  | zero => rw [IntRange.forIn'.loop, dif_neg (by simp [Membership.mem])]; exact .pure' (q nofun)
  | succ k ih =>
    rw [IntRange.forIn'.loop, dif_pos (by simp [Membership.mem]; omega)]
    refine .bind ?_
    have e : ((k + 1 : Nat) : Int) - 1 = k := by omega
    simp only [e]
    refine (st k (by omega)).imp ?_
    rintro _ _ ⟨rfl, rfl, i⟩
    exact ih (by simp) (by omega) (fun j hj => st j (by omega)) fun x => q fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (x j) (· ▸ i)
theorem anyActive_spec {m : BitVec (VL / 8)} (v : AtVL σ VL) (q : ∀ b, (b = false → ∀ e < VL / 64, m.extractLsb' (e * 8) 1 = 0#1) → Q b σ) : WP (AnyActiveElement m 64) σ Q F := by
  have := v.cases
  have c : fdiv_int ((VL / 8 : Nat) : Int) 8 = (VL / 64 : Nat) := by rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
  sail_run [c] until [forIn]
  refine down_loop (fun j => m.extractLsb' (j * 8) 1 = 0#1) _ _ (VL / 64) _ (Int.le_refl _) (fun j hj => ?_) fun x => ?_
  · sail_run!
    · exact q _ (by simp)
    · exact ⟨rfl, rfl, (bv1 _).resolve_right ‹_›⟩
  · sail_run; exact q _ fun _ => x

/-- Ours after an instruction for any vector length: two lanes, and unknown lanes above. -/
theorem step_undef {sets : List (Loc × E)} (h : Micro.step { sets, undef := [a, b] } sym nx u s = some (s', e)) :
    s' = ⟨upd (upd (setAll s.reg (sets.map fun p => (p.1, p.2.eval sym nx s.reg fun _ => 0))) a (u a)) b (u b), s.mem, nx⟩ ∧
    e = ⟨s.rip, 0, 0, false, []⟩ := by
  simpa [Micro.step, eq_comm, ours] using h
theorem Regs.setZ2 {lo hi a b : W} {d : Nat} {z : BitVec 2048} {x : BitVec VL} (R : Regs reg σ) (h : d < 32) (hz : z.extractLsb' 0 128 = x.extractLsb' 0 128)
    (e0 : lo = x.extractLsb' (0 * 64) 64) (e1 : hi = x.extractLsb' (1 * 64) 64) :
    Regs (upd (upd (upd (upd reg (Loc.v d 0) lo) (Loc.v d 1) hi) (Loc.v d 2) a) (Loc.v d 3) b) (SailArm.setZ σ d z) := by
  have r := R.setZ (lo := lo) (hi := hi) (z := z) h (by rw [hz, e0, slice_slice _ (by omega)]) (by rw [hz, e1, slice_slice _ (by omega)])
  unfold updV at r
  cases r
  constructor <;> intros <;> simp (disch := loc_omega) only [upd_ne (l := Loc.v d 2), upd_ne (l := Loc.v d 3)] at * <;> solve_by_elim

theorem Regs.active {g j : Nat} (R : Regs reg σ) (hg : g < 16) (hj : j < 2) {x y : W} :
    (if (active g 64 j).eval sym nx reg ld = 0 then x else y) = if (P σ g).extractLsb' (j * 8) 1 = 1#1 then y else x := by
  have : (A64.active g 64 j).eval sym nx reg ld = ((P σ g).extractLsb' (j * 8) 1).setWidth 64 := by
    rw [← R.p g hg, slice_wide _ (by omega), Nat.mul_comm]; exact eval_ext
  rw [this]; rcases bv1 ((P σ g).extractLsb' (j * 8) 1) with e | e <;> simp [e]
set_option hygiene false in
macro "open_sve" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro s s' e μ ops sym u h1 h2 T σ M F VL v
  simp [A64.sem, zsem, zsemAt, anyVl, zwrite, vlOk, vset, pack, List.range, List.range.loop, ours, $ls,*] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_undef h2
  clear h2
  have hs := M.sys; have hr := M.regs; have hm := M.mem; have hpc := M.pc; have htk := M.taken; have hc := hs.toCfg; have ht := hc.toTotal
  have k0 : Keeps T σ σ := .refl
  have s0 : Same T σ σ := .refl
  have vl := v.cases
  sail_run! [show Int.ediv VL 8 = (VL / 8 : Nat) from rfl, show Int.ediv VL 64 = (VL / 64 : Nat) from rfl]
    using [sveOn_spec hc F, sveOnNs_spec hc F, zread_spec ht v, pread_spec ht v, anyActive_spec v]))
set_option hygiene false in
/-- At the loop over the doublewords, with g their values: the rounds, then two equations between ours and g -/
macro "sve_loop " g:term:max " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  refine WP.elems (N := VL) (k := 64) (n := VL / 64) id $g (by omega) (fun e b he he1 he2 => ?_) fun r hv => ?_
  · sail_run! [subr63, $ls,*] <;> refine ⟨rfl, _, rfl, ?_⟩ <;> dsimp only [id] <;> refine congrArg _ ?_ <;> first | rfl | simp_all [$ls,*]
  sail_run using [zset_spec ht v]
  post_plain
  ours_simp [hr.el, BitVec.setWidth_eq]
  refine Regs.setZ2 hr (by omega) ‹_› (Eq.trans ?_ (hv 0 (by omega)).symm) (Eq.trans ?_ (hv 1 (by omega)).symm) <;> simp (disch := omega) only [Zr_low, Pr_low]))
set_option hygiene false in
macro "sve_decode " f:ident : tactic => `(tactic| (
  have ht := c.toTotal
  rcases v.cases with rfl | rfl | rfl | rfl | rfl <;> sail_run [F.1, F.2.1] using [v.2] until [$f] <;> exact q))

end SailArm
