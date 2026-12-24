import PayingToy.ToyKit
import PayingToy.HonestDevice
import Join.PairContents
/-! Honest bodies pass Check; the seal's types, with a native row. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace GroupKit
open PayingToy (Led)
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame LoggedLedger.ApprovalProof LoggedLedger.ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
open Polynomial in
theorem acc_zero {W L G V J St Pt Ω : Type} [Fintype W] [Fintype V] [Fintype J] [Fintype St] [Fintype Pt] [Fintype Ω] {s dd μ k₀ t : ℕ}
    (x : ClaimLayer.First B K W L G V s dd) (y : ClaimLayer.Layout F2 B J μ k₀) (i₀ : W) (j₀ : J) {a : K} (a0 : a = 0) (τ : K →ₗ[B] B) (𝓘 : Finset W) (iM : W)
    (pt : St × Pt ↪ B) (draw : Ω → ClaimLayer.Coin7 St Pt t) (c : ClaimLayer.Pre B V s (ClaimLayer.toy F2 i₀ j₀ a) 𝓘) (nr : ClaimLayer.NoRoot B c.o.1) (h0 : c.η = 0)
    (h1 : c.P₁ = 0) (h2 : c.P₂ = 0) (h3 : c.P₃ = 0) (h4 : c.v = 0) (h5 : c.v₀ = 0) (h6 : c.z = 0) {U : B → W → B} (u : U = 0) (ω) :
    ClaimLayer.Acc x y (ClaimLayer.toy F2 i₀ j₀ a) τ 𝓘 iM pt draw c U univ ω := by
  subst a0 u
  refine ⟨?_, fun z _ => ⟨mem_univ _, free_of (nr _), ?_⟩⟩
  · rw [h1, h2, h3, h4, h5, h6]
    constructor <;> simp [ClaimLayer.toy, WithBot.bot_lt_coe, -Nat.cast_add]
  · simp [h0, h6, ClaimLayer.qu]
/-- n zero symbols. -/
irreducible_def zs (n : ℕ) : Str := Frame.zero (2 * n)
theorem zs_len (n) : (zs n).length = 2 * n := by rw [zs_def, zero_len]
theorem rd_zero {sy : Byte × Byte ≃ B} (s0 : sy (0, 0) = 0) (n) : rdS sy (zs n) = 0 := by
  have : Frame.syms sy (Frame.zero (2 * n)) = List.replicate n 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg₂ _ s0 ih
  funext i
  rw [rdS, zs_def, this, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl
variable (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (V : Side K) (m : ℕ) (q0 : Ports (Wd 64)) (w0 : V.par.Wit) (r : NRow)
/-- The ports that a witness gives. -/
noncomputable def six (x : V.par.Stmt) (g : ℕ) (w : V.par.Wit) : Fin 6 → Wd 64 :=
  let y := fun j => if V.par.pb x.f.l then V.par.h (w.ycall j (V.par.ix x.f.l + 1)) else z64
  ![V.par.h (w.ycall 0 (V.par.ix x.f.l)), V.par.h (w.ycall 1 (V.par.ix x.f.l)), y 0, y 1, (w.plan x.f.sd g).B, V.par.h (w.Bc x.f.sd g)]
def Same (q q' : Ports (Wd 64)) : Prop := (∀ j < 2, q'.y0 j = q.y0 j ∧ q'.y1 j = q.y1 j) ∧ q'.B = q.B ∧ q'.B' = q.B'
variable {V} in
theorem same {x : V.par.Stmt} {g q pc w} (h : Rel x g q pc w) (t : Tie x.f g q) : Same q (un (six V x g w)) := by
  refine ⟨fun j l => ⟨?_, ?_⟩, h.B.symm, h.B'.symm⟩
  · rw [h.y0 j l]; interval_cases j <;> rfl
  · have : (un (six V x g w)).y1 j = if V.par.pb x.f.l then V.par.h (w.ycall j (V.par.ix x.f.l + 1)) else z64 := by interval_cases j <;> rfl
    rw [this]
    split_ifs with e
    exacts [(h.y1 e j l).symm, (t.z1 (eq_false_of_ne_true e) j l).symm]
variable {V} in
theorem Same.rel {x : V.par.Stmt} {g q q' pc w} (s : Same q q') (h : Rel x g q pc w) : Rel x g q' pc w :=
  {h with y0 := fun j l => (s.1 j l).1.trans (h.y0 j l), y1 := fun e j l => (s.1 j l).2.trans (h.y1 e j l), B := s.2.1.trans h.B, B' := s.2.2.trans h.B'}
variable {V} in
theorem Same.tie {f : V.par.Form} {g q q'} (s : Same q q') (h : Tie f g q) : Tie f g q' :=
  ⟨fun j l => (s.1 j l).1 ▸ h.n0 j l, fun e j l => (s.1 j l).2 ▸ h.n1 e j l, s.2.1 ▸ h.a, s.2.2 ▸ h.a', fun e j l => (s.1 j l).2 ▸ h.z1 e j l⟩
noncomputable irreducible_def tr0 := tree (kit T V m q0 w0 r) (std T V m).w true fun _ => V.H ((std T V m).w.encLeaf true (k0, zs 512)).2
theorem tr0_climb (n j) : climbH (kit T V m q0 w0 r).h ((std T V m).w.encNode true) 0 (V.H ((std T V m).w.encLeaf true (k0, zs 512)).2) j
    ((List.range n).map fun i => tr0 T V m q0 w0 r (0 + i) (j / 2 ^ i ^^^ 1)) = tr0 T V m q0 w0 r (0 + n) (j / 2 ^ n) := by
  rw [tr0_def]; exact tree_climb (kit T V m q0 w0 r) (std T V m).w true (fun _ => _) n 0 j
/-- The body of group c of a header: its ports, zero words, zero salts, key and siblings. -/
noncomputable def bd (hd : Hd V m) (c : Fin (m + 1)) : (bytes (car T V m)).Body where
  y := ((w6 (six V hd.1.1 (no V m hd c) hd.1.2.2.1)).1, (T.σ.pcw (V.par.Lk hd.1.2.2.1.seat.k hd.1.2.2.1.seat.Y)).1, some c)
  rt := ((k0.1 ++ hd.1.2.2.2.1, 0, 0), (w64 fun j => tr0 T V m q0 w0 r 10 j).1, c, List.replicate 3 (z64, 0))
  m i := ((hd.1.2.2.2.1 ++ zs (Rig.ntG (i - 1)), 0), c, List.replicate 3 (z64, 0))
  col _ := zs 512
  salt _ := k0
  path j := (List.range 10).map fun i => tr0 T V m q0 w0 r (0 + i) (j / 2 ^ i ^^^ 1)
theorem shape (hd c) : ∀ i, (std T V m).w.Shape true hd (some c) ((bd T V m q0 w0 r hd c).τ i)
  | 0 => ⟨rfl, wd_len _, wd_len _, wd_len _, fun _ => ⟨rfl, rfl⟩, by simp [bd, Wire.std], List.drop_left' (wd_len _), rfl⟩
  | i + 1 => ⟨shape hd c i, by rw [round_τ (S := (fkit T V m q0 w0 r).sys)]; simp [bd, Wire.std, std, zs_len], fun _ => ⟨rfl, rfl⟩, List.take_left' (wd_len _)⟩
/-- The first coin has no root in B. -/
def good (i : ℕ) (ρ : T.Cg) : Prop := i = 0 → ClaimLayer.NoRoot B ρ.2.1.1.1
theorem good_half (i) : 1 / 2 ≤ (T.law .grp i).P (good T i) := by
  have c := (T.law .grp i).P_not (good T i)
  suffices (T.law .grp i).P (fun ρ => ¬ good T i ρ) ≤ 1 / 2 by linarith
  rcases i with _ | i
  · have u : Unif (T.law .grp 0) fun ρ : T.Cg => ρ.2.1.1 := unif_of (halves (halves (halves T.onto).2).1).1
    have a := unif_pr u fun c => ¬ ClaimLayer.NoRoot B c.1
    have b := (Pr_left (β := Fin 640 → Unit → K) fun c : Fin 640 → K => ¬ ClaimLayer.NoRoot B c).trans_le ClaimLayer.plain_root
    rw [T.p.hB, T.p.hL] at b
    exact ((Law.P_mono _ fun ρ n h => n fun _ => h).trans (a.trans_le b)).trans (by norm_num)
  · exact (Law.P_mono _ fun _ n => n nofun).trans ((Law.P_false _).trans_le (by norm_num))
attribute [local irreducible] ClaimLayer.NoRoot in
theorem tp_acc {hd y t} {ms : ℕ → (bytes (car T V m)).Msg} {st : ℕ → (bytes (car T V m)).Step} {ρ} (py : Pays T V m q0 hd y hd.1.2.2.1)
    (z : ∀ i, T.txt (C := car T V m) (ms i) = 0) (g : good T 0 (st 0).ρ) : (tp T V m q0 w0 r).acc hd (fun _ => zs 512)
      (.next (.next (.next (.next (.next (.next (.first y t) (ms 1)) (ms 2)) (ms 3)) (ms 4)) (ms 5)) (ms 6)) [st 5, st 4, st 3, st 2, st 1, st 0] ρ := by
  have k : ∀ {X : Type} [Field X] [Algebra B X] {a} (κ : Fin a → X) o n i, pI κ o n (T.txt (C := car T V m) (ms i)) = 0 :=
    fun κ o n i => by rw [z, map_zero]
  refine acc_zero _ _ _ _ (if_pos py) _ _ _ _ _ _ (g rfl) ?_ (k _ _ _ 2) (k _ _ _ 3) (k _ _ _ 4) (k _ _ _ 5) (k _ _ _ 5) (k _ _ _ 6) ?_ _
  · exact (congrArg (AdjoinRoot.mk _) (k _ _ _ 1)).trans (map_zero _)
  · exact funext fun _ => funext fun w => congrFun (rd_zero T.s0 512) _
theorem check_grp {hd c st nv} (p : (kit T V m q0 w0 r).pick true nv = c) (py : Pays T V m q0 hd (bd T V m q0 w0 r hd c).y hd.1.2.2.1)
    (d : ∀ i ≤ 6, (st i).d = (std T V m).w.D (kit T V m q0 w0 r).h true ((bd T V m q0 w0 r hd c).τ i)) (g : good T 0 (st 0).ρ) :
    (fkit T V m q0 w0 r).sys.Check ⟨true, hd, st, nv⟩ (bd T V m q0 w0 r hd c) := by
  refine ⟨d, fun j l => ⟨by simp [bd], ?_⟩, ⟨?_, trivial⟩, tp_acc T V m q0 w0 r (t := (bd T V m q0 w0 r hd c).rt) py (fun i =>
    (congrArg (rdS T.sy) (List.drop_left' (wd_len _))).trans (rd_zero T.s0 _)) g⟩
  · have lt : j < 64 * 1024 := by obtain ⟨a, -, rfl⟩ := mem_image.mp l; exact Fin.is_lt _
    refine (tr0_climb T V m q0 w0 r 10 j).trans ((congrFun (parse_eq w64 fun j => tr0 T V m q0 w0 r 10 j) (Fin.ofNat 64 (j / 1024))).trans ?_).symm
    exact congrArg (tr0 T V m q0 w0 r 10) (Nat.mod_eq_of_lt (by omega))
  · show (std T V m).w.Shape true hd (if (kit T V m q0 w0 r).leaf true then some ((kit T V m q0 w0 r).pick true nv) else none) _
    rw [if_pos (by rfl), p]
    exact shape T V m q0 w0 r hd c 6
variable {T V} {ek} (dv : Dev T V ek)
include dv in
/-- The device's approval, against any answers. -/
theorem check_app (x : Hd V m) (k z : Wd 32) : ∃ dg : List (bytes (car T V m)).Step → (bytes (car T V m)).Dig, ∀ st nv,
    (∀ i ≤ 2, (st i).d = dg (Rec.past (C := bytes (car T V m)) ⟨false, x, st, nv⟩ i)) →
    ∃ b, (fkit T V m q0 w0 r).sys.Check ⟨false, x, st, nv⟩ b ∧ b.y.2.1 = (T.σ.pcw (V.par.Lk k (V.Fk z))).1 := by
  obtain ⟨v, hv, -⟩ := (Circ.link_iff T.ord.choose_spec T.Pk T.Fk (mu (C := car T V m) V.hm) (T.σ.pc (C := car T V m)) x
    ([], (T.σ.pcw (V.par.Lk k (V.Fk z))).1, some 0)).2 dv.dj (ek k) (ek z) ((parse_eq _ _).trans (by rw [← dv.hP, ← dv.hF]; rfl))
  exact (press T V m q0 w0 r x (T.σ.pcw (V.par.Lk k (V.Fk z)))).honest ⟨le_rfl, rfl⟩ (fun t _ _ i j e => (congrFun (parse_eq w64 t) _).trans
    (congrArg t (Fin.ext ((congrArg (· % 64) e).trans (Nat.mod_eq_of_lt j.2))))) (fun _ _ _ _ _ _ => trivial) (exQ T V m).choose_spec.1
    (by decide) (by decide) () hv
end GroupKit
