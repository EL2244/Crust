import TowerBytes.TowerImageEnd
import TowerProofs.WrapUnderOracle
import TowerProofs.SealFromBytes
/-! The tower from bytes with the wrap under G: section 1 holds the wraps' records as the verifier reads them, the pin is G's digest of the file. -/
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
namespace TowerProofs.ByteImages.MergeTowerImage.Im
open SlotProgramsModel SliceQuantum ReferenceVerifier BlakeCipher BlakeCompression Leaf GSeal.ImagePinning
open Rows (D In Out)
def u32s (l : List ℕ) : ByteArray := ⟨⟨l.flatMap fun x => (List.range 4).map fun j => .ofNat (x / 256 ^ j)⟩⟩
/-- section 2 with the wraps' records added in the nodes' form, and no last verifier for them -/
def opnG (m : ByteArray) : Im := let s := sec m 2; let t := sec m 1; let w := min (t.size / 448) 8; let r := min (hw s 1) 16; let n := min (hw s 24) s.size
  let e := (List.range w).foldl (fun e i => let g := r32 t (448 * i); e ++ u32s [33 + r, g, 4, 1, 0, 1, 0, 0, 0, 11 + r, 0, g, 0, 0, 0, 65536, 0, 0] ++ t.extract (448 * i + 16) (448 * i + 336)) (sec s 0)
  let s := u32s ((List.range 256).map fun i => r32 s (4 * i) + if i = 4 ∨ i = 6 then w else if i = 48 then 392 * w else 0) ++ e ++ ⟨.replicate ((e.size + 63) / 64 * 64 - e.size) 0⟩ ++ s.extract (1024 + (n + 63) / 64 * 64) s.size
  mkI m s (par (r + 1) fun i => (pg (sec s (2 + i))).P) (par (r + w) fun i => pg (sec s (if i + 1 = r then 2 + r else 3 + r + i)))
variable (I : Im) {σ τ ρ : Type} (a : Ad σ) (f : ℕ → AdF) (aL : ℕ → AdL τ ρ)
def hdG : Bool := let h := hw I.m; let k := hw I.s; let c := 3 + I.r + I.n
  (fill I.m 19 && fill I.s c && (List.range 128).all fun i => (h i = 0 ∨ i ∈ [0, 3, 7, 8, 9, 10, 11, 15, 25, 44, 55, 56, 108, 119, 120] ∨ i % 64 / 8 = 2 ∨ 26 ≤ i ∧ i < 43) ∧ (k i = 0 ∨ i < 5 ∨ 24 ≤ i ∧ i < 24 + c)) &&
  (h 7 = 2 ∧ h 15 = 2 ∧ h 11 = I.gg 0 + 4 ∧ h 27 = 1024 ∧ k 1 = I.r ∧ k 1 + k 2 = I.n ∧ 0 < k 1 ∧ 0 < k 2 ∧ k 4 ≤ 15 ∧ k 24 = 392 * I.n ∧ k 25 = 192 ∧ (∀ i ≤ I.n - I.r, k (26 + 2 * I.r + i) = 0) ∧ h 10 = 1 ∧ I.n < 200 ∧ h 25 = 448 * k 2 ∧ r32 (I.rc 0) 0 = 1) &&
  (List.range (I.n + 1)).all fun x => let u := fun j => r32 (I.rc x) (4 * j); let f := I.fmt x; let w := decide (I.r < x); let y := min x (I.r + 1); let e := 2 ^ min (f.LN - 3) 32
    (x = 0 ∨ recOk y w u ∧ (x ≤ I.r + 1 ∨ I.gg (x - 1) < u 1)) &&
    ([18, 19, 20, 24, 25].map u = [4, (f.nU * 2 ^ I.gg x + e - 1) / e, 1, u 1, 1] ∧ u 1 ≤ 10 ∧ u 22 ≤ 9 ∧ f.LN ≤ 24 ∧ f.nU ≤ 512 ∧ f.mf ≤ 65536) && (f.lv.all fun q => q.lk ≤ 30 && rngL q.fb q.nco q.t q.gq q.gf) &&
    (x ≤ I.r ∨ (List.range 84).map (fun j => r32 (sec I.m 1) (448 * (x - I.r - 1) + 4 * j)) = [u 1, 0, 0, 2] ++ (List.range' 18 80).map u) && (List.range 72).all fun j => j / 8 < u 22 ∧ j % 8 < 7 ∨ u (26 + j) = 0 ∨ x = 0 ∧ u 22 ≤ 8 ∧ 64 ≤ j
def rngG : List (Unit → Bool) := let dg := par (I.r + 1) fun i => hash (sec I.s (2 + i))
  ((List.range' 2 (2 * I.r)).map fun i _ => rng dg (sec I.s i)) ++ [4, 15, 16].map fun i _ => rngK (sec I.m i) (sec I.m 5) (KeccakPrograms.ByteWires.parse (sec I.m i))
def fW (x : ℕ) : ReferenceVerifier.Fmt := let f := I.fmt x; TL.nF (TL.nP (I.T.getD (f.tab - 11) ListProofImage.e0) f)
/-- once a format; ptr, pa only choose memo slots -/
def preG (pin : D) (ptr : Tm → ℕ) (pa : Array Q → ℕ) (i : ℕ) : GD 1 × Wr × List ReferenceVerifier.Ins × ((ℕ → Q) → Bool) := let f := I.fW (I.r + 1 + i); let r := f.ref; let s := cps ptr pa r {} []
  (wrapD pin i 4 (r32 (I.rc I.r) 0) f I.tv 0, wr nbA false f.lv, r, (test (lift I.tv) · s))
/-- The block check over G: statements L of the last rank, salt and proof, under the first wrap that holds them; p = preG -/
def wrapG (p : ℕ → GD 1 × Wr × List ReferenceVerifier.Ins × ((ℕ → Q) → Bool)) (L : List Dg) (b : ByteArray) : P := match (List.range (I.n - I.r)).find? fun i => L.length ≤ 2 ^ I.gg (I.r + 1 + i) with
  | some i => let q := p i; GSeal.ImagePinning.gd (32 ≤ b.size) <| chkW q.1 q.2.1 q.2.2.1 q.2.2.2 (GSeal.ImagePinning.d32 b 0) L (b.extract 32 b.size)
  | none => .ret false
def partsG (F) (h : I.Inj F) : List (Unit → Bool) := let t := I.tl a f F h; let M := mks a t; let u := (I.tu a t M).norm; let b : AdB _ := ⟨a.vid, 1, a.ptr, (a.V ·)⟩
  ((fun _ => I.T.zipIdx.all fun y => renOk a.VT (a.ν y.2) y.1) :: (List.finRange _).map fun x _ => if I.r < x.1 then u.rk (u.ch x) = r32 (I.rc I.r) 0 else I.lastOk a u x) ++ (u.toTL.parts b aL ++ u.partsG b (fun x => a.AT x (u.P x).tb) fun x => (mg a t M x).2)
def okG (pin : D) : Bool := (fdOf gB I.m = pin && I.hdG && tasks I.rngG) && let F := I.fds; if h : I.Inj F then tasks (I.partsG a f aL F h) else false
structure SoundG (pin : D) (t : TU) (w : t.Gw) : Prop where
  ok : t.Ok
  par : t.R + 1 = I.r ∧ t.nL = 2 ∧ (∀ j < 2, t.lf j = (I.lf f j).norm) ∧ (t.u.hI, t.u.hS, t.u.hA, t.u.spd) = (I.cv 0, I.cv 1, I.cv 2, hw I.s 4)
  leaf : ∀ j < 2, ∀ b B, (I.leaf j b).Runs (KeccakPrograms.ByteWires.onL B) true → ∃ ln, (t.lf j).Row B (itemB b) ln
  node : ∀ k N p B, (I.node k N p).Runs B true → ∃ x, t.node x ∧ t.lvl x + 1 = k ∧ t.PassN x B (two N)
  wrap : ∀ ptr pa L p B, (I.wrapG (I.preG pin ptr pa) L p).Runs B true → ∃ y : w.tLanes.St, y.L = L ∧ w.tLanes.PassLanes B y
variable {I a f aL}
attribute [local irreducible] okN pg renOk hash fds lfOf TU.partsG TL.parts rngG fmt cv KeccakPrograms.ByteWires.parse vk0 fdOf checkRef cps W.pw Fmt.ref in
theorem okG_all {pin} (o : I.okG a f aL pin = true) : fdOf gB I.m = pin ∧ ∃ t w, I.SoundG f pin t w := by
  simp only [okG, Bool.and_eq_true, decide_eq_true_eq] at o; obtain ⟨⟨⟨o0, hd⟩, -⟩, o⟩ := o; split at o; swap; cases o
  next h =>
  simp only [partsG, tasks_iff, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_finRange, true_implies] at o
  obtain ⟨⟨o4, o5⟩, o1, o2⟩ := o
  have hd : hw I.m 15 = 2 ∧ 0 < I.r ∧ I.r < I.n ∧ I.n < 200 := by simp only [hdG, Bool.and_eq_true, decide_eq_true_eq] at hd; omega
  generalize e : I.tl a f I.fds h = l at *; generalize mks a l = M at *
  have t := TU.partsG_ok (TL.ok_of o1) o2
  have n : l.n = I.n := by rw [← e]; rfl
  have bat : ∀ x, (I.tu a l M).norm.bat x = decide (x.1 = 0) := by subst e; exact fun _ => rfl
  have lf : ∀ j < 2, (I.tu a l M).norm.lf j = (I.lf f j).norm := by subst e; exact fun | 0, _ | 1, _ => rfl
  have v : I.tv = (I.tu a l M).norm.tv := by
    rw [I.tv_eq l.toNt]; subst e; funext i y; rw [Nt.tv, Nt.tab, Nt.tv, Nt.tab]; split; rfl
    show tabO (I.T.getD (i - 11) ListProofImage.e0) _ = tabO { (I.T.mapIdx fun i => ren a.VT (a.ν i)).getD (i - 11) ListProofImage.e0 with view := a.VT } _
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
    cases e : I.T[i - 11]? with
    | none => simp [tabO, tabP, ListProofImage.e0]
    | some P => exact (tab_ren _ _ _ (Array.all_eq_true_iff_forall_mem.1 o4 (P, _) (Array.mem_zipIdx_iff_getElem?.2 e)) _).symm
  have f1 : ∀ x : Fin ((I.tu a l M).norm.n + 1), I.r < x → (I.tu a l M).norm.f x = I.fW x := fun x u => by
    have b : ¬ (I.tu a l M).norm.bat x := by rw [bat]; exact fun c => (Nat.zero_lt_of_lt u).ne' (of_decide_eq_true c)
    have g : l.f x = I.fmt x := by subst e; show Prod.snd (((Array.range (I.n + 1)).map fun x => (r32 (I.rc x) 0, I.fmt x)).getD x.1 _) = _; simp [show x.1 < I.n + 1 from x.2]
    refine (congrArg (fun k : Vk => TL.nF k.f) (if_neg b)).trans (congrArg TL.nF ?_)
    show TL.nP (l.T (l.f x).tab) (l.f x) = _
    rw [g]; subst e; show TL.nP ((I.T.mapIdx fun i => ren a.VT (a.ν i)).getD _ ListProofImage.e0) _ = _
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]; cases I.T[(I.fmt x).tab - 11]? <;> rfl
  let w : (I.tu a l M).norm.Gw := ⟨I.n - I.r, fun i => ⟨I.r + 1 + i, by show _ < l.n + 1; omega⟩, fun _ => pin, (·), fun _ => 4, fun i j _ q => Fin.ext (by omega), fun i => ⟨by rw [bat]; simp, by show decide (I.r < I.r + 1 + i) = true; simp; omega⟩⟩
  refine ⟨o0, _, w, t, ⟨by show I.r - 1 + 1 = _; omega, by subst e; show hw I.m 15 / 2 % 2 + 1 = 2; omega, lf, rfl⟩, fun j u b B => row_of (by rw [lf j u]; unfold Im.lf lfOf; rfl), fun k N p B r => ?_, fun ptr pa L p B r => ?_⟩
  · unfold Im.node at r; split at r; swap; cases r
    unfold Im.run at r; split at r; swap; cases r
    next _ R q =>
    obtain ⟨x, rfl⟩ : ∃ x : Fin ((I.tu a l M).norm.n + 1), x.1 = k := ⟨⟨k, by show k < l.n + 1; omega⟩, rfl⟩
    have b : ¬ (I.tu a l M).norm.bat x := by rw [bat]; exact fun c => by have := of_decide_eq_true c; omega
    have c : ¬ (I.tu a l M).norm.top x := by show ¬ decide (I.r < x.1) = true; simp; omega
    have o := o5 x; rw [if_neg (by omega)] at o; simp only [lastOk, q, Option.all_some, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at o
    have d : (I.tu a l M).norm.node x := by simp [TU.node, b, c]
    have m := t.2.2.1 x b; have := ((if_neg c).mp (m.good ((I.tu a l M).norm.tb ((I.tu a l M).norm.f x)))).1.num.1
    exact ⟨x, d, by show x.1 - 1 + 1 = _; omega, b, _, node_acc (x := 0) (TU.regN t d) rfl (o.resolve_left (by omega)).2 (m.num.1.2.2.2.2.trans (by rw [this]; rfl)).symm (v ▸ r)⟩
  · unfold wrapG at r; split at r; swap; cases r
    next i q =>
    have m := List.mem_range.1 (List.mem_of_find?_eq_some q); have g : I.r < w.ix ⟨i, m⟩ := by show I.r < I.r + 1 + i; omega
    have o := o5 (w.ix ⟨i, m⟩); rw [if_pos g] at o
    exact w.chk ⟨i, m⟩ ⟨f1 _ g, of_decide_eq_true o, v⟩ (fun _ => test_ok (lift_ok _)) (gd_ok r).2
/-- The end theorem on bytes under G; Gw.step and TU.ladder's lower lines bound each Down -/
theorem SoundG.fin {pin t w ptr pa} (s : I.SoundG f pin t w) {D} (d : w.Down D) (E : List (List Dg × ByteArray)) : ∃ V, w.Got D (E.map (·.1)) V ∧ t.Walk t.R V fun V0 A => TU.Floor s.ok V0 fun X =>
    ∀ e ∈ E, (I.wrapG (I.preG pin ptr pa) e.1 e.2).Runs (GSeal.prim (· ∈ D)) true → ∀ N ∈ e.1, t.Tree (t.Cs A) (fun y => ∃ w, (y.1, w) ∈ X ∧ (t.lf y.1).Cell y.2 w) t.R (TL.pq N) := by
  obtain ⟨U, a, c⟩ : ∃ U : List w.tLanes.St, (U.map (·.L)).Sublist (E.map (·.1)) ∧
      ∀ e ∈ E, (I.wrapG (I.preG pin ptr pa) e.1 e.2).Runs (GSeal.prim (· ∈ D)) true → ∃ y ∈ U, y.L = e.1 ∧ w.tLanes.PassLanes (GSeal.prim (· ∈ D)) y := by
    induction E with
    | nil => exact ⟨[], .slnil, nofun⟩
    | cons e E i =>
      obtain ⟨U, a, c⟩ := i
      by_cases r : (I.wrapG (I.preG pin ptr pa) e.1 e.2).Runs (GSeal.prim (· ∈ D)) true
      · obtain ⟨y, k⟩ := s.wrap _ _ _ _ _ r
        exact ⟨y :: U, by rw [List.map_cons, k.1]; exact a.cons₂ _, List.forall_mem_cons.2 ⟨fun _ => ⟨y, .head _, k⟩, fun e m r => (c e m r).imp fun _ z => ⟨.tail _ z.1, z.2⟩⟩⟩
      · exact ⟨U, a.cons _, List.forall_mem_cons.2 ⟨(absurd · r), c⟩⟩
  exact (w.tower s.ok d U).imp fun V k => ⟨⟨k.1.1.trans ((a.map _).sum_le_sum fun _ _ => Nat.zero_le _), fun m u => (k.1.2 m u).imp_right fun ⟨L, x, y⟩ => ⟨L, a.subset x, y⟩⟩, k.2.mono fun _ _ k => k.mono fun _ k e m r N u => have ⟨y, x, v, z⟩ := c e m r; k y x z N (v ▸ u)⟩
#print axioms okG_all
#print axioms SoundG.fin
end TowerProofs.ByteImages.MergeTowerImage.Im
