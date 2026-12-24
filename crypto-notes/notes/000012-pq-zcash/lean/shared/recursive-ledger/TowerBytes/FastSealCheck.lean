import TowerBytes.MaskedSealImage
import TowerProofs.OracleFieldKaratsuba
/-! The check of a seal, faster: copies of the definitions are proved equal and replace the originals in compiled code. -/
set_option maxRecDepth 4000
namespace TowerProofs
open GSeal.ImagePinning in
def Q.fastF (a b : BitVec 128) : BitVec 128 := if a = 1#128 ∨ b = 0#128 then b else W.φ (W.mulF (W.ψ a) (W.ψ b))
open GSeal.ImagePinning in
theorem Q.fast_F : @Q.fast = @Q.fastF := by
  funext a b; by_cases h : a = 1#128 ∨ b = 0#128; exact Eq.trans (h.elim (if_pos ·) fun h => h ▸ mul_zero (M₀ := Q) a) (if_pos h).symm
  exact (show ∀ x y : Q, x * y = W.φ (W.mulF (W.ψ x) (W.ψ y)) from fun x y => by rw [W.mulF_eq, W.φ_mul, W.φψ, W.φψ]) a b |>.trans (if_neg h).symm
namespace ReferenceVerifier
open VP VO IndexMaps Vk
section
variable {α β : Type}
@[specialize] def pgo (op : β → β → β) (g : List α → β) (c : ℕ) : ℕ → List α → β
  | 0, l => g l
  | n + 1, l => let t := Task.spawn fun _ => g (l.take c); let r := pgo op g c n (l.drop c); op t.get r
/-- g on several pieces at once, of m / 2 entries or more -/
@[inline] def pf (m : ℕ) (op : β → β → β) (g : List α → β) (l : List α) : β := let n := l.length; if n < m then g l else let k := min (2 * n / m) 8; pgo op g (n / k) (k - 1) l
theorem pf_eq {m op} {g : List α → β} (h : ∀ a b, op (g a) (g b) = g (a ++ b)) (l) : pf m op g l = g l := by
  have : ∀ c n l, pgo op g c n l = g l := fun c n => by induction n with | zero => exact fun _ => rfl | succ n ih => exact fun l => by rw [pgo, ih]; exact (h _ _).trans (congrArg g (List.take_append_drop ..))
  simp only [pf, this, ite_self]
@[inline] def pm (f : α → β) (l : List α) : List β := pf 700 (· ++ ·) (·.map f) l
@[inline] def pfm (f : α → List β) (l : List α) : List β := pf 400 (· ++ ·) (·.flatMap f) l
theorem pm_eq (f : α → β) (l) : pm f l = l.map f := pf_eq (fun _ _ => List.map_append.symm) l
theorem pfm_eq (f : α → List β) (l) : pfm f l = l.flatMap f := pf_eq (fun _ _ => List.flatMap_append.symm) l
theorem ls_app (f : α → Q) (a b) : ls a f + ls b f = ls (a ++ b) f := by
  have : ∀ (b : List α) (x y : Q), x + b.foldl (fun a x => a + f x) y = b.foldl (fun a x => a + f x) (x + y) := fun b => by induction b with | nil => exact fun _ _ => rfl | cons _ _ ih => exact fun x y => by rw [List.foldl_cons, List.foldl_cons, ih, add_assoc]
  rw [ls, ls, ls, List.foldl_append, this, add_zero]
@[inline] def az (a y : Q) : Q := if y = 0 then a else a + y
theorem az_eq (a y) : az a y = a + y := by unfold az; split <;> simp [*]
@[inline] def lsF (l : List α) (f : α → Q) : Q := pf 700 (· + ·) (·.foldl (fun a x => az a (f x)) 0) l
@[inline] def smFold (n : ℕ) (f : ℕ → Q) : Q := n.fold (fun i _ a => az a (f i)) 0
theorem smFold_eq (n f) : smFold n f = VP.sm n f := by induction n <;> simp_all [smFold, VP.sm, ls, az_eq, Nat.fold_succ, List.range_succ]
@[inline] def smPar (n : ℕ) (f : ℕ → Q) : Q := pf 8 (· + ·) (ls · f) (List.range n)
theorem smPar_eq (n f) : smPar n f = VP.sm n f := pf_eq (ls_app f) _
end
@[csimp] theorem ls_F : @ls = @lsF := by funext _ l f; simp only [lsF, az_eq]; exact (pf_eq (ls_app f) l).symm
@[inline] def tbF (n : ℕ) (f : ℕ → Q) : Array Q := (pm f (List.range n)).toArray
@[csimp] theorem tb_F : @VP.tb = @tbF := by funext n f; rw [tbF, pm_eq]; exact Array.ext (by simp [VP.tb]) fun i _ _ => by simp [VP.tb]
def sqF (j : ℕ) (x : Q) : Q := GSeal.ImagePinning.W.φ (j.fold (fun _ _ y => GSeal.ImagePinning.W.mulF y y) (GSeal.ImagePinning.W.ψ x))
@[csimp] theorem sq_F : @sq = @sqF := by
  have : ∀ j x, sq (j + 1) x = sq j x * sq j x := fun j => by induction j with | zero => exact fun _ => rfl | succ _ ih => exact fun _ => ih _
  funext j x; induction j with | zero => exact (GSeal.ImagePinning.W.φψ x).symm | succ j ih => rw [this, ih, sqF, sqF, Nat.fold_succ, GSeal.ImagePinning.W.mulF_eq, GSeal.ImagePinning.W.φ_mul]
def mby (z : GSeal.ImagePinning.W) (y : Q) : Q := GSeal.ImagePinning.W.φ (GSeal.ImagePinning.W.mulF z (GSeal.ImagePinning.W.ψ y))
theorem by_eq (x y : Q) : mby (GSeal.ImagePinning.W.ψ x) y = @HMul.hMul _ _ _ (@instHMul _ Q.instMul) x y := by rw [mby, GSeal.ImagePinning.W.mulF_eq, GSeal.ImagePinning.W.φ_mul, GSeal.ImagePinning.W.φψ, GSeal.ImagePinning.W.φψ]
@[reducible] def mF : Mul Q := ⟨Q.fastF⟩
theorem mF_eq : mF = Q.instMul := congrArg Mul.mk Q.fast_F.symm
theorem mul_F (a b : Q) : @HMul.hMul _ _ _ (@instHMul _ mF) a b = @HMul.hMul _ _ _ (@instHMul _ Q.instMul) a b := mF_eq ▸ rfl
attribute [local instance 10000] mF
attribute [local irreducible] Q.fastF List.range VP.acc VP.ls VP.tb Q.fast
namespace PX
variable (v : PX)
def scF (x : Q) : PX := ⟨v.j, x * v.c, let z := GSeal.ImagePinning.W.ψ x; pm (fun y => (y.1, mby z y.2)) v.l⟩
@[csimp] theorem sc_F : @sc = @scF := by funext; simp only [sc, scF, pm_eq, pfm_eq, smFold_eq, smPar_eq, mul_F, by_eq] <;> rfl
def qdF (x a : Q) (m : ℕ → Q) : PX := ((v.sc x).tk 1 (m 0)).tk (a + x * x) (m 1)
@[csimp] theorem qd_F : @qd = @qdF := by unfold qdF; (try rw [mF_eq]); rfl
end PX
namespace VP
@[inline] def smF (n : ℕ) (f : ℕ → Q) : Q := if n < 700 then smFold n f else ls (List.range n) f
@[csimp] theorem sm_F : @VP.sm = @smF := by funext n f; rw [smF, smFold_eq]; exact (ite_self _).symm
def eqAF : List Q → Array Q
  | [] => #[1]
  | x :: r => let a := eqAF r; VP.tb (2 * a.size) fun i => (if i % 2 = 0 then 1 + x else x) * VP.gd a (i / 2)
@[csimp] theorem eqA_F : @eqA = @eqAF := by
  funext n; induction n with
  | nil => first | rfl | (funext; simp only [eqA, eqAF, mul_F] <;> rfl)
  | cons _ _ ih => simp only [eqA, eqAF, ih, pm_eq, pfm_eq, mul_F, by_eq] <;> rfl
def monAF : List Q → Array Q
  | [] => #[1]
  | x :: r => let a := monAF r; VP.tb (2 * a.size) fun i => if i % 2 = 0 then VP.gd a (i / 2) else x * VP.gd a (i / 2)
@[csimp] theorem monA_F : @monA = @monAF := by
  funext n; induction n with
  | nil => first | rfl | (funext; simp only [monA, monAF, mul_F] <;> rfl)
  | cons _ _ ih => simp only [monA, monAF, ih, pm_eq, pfm_eq, mul_F, by_eq] <;> rfl
section
open GSeal.ImagePinning GSeal.ImagePinning.W
def accW (n : ℕ) (l : List (ℕ × W)) : Array W := l.foldl (fun a x => a.modify x.1 (· + x.2)) (Array.replicate n 0)
theorem acc_W (n l) : (accW n l).map φ = VP.acc n (l.map fun x => (x.1, φ x.2)) := by
  unfold accW VP.acc; rw [List.foldl_map, ← φ0, ← Array.map_replicate (f := φ)]
  exact (List.foldl_hom (Array.map φ) fun a x => Array.ext (by simp) fun i _ _ => by simp only [Array.getElem_modify, Array.getElem_map]; split <;> simp).symm
theorem gd_W (a : Array W) (i) : φ (a.getD i 0) = VP.gd (a.map φ) i := by simpa [VP.gd] using gd_map id φ (fun _ => rfl) a i
def srcT : Array (List ℕ) := (Array.range 1600).map src
def back1F (U : Array Q) (s : Q) (al be : Array Q) : Array Q := let s := ψ s
  let V := accW 1600 ((List.range 960).map (fun e => (cL e, ψ (VP.gd al e))) ++ (List.range 1600).flatMap fun x => let u := ψ (VP.gd U x); let y := mulF s u; [(cR x, mulF (ψ (VP.gd be (cE x))) u), (x, y), (nb 2 x, y)])
  (accW 1600 ((List.range 1600).flatMap fun x => let y := V.getD x 0; (srcT.getD x []).map (·, y))).map φ
@[csimp] theorem back1_F : @back1 = @back1F := by
  funext U s al be; simp only [back1, back1F, acc_W, gd_W, List.map_flatMap, List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil, mulF_eq, φ_mul, φψ]
  exact congrArg _ (List.flatMap_congr fun x m => by simp [srcT, List.mem_range.1 m])
end
def qrMF : ℕ → List Q → PX → VP (List Q × PX)
  | 0, rs, v => ret (rs, v)
  | n + 1, rs, v => rcv 2 fun m => ch 1 fun x => qrMF n (rs ++ [x]) (v.qd x x m)
@[csimp] theorem qrM_F : @qrM = @qrMF := by
  funext n; induction n with
  | zero => first | rfl | (funext; simp only [qrM, qrMF, mul_F] <;> rfl)
  | succ _ ih => funext _ _ ; simp only [qrM, qrMF, ih, pm_eq, pfm_eq, mul_F, by_eq] <;> rfl
def haMF (g : ℕ) : ℕ → ℕ → PX → VP (PX × Q × Array Q × Array Q)
  | 0, _, v => rcv 1 fun a => ch g fun r => ret (v.ad (r * a 0), 1, #[r], #[a 0])
  | n + 1, e, v => rcv 2 fun m => ch 1 fun x => (haMF g n ((e + 1) / 2) (v.qd x 0 m)).bind fun o => let h := (e + 1) / 2
      ret (o.1, o.2.1 * x, VP.tb e fun i => if i < h then VP.gd o.2.2.1 i else VP.gd o.2.2.1 (i - h) * x, VP.tb e fun i => if i < h then VP.gd o.2.2.2 i * x else VP.gd o.2.2.2 (i - h))
@[csimp] theorem haM_F : @haM = @haMF := by
  funext _ n; induction n with
  | zero => first | rfl | (funext; simp only [haM, haMF, mul_F] <;> rfl)
  | succ _ ih => funext _ _ ; simp only [haM, haMF, ih, pm_eq, pfm_eq, mul_F, by_eq] <;> rfl
theorem bind_as {α β γ} (p : VP α) (f : α → VP β) (g : β → VP γ) : (p.bind f).bind g = p.bind fun a => (f a).bind g := by induction p <;> simp only [VP.bind, *]
/-- the form on older pads is scaled once -/
def lat (l : List (ℕ × Q)) (o : PX × Q × Array Q × Array Q) : PX × Q × Array Q × Array Q := ({ o.1 with l := o.1.l ++ (PX.sc ⟨0, 0, l⟩ o.2.1).l }, o.2)
attribute [-instance] mF in
theorem ha_lat (g n) : ∀ e j c u l, haM g n e ⟨j, c, u ++ l⟩ = (haM g n e ⟨j, c, u⟩).bind fun o => ret (lat l o) := by
  induction n with
  | zero => intros; simp [haM, VP.bind, lat, PX.ad, PX.sc]
  | succ n ih => intros; simp only [haM, VP.bind, bind_as, PX.qd, PX.sc, PX.tk, List.map_append, ← List.cons_append, ih, lat, List.map_map, Function.comp_def, mul_assoc]
def idleF (g e : ℕ) (v : PX) : VP (PX × Q × Array Q × Array Q) := (haM g (lg (e + 1)) (e + 1) ⟨v.j + 1, v.c, []⟩).bind fun o => let o := lat v.l o; ret (o.1.on v.j (VP.gd o.2.2.1 e), o.2)
@[csimp] theorem idle_F : @idle = @idleF := by funext g e v; exact (congrArg (VP.bind · _) (ha_lat g _ _ _ _ [] v.l)).trans (bind_as ..)
def layMF (pre : List Q → Q) : ℕ → List Q → Array Q → PX → VP (List Q × Array Q × PX)
  | 0, c, U, v => ret (c, U, v)
  | l + 1, c, U, v => (crM c [] (v.ad ((VP.sm 64 fun z => if (KeccakPerm.RC.getD l 0).testBit z then VP.gd U z else 0) * pre c))).bind fun p => (idle 0 960 p.2).bind fun o => layMF pre l p.1 (back1 U o.2.1 o.2.2.1 o.2.2.2) o.1
@[csimp] theorem layM_F : @layM = @layMF := by
  funext _ n; induction n with
  | zero => first | rfl | (funext; simp only [layM, layMF, mul_F] <;> rfl)
  | succ _ ih => funext _ _ _ ; simp only [layM, layMF, ih, pm_eq, pfm_eq, mul_F, by_eq] <;> rfl
end VP
namespace Vk
variable (k : Vk)
def pullAF (l : List ℕ) (a : Q × Array Q) : Q × Array Q := l.foldl (fun a i => match k.P.w[i]? with
  | some (KeccakPrograms.Wire.sum c ls _) => let (x, w) := a; let o := VP.gd w i; (x + c * o, adda w (ls.map fun t => (t.2, if t.1 = 1 then o else t.1 * o))) | _ => a) a
@[csimp] theorem pullA_F : @pullA = @pullAF := by unfold pullAF; (try rw [mF_eq]); rfl
def stMF (pre : List Q → Q) : ℕ → List Q → Array Q → PX → VP (List Q × Array Q × PX)
  | 0, c, w, v => .ret (c, w, v)
  | l + 1, c, w, v => let p := k.pullA (k.cov (l + 1) 0).toList (0, w); let cu := k.cov (l + 1) 1
      (crM c [] (v.ad (p.1 * pre c))).bind fun y => (idle 1 cu.size y.2).bind fun o => if o.2.1 = 0 then .rej else let t := o.2.1⁻¹
      stMF pre l y.1 (adda p.2 (pfm (fun e => let b := t * VP.gd o.2.2.2 e; let z := GSeal.ImagePinning.W.ψ b; (cu[e]!, t * VP.gd o.2.2.1 e) :: (k.terms (l + 1) e).map fun q => (q.1, mby z (VP.gd p.2 q.2))) (List.range cu.size))) (o.1.sc t)
@[csimp] theorem stM_F : @stM = @stMF := by
  funext _ _ n; induction n with
  | zero => first | rfl | (funext; simp only [stM, stMF, mul_F] <;> rfl)
  | succ _ ih => funext _ _ _ ; simp only [stM, stMF, ih, pm_eq, pfm_eq, mul_F, by_eq] <;> rfl
end Vk
namespace VO
variable (f : Fmt) (L : Lu)
def foMF (P : Pv) : ℕ → List Q → PX → (ℕ → Q) → VP (List Q × PX × (ℕ → Q))
  | 0, rs, v, a => .ret (rs, v, a)
  | n + 1, rs, v, a => .rcv (if rs = [] then 2 else 2 + L.np) fun m => .ch L.gf fun x => foMF P n (rs ++ [x]) (v.qd x x m) fun p => a p + (x + (P.1 p).getD rs.length 0) * if rs = [] then P.2.2 p else m (2 + p)
@[csimp] theorem foM_F : @foM = @foMF := by
  funext _ _ n; induction n with
  | zero => first | rfl | (funext; simp only [foM, foMF, mul_F] <;> rfl)
  | succ _ ih => funext _ _ _ ; simp only [foM, foMF, ih, pm_eq, pfm_eq, mul_F, by_eq] <;> rfl
def arFF (a : Array Q) : Fn := fun r D => let G := fT (eqL r) a; VP.sm G.size fun i => VP.gd G i * VP.gd D i
@[csimp] theorem arF_F : @arF = @arFF := by unfold arFF; (try rw [mF_eq]); rfl
def f8F (P : Pv) (v : PX) : VP (List Q × Q × Q × (ℕ → Q) × Array Q) := (foM L P 7 [] v P.2.1).bind fun a => if a.2.1.j ≤ 2048 ∧ a.2.1.l.all (·.1 < 2048) then
  .rcv (2 + L.np) fun m => .ch L.gf fun z => .ret (a.1, z, m 0 + z * (a.2.1.c + m 1 + z * m 1), fun p => a.2.2 p + (z + (P.1 p).getD 7 0) * m (2 + p), VP.acc 3072 (a.2.1.l.map fun y => (1024 + y.1, y.2))) else .rej
@[csimp] theorem f8_F : @f8 = @f8F := by unfold f8F; (try rw [mF_eq]); rfl
def opMF (Z U : Lu) (r : List Lu) (P : Pv) (F : Fn) (v : PX) : VO := let S := SY f; lift f.X (f8 L P v) fun a => comV f U fun P' => let z := a.1 ++ [a.2.1]
  qryV f L S 0 P z (fun y D => let r := y.drop 8; (1 + a.2.1) * F (a.1 ++ r) D + a.2.1 * arF a.2.2.2.2 r D) a.2.2.1 a.2.2.2.1 (opnV f S Z r U 2 3 [z] P')
@[csimp] theorem opM_F : @opM = @opMF := by unfold opMF; (try rw [mF_eq]); rfl
end VO
namespace Vs
variable (s : Vs)
def mkUF (E : En) (e : Array Q) : Array Q := let a := VP.acc (25 * s.nm) (pm (l := E) fun x => (25 * x.2.1 + x.2.2 / 2 % 25, if x.2.2 % 2 = 1 then x.1 * VP.gd e (x.2.2 / 50) else 0))
  VP.tb 1600 fun x => smFold s.nm fun m => let y := VP.gd a (25 * m + x / 64); if y = 0 then 0 else y * s.mp m (x % 64)
@[csimp] theorem mkU_F : @mkU = @mkUF := by funext; simp only [mkU, mkUF, pm_eq, pfm_eq, smFold_eq, smPar_eq, mul_F, by_eq] <;> rfl
@[inline] def kbF (i : Nat) (f : Nat → Q) : Q := let a := s.KA i; if a = 0 then 0 else VP.sm 64 fun z => if a.getLsbD z then f z else 0
@[csimp] theorem kb_F : @kb = @kbF := by unfold kbF; (try rw [mF_eq]); rfl
def prXF (c : List Q) : Q := let a := eqA ((IndexMaps.pick 0 c s.sY).drop (s.LN + 6)); VP.sm s.k.f.neu (VP.gd a)
@[csimp] theorem prX_F : @prX = @prXF := by unfold prXF; (try rw [mF_eq]); rfl
def livF (c : List Q) : Q := let a := eqA (c.drop 7); VP.sm s.blk (VP.gd a)
@[csimp] theorem liv_F : @liv = @livF := by unfold livF; (try rw [mF_eq]); rfl
def hjF (xr c : List Q) : Array Q := let a := eqA (c.drop 7); let u := eqA (xr.drop (11 + s.hb)); VP.tb (s.blk * s.NU) fun h => VP.gd a (h / s.NU) * VP.gd u (h % s.NU)
@[csimp] theorem hj_F : @hj = @hjF := by unfold hjF; (try rw [mF_eq]); rfl
def headYF (x : ℕ → Q) (y : List Q) : VP (List Q × En × PX) := let k := s.k; let g := k.f.gg; let az := k.P.az.toArray; let fa := k.P.fx.toArray; let nf := k.P.fx.length; let nu := monA (y.drop (g + 3)); let n := k.P.w.size; let na := k.P.az.length
  (k.stM (fun c => s.liv (k.unp c)) k.DM (y.take (g + 3)) (VP.acc (n + nf) ((List.range (na + nf)).map fun i => (if i < na then az.getD i 0 else n + (i - na), VP.gd nu i))) ⟨0, 0, []⟩).bind fun o =>
  let p := k.pullA (k.cov 0 0).toList (0, o.2.1); let e := eqA o.1; let pm := VP.tb (4 * k.ni) fun t => VP.sm e.size fun j => if k.nat j / 2 ^ 7 < s.blk then VP.gd e j * SlotProgramsModel.q2 (pubK x (k.ni * k.nat j) t) 0 else 0
  .ret (k.unp o.1, s.ents (k.ord.map (VP.gd p.2)) ((R k.fx.size).map fun i => VP.gd o.2.1 (n + i)),
    o.2.2.ad ((p.1 + VP.sm nf fun i => (fa.getD i ([], [], 0)).2.2 * VP.gd o.2.1 (n + i)) * s.liv (k.unp o.1) + ls k.ord fun i => match k.P.w[i]? with | some (KeccakPrograms.Wire.pub t) => VP.gd p.2 i * VP.gd pm t | _ => 0))
@[csimp] theorem headY_F : @headY = @headYF := by unfold headYF; (try rw [mF_eq]); rfl
def hMF (n c : Q) (h : Array Q) : Array Q := VP.tb (s.MU + h.size) fun i => if i < s.MU then if i + 1 = s.MU then n else 0 else c * VP.gd h (i - s.MU)
@[csimp] theorem hM_F : @hM = @hMF := by unfold hMF; (try rw [mF_eq]); rfl
def backMF (c : List Q) (E : En) (v : PX) : VP ResM := let n := 1600 * s.k.f.neu
  .rcv 1 fun v1 => (qrM (s.k.LC + 6) [] (v.tk 1 (v1 0))).bind fun b => (layM (fun c => s.liv ((IndexMaps.pick 0 c s.sY).take s.LN) * s.prX c) 24 (IndexMaps.pick 0 (c ++ b.1) s.sX) (s.mkU E (eqA b.1)) b.2).bind fun y => .ch 0 fun mu =>
  let p := IndexMaps.pick 0 y.1 s.sY; let e := eqA (p.drop s.LN); let U := y.2.1
  (qrM (s.PB + 6) [] ((((y.2.2.ad (s.liv (p.take s.LN) * VP.sm n fun i => VP.gd e (i / 25) * s.kb i fun z => VP.gd U (64 * (i % 25) + z))).sc mu).on v.j 1).ad (v1 0 + s.liv c * ls E fun x => if x.2.2 % 2 = 0 then x.1 * s.kb (x.2.2 / 2) (s.mp x.2.1) else 0))).bind fun xi =>
  let xr := IndexMaps.pick 0 xi.1 s.κ; let ez := eqA (xr.take 6); let ep := eqA (xr.drop 6); let dm := VP.tb s.nm fun m => VP.sm 64 fun z => VP.gd ez z * s.mp m z; let du := VP.tb 25 fun l => VP.sm 64 fun z => VP.gd ez z * VP.gd U (64 * l + z)
  let ec := eqA ((s.pt xr c).take 5); let TF := VP.tb 32 s.k.f.TF
  .rcv 1 fun a => .ch 0 fun n3 => .rcv 32 fun w => .chv 33 fun sg => let sg := Array.ofFn sg
    .ret ⟨(((xi.2.tk n3 (a 0)).ad (VP.sm 32 fun i => VP.gd ec i * w i)).sc (VP.gd sg 32)).ad (VP.sm 32 fun j => VP.gd sg j * VP.sm 32 fun i => VP.gd TF i * sq j (w i)), sg,
      [(s.pu xr c, s.hM n3 (ls E fun x => if x.2.2 % 2 = 0 then x.1 * ((s.PS (x.2.2 / 2)).elim 0 (VP.gd ep) * VP.gd dm x.2.1) else 0) (s.hj xr c)),
       (s.pu xr (p.take s.LN), s.hM 0 (mu * VP.sm n fun i => VP.gd e (i / 25) * ((s.PS i).elim 0 (VP.gd ep) * VP.gd du (i % 25))) (s.hj xr (p.take s.LN)))]⟩
@[csimp] theorem backM_F : @backM = @backMF := by unfold backMF; (try rw [mF_eq]); rfl
def wtMF (o : ResM) : Fn := fun z D => let b := s.ub; let e := eqA (z.drop b); ls o.t fun x => if ¬ (x.1.length = b ∧ x.2.size ≤ 2 ^ (s.k.f.LN + 16 - s.ub)) then 0 else
  smPar 32 fun j => let l := eqL (x.1.map (sq j)); let T := fT (l.drop z.length) D; VP.gd o.sg j * (p2 l z * VP.sm x.2.size fun i => sq j (VP.gd x.2 i) * (VP.gd e (i % e.size) * VP.gd T (i / e.size)))
@[csimp] theorem wtM_F : @wtM = @wtMF := by funext; simp only [wtM, wtMF, pm_eq, pfm_eq, smFold_eq, smPar_eq, mul_F, by_eq] <;> rfl
variable (L U Z : Lu) (r : List Lu)
def allMF (P : Pv) (x : ℕ → Q) : VO := .cn (5 + s.k.f.X) (s.LN + s.k.NRB) fun w => lift s.k.f.X ((s.headY x (List.ofFn fun i : Fin (s.k.f.gg + 3 + s.k.NRB) => w (if i < s.k.f.gg then s.k.f.gg - 1 - i else i))).bind fun g => s.backM g.1 g.2.1 g.2.2) fun o => opM s.k.f L Z U r P (s.wtM o) o.v
@[csimp] theorem allM_F : @allM = @allMF := by unfold allMF; (try rw [mF_eq]); rfl
def tvXF (sx : (ℕ → Q) → Vs) (t : ℕ) (F : List (List Q)) : Q := if 4 ≤ t then tb4 (t - 4) F else let a := fun i => (F.getD i []).toArray; let W := a 0; let x := a 1; let w := a 2; let m := a 3
  if run (VP.gd W) ((sx (VP.gd x)).allM L U Z r (pvM s.k.f L (VP.gd w) (VP.gd m)) (VP.gd x)) (s.schM L U Z r) 0 then 0 else 1
@[csimp] theorem tvX_F : @tvX = @tvXF := by unfold tvXF; (try rw [mF_eq]); rfl
end Vs
end ReferenceVerifier
namespace ByteImages.FTwoLanes.Im
open SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf TL
variable (I : Im)
def gdXF (i : ℕ) : GD 1 := let s := I.vX i; let l := I.lX i s
  tabD (I.hd i (2 * I.su i 6) (.inl c0, [])) s.k I.la (s.tvX l.1 l.2.1 l.2.2.2 l.2.2.1 (s.sx I.la)) fun _ => s.refX l.1 l.2.1 l.2.2.2 l.2.2.1 (s.k.f.ns + 2 * 2 ^ I.la)
@[csimp] theorem gdX_F : @gdX = @gdXF := by unfold gdXF; (try rw [mF_eq]); rfl
def preXF (ptr : Tm → ℕ) (pa : Array Q → ℕ) (i : ℕ) : GD 1 × Wr × List ReferenceVerifier.Ins × ((ℕ → Q) → Bool) := let d := I.gdX i; let r := d.ref (); let s := cps ptr pa r {} []; let e := I.su i 19 / 4 % 2 = 1
  (d, wr (if e then (· / 8 + 1) else nbA) e (I.vX i).k.f.lv, r, (test (lift d.tv) · s))
@[csimp] theorem preX_F : @preX = @preXF := by unfold preXF; (try rw [mF_eq]); rfl
#print axioms preX_F
end ByteImages.FTwoLanes.Im
end TowerProofs
