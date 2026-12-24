import TowerProofs.SlotEvaluators
import TowerProofs.BuiltLevels
import TowerProofs.LayerEvaluators
import TowerProofs.ReferenceSections
/-! One verifier term VQ for a format: it is round-by-round sound for SlotProgramsModel.Prog.Rows (safeQ) and meets every premise of run_vf (premQ). -/
open Finset
namespace TowerProofs.ReferenceVerifier
open IndexMaps WeightExact Fmt IP
attribute [local irreducible] instFintypeQ
variable {Msg Cell : Type} [Fintype Cell] (c : Coin Cell) (dK : Msg → ℕ → Q) (f : Fmt) (P : SlotProgramsModel.Prog) (TB : T2 Q)
def kl : KL := ⟨f.gg, f.C, f.H, f.nu, lg f.nu, f.sp, f.NE, f.LN + 10⟩
noncomputable def lv0 (q : Lv) : LvC ⊕ UdC → LvX Q Cell Msg
  | .inl p => c.lvC p (q.lk + lg q.nco) fun s => decQ f 0 7 (dK s)
  | .inr p => c.lvF p (q.lk + lg q.nco) fun s => decQ f 0 p.R (dK s)
noncomputable def lvs : ℕ → List Lv → List LvC → List (LvX Q Cell Msg)
  | l, q :: r, p :: s => c.lvU p (q.lk + lg q.nco) (fun m => decQ f l p.R (dK m)) :: lvs (l + 1) r s
  | _, _, _ => []
def Num (q : Lv) (X R nv n k t gq gf : ℕ) : Prop := X = f.X ∧ t = q.t ∧ gq = q.gq ∧ gf = q.gf ∧
  n = 2 ^ (q.lk + lg q.nco) ∧ 10 ≤ q.lk + lg q.nco ∧ q.lk + lg q.nco ≤ 32 ∧ 1 < k ∧ k ≤ 2 ^ nv ∧ t < 2048 ∧ gq ≤ 128 ∧ gf + X ≤ 128 ∧ R + nv ≤ 64 ∧ R ≤ 16
def Up : ℕ → ℕ → List Lv → List LvC → Prop
  | k, _, [], [] => k = f.mf ∧ 0 < f.mf
  | k, nv, q :: r, p :: s => p.ok = true ∧ (p.mn = 1 ∧ p.md = p.n) ∧ Num f q p.X p.R p.nv p.n p.k p.t p.gq p.gf ∧ p.R = q.fb ∧ q.np = p.R + 3 ∧ k = 2 ^ p.R * p.k ∧ nv = p.R + p.nv ∧ Up p.k p.nv r s
  | _, _, _, _ => False
def Bot (q : Lv) (r : List Lv) (s : List LvC) : LvC ⊕ UdC → Prop
  | .inl p => p.ok = true ∧ (p.mn = 1 ∧ p.md = p.n) ∧ q.np = 13 ∧ 10 ≤ p.nv ∧ Num f q p.X p.R p.nv p.n p.k p.t p.gq p.gf ∧ p.R = 7 ∧ p.nv = f.LN + 9 ∧ Up f p.k p.nv r s
  | .inr p => p.ok ∧ q.np = 0 ∧ Num f q p.X p.R p.nv p.n p.k p.t p.gq p.gf ∧ p.R = 7 ∧ p.nv = f.LN + 9 ∧ Up f p.k p.nv r s
def words (s : Msg) : List Q := (R f.ns).map (dK s)
noncomputable def layQ : IP Msg Cell (ℕ → ClX Q) := if f.pl then chalL (5 + f.X + 64 * (9 + f.NT + 13)) (c.rd (5 + f.X) fun w (i : Fin (9 + f.NT + 13)) => w i)
  fun k => playersX dK (c.src f.X) f.X (9 + f.NT) IndexMaps.ns (plE (kl f) P f.NT) 3 (List.ofFn k) 0 else runX dK (c.src f.X) f.X lcQ f.NE IndexMaps.ns (sysE (kl f) P lcQ) (c.top f.X f.NE) 3
noncomputable def midQ (s : Msg) : IP Msg Cell (ClX Q) :=
  if P.clm = [] then plainX dK (c.src f.X) f.X f.gg f.sp (10 + lg f.nu) (slotE f (kl f) P TB (words dK f s)) (c.rd (5 + f.X) fun w => (fun i => w i, fun i => w (f.sp + i))) else
  klaneX dK (c.src f.X) f.X f.gg f.sp (10 + lg f.nu) (slotE f (kl f) P TB (words dK f s)) (clms f TB) (c.rd (4 + f.X) fun w => (fun i => w (f.gg + i), fun i => w i)) (c.rd (5 + f.X) fun w => (fun i => w i, w f.sp))
variable (q : Lv) (r : List Lv) (p : LvC ⊕ UdC) (s : List LvC)
noncomputable def VQ := VF dK (c.src f.X) f.X (layQ c dK f P) 3 1 28 (pick 0 · [7, 6, 5, 2, 1, 0]) (pick 0 · [10, 9, 8, 4, 3]) tfQ (lv0 c dK f q p) (lvs c dK f 1 r s) fun x => (midQ c dK f P TB x).bind fun k => .ret fun _ => k
/-- facts on the format, the lane program and the certificates; all but the first clause of clm in ok are decidable -/
structure Good : Prop where
  lv : f.lv = q :: r ∧ q.fb = 1 ∧ Bot f q r s p
  con : f.CB = cbQ ∧ ∀ i < 4, lcQ.TH i = f.th i ∧ lcQ.RV i = f.v i
  fit : Fits f (kl f) P
  ok : (kl f).OK P (clms f TB) TB
  A : (clms f TB).OK
  up : ∀ s < 13, 2 ^ s ∣ KL.up P s
  run : ∀ q ∈ (8, f.voff, f.clm.length) :: f.fac, lg q.2.2 ≤ f.sp ∧ 2 ^ lg q.2.2 ∣ q.2.1 ∧ q.2.1 + 2 ^ lg q.2.2 ≤ 2 ^ f.sp
  num : f.X ≤ 12 ∧ lg f.clm.length + f.gg ≤ 16 ∧ f.sp + f.gg ≤ 30 ∧ f.NE ≤ 114 ∧ f.NT ≤ f.NE ∧ (f.pl → f.NT ≤ 10) ∧ 0 < f.C ∧ f.nm ≤ f.ns ∧ P.clm.length = f.clm.length
  nd : (f.clm.map (·.2)).eraseDups.Nodup
  ct : ∀ l < 4, ∀ y < 128, ∀ t k, toK ((f.ct (8 * (128 * t + 2 * k + y / 32 % 2) + y / 64 * 4 + y % 4)).testBit (y % 32 / 4 * 4 + l)) = KL.cb P l t k y
  len : ∀ x ∈ P.clm, ∀ i < 8, ∀ l, x.2.2[go i]? = some (some l) → l.length ≤ 2 ^ f.gb (go i)
/-- the tables: tabN's below 11, the lane's, and all of them multilinear (exists_tv gives TB) -/
structure Tabs (tv : ℕ → List (List Q) → Q) : Prop where
  n : ∀ t < 11, ∀ F, tv t F = SlotProgramsModel.tabN t (vx F)
  p : ∀ F, tv f.tab F = SlotProgramsModel.tabP P (vx F) (SlotProgramsModel.inner P.view (vx F))
  ml : ∀ t v, (∀ i < 8, (v.getD (go i) []).length ≤ 2 ^ f.gb (go i)) → tv t v = KL.tv (clms f TB) TB t v
variable {c f P TB q r p s}
theorem Num.fit {X R nv n k t gq gf} (h : Num f q X R nv n k t gq gf) (m : 4096 ≤ c.n) : c.Fit X R nv n k t gq gf (q.lk + lg q.nco) := by unfold Num at h; unfold Coin.Fit; tauto
theorem lvs_ok (m : 4096 ≤ c.n) : ∀ l r s (L : TowerProofs.Lv Q Cell Msg), Up f L.c.k L.nv r s → Chain (1 / 2 ^ (128 + f.X)) L ((lvs c dK f l r s).map (·.toLv)) ∧ ∀ x ∈ lvs c dK f l r s, x.Exact
  | _, [], [], _, _ => ⟨trivial, by simp [lvs]⟩
  | l, q :: r, p :: s, _, ⟨a, b, n, _, _, d, e, u⟩ => by
    have o := Coin.lvU_ok (fun m => decQ f l p.R (dK m)) a b (n.fit m)
    have i := lvs_ok m (l + 1) r s (c.lvU p (q.lk + lg q.nco) fun m => decQ f l p.R (dK m)).toLv u
    exact ⟨⟨d, e, n.1 ▸ o.1, i.1⟩, List.forall_mem_cons.mpr ⟨o.2, i.2⟩⟩
theorem neu_le (h : Good f P TB q r p s) : f.C ≤ 2 ^ (f.NT - f.gg) ∧ f.gg ≤ f.NT ∧ f.C ≤ 2 ^ (f.NE - f.gg) := by
  have a : f.C ≤ 2 ^ (f.NT - f.gg) := by rw [NT, Nat.add_sub_cancel, show f.neu = f.C from h.fit.e.2.2.2.2.2.1]; exact le_lg _
  exact ⟨a, Nat.le_add_left _ _, a.trans (Nat.pow_le_pow_right two_pos (by have := h.num; omega))⟩
theorem safeQ (h : Good f P TB q r p s) (m : 4096 ≤ c.n) {tv} (t : Tabs f P TB tv) : IOP.Safe (1 / 2 ^ (128 + f.X)) (fun T o => (T[1]?.bind fun t => t 0) = some o.1 ∧ ∀ al < 2 ^ f.gg,
    P.Rows tv (pubV f (words dK f o.1) al) ((kl f).cl ((c.core f.X dK ((kl f).sys P) (f.LN + 10) (lv0 c dK f q p) (lvs c dK f 1 r s)).X T o) al)) (VQ c dK f P TB q r p s) [] := by
  have n := h.num; have z := h.fit.n; have w := neu_le h; have ne : 4 ≤ f.NE := h.ok.ne.1
  dsimp only [kl] at z
  obtain ⟨o, ex⟩ : (c.core f.X dK ((kl f).sys P) (kl f).nJ (lv0 c dK f q p) (lvs c dK f 1 r s)).OK (1 / 2 ^ (128 + f.X)) ∧ ∀ l ∈ lv0 c dK f q p :: lvs c dK f 1 r s, l.Exact := by
    have b := h.lv.2.2
    cases p with
    | inl p =>
      obtain ⟨a, b, _, d, e, x, y, u⟩ := b
      have o := Coin.lvC_ok (fun s => decQ f 0 7 (dK s)) a b d (e.fit m)
      have i := lvs_ok dK m 1 r s (lv0 c dK f q (.inl p)).toLv (by show Up f p.k (8 + 2 + (p.nv - 10)) r s; rwa [Nat.add_sub_cancel' d])
      exact ⟨c.core_ok n.1 m ⟨n4_bits _ _ _, n.2.2.2.1⟩ ⟨rfl, by show p.R + (8 + 2 + (p.nv - 10)) = 6 + (f.LN + 10); omega⟩ (fun _ _ => decQ_fix f h.con.1 7 _ _) (e.1 ▸ o.1) i.1, List.forall_mem_cons.mpr ⟨o.2, i.2⟩⟩
    | inr p =>
      obtain ⟨a, _, e, x, y, u⟩ := b
      have o := Coin.lvF_ok (fun s => decQ f 0 p.R (dK s)) a (e.fit m)
      have i := lvs_ok dK m 1 r s (lv0 c dK f q (.inr p)).toLv u
      exact ⟨c.core_ok n.1 m ⟨n4_bits _ _ _, n.2.2.2.1⟩ ⟨rfl, by show p.R + p.nv = 6 + (f.LN + 10); omega⟩ (fun _ _ => decQ_fix f h.con.1 7 _ _) (e.1 ▸ o.1) i.1, List.forall_mem_cons.mpr ⟨o.2, i.2⟩⟩
  obtain ⟨lay, h1, h2⟩ : ∃ lay', Sim (fun a b => ∀ j, (a j).Rep (kl f).nJ (b j).v (b j).U (b j).w 0) (layQ c dK f P) lay' ∧ ∀ W, (∀ J u, Bit (W J u)) → ¬ ((kl f).sys P).Rows (kl f).nJ W 3 →
      Safe (1 / 2 ^ (128 + f.X)) (fun c : ℕ → Claim Q => ∃ j ≤ 3, (c j).False (kl f).nJ W) lay' := by
    unfold layQ; split_ifs with l
    · exact c.plainQ dK (L := kl f) ⟨n.1, by omega, n.2.2.2.2.2.1 l, ne, (Nat.mul_le_mul_right _ w.1).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (Nat.sub_add_cancel w.2.1).le), h.ok.ct⟩
        (plE_exact P ⟨ne, n.2.2.2.2.1, w.2.1, w.1, by show 11 + f.gg ≤ f.LN + 10; omega⟩) _
    · exact ⟨_, run_sim (sysE_exact (L := kl f) P lcQ ⟨ne, w.2.1.trans n.2.2.2.2.1, w.2.2, by show 11 + f.gg ≤ f.LN + 10; omega⟩), fun _ w n => Sys.run_safe _ o.Y w o.C o.s o.top n⟩
  refine IOP.Safe.mono le_rfl (fun T a _ y => ⟨y.1, fun al l => ⟨(y.2 al l).1, (y.2 al l).2.1, fun x k => ((y.2 al l).2.2 x k).trans (t.ml _ _ fun i j => ?_).symm⟩⟩)
    (c.nodeQ dK (fun x => pubV f (words dK f x)) 28 o ex ⟨n.1, by omega, n.2.1, by show f.sp ≤ 30; omega⟩ h.ok h.A h1 h2
      (fun x => slotE_exact _ h.ok ⟨z.1, by show 9 + f.gg ≤ f.LN + 10; omega, z.2.2.2.2⟩ h.up h.run fun q m => ⟨(h.fit.k.2.2.2 q m).1, (h.fit.k.2.2.2 q m).2.1⟩) fun _ => by show f.sp + f.gg ≤ 32; omega)
  have := h.len x k i j
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases e : x.2.2[go i]? with _ | _ | l
  exacts [Nat.zero_le _, Nat.one_le_two_pow, by simpa using this l e]
variable (C : Cx Msg Cell)
theorem hLs (cb : f.CB = cbQ) : ∀ l g0 q r s (L : LvX Q Cell Msg), C.HL f l g0 q L → Up f L.c.k L.nv r s → C.HLs f l g0 q r L (lvs C.c C.dK f (l + 1) r s)
  | _, _, _, [], [], _, h, u => ⟨h, u⟩
  | l, _, _, q :: r, p :: s, _, h, ⟨_, _, n, a, b, _, e, u⟩ => ⟨h, hLs cb _ _ q r s _ (hLU C cb (Nat.succ_ne_zero l) ⟨n.1, a, n.2.1, n.2.2.1, n.2.2.2.1, b⟩
      (by have := h.num.2.2.2; unfold Num at n; omega)) u⟩
theorem premQ {γ} (h : Good f P TB q r p s) (t : Tabs f P TB C.tv) : C.HLs f 0 0 q r (lv0 C.c C.dK f q p) (lvs C.c C.dK f 1 r s) ∧ (∀ i < 32, tfQ i = f.TF i) ∧
    (f.pl = true → C.HP f (plE (kl f) P f.NT)) ∧ (f.pl = false → C.HS f lcQ (sysE (kl f) P lcQ)) ∧
    ∀ sb, ∀ S : LV, S.length = f.ns → (∀ i < f.ns, C.dK C.x i = C.D (g S i)) → C.Tr γ (f.klane sb) (midQ C.c C.dK f P TB C.x) (C.RK f sb S) := by
  have n := h.num; have z := h.fit.n; have w := neu_le h
  have F : C.Fit f (kl f) P := ⟨t.n, ⟨rfl, h.fit.e.2.2.2.2.2.1, rfl, n.2.2.2.2.2.2.1, by omega, z.2.2.1⟩, h.ct⟩
  refine ⟨?_, fun i _ => by rw [TF, h.con.1]; rfl, fun l => Cx.hp F h.ok l n.2.2.2.2.1,
    fun l => Cx.hs F h.ok lcQ_ok (h.con.1 ▸ cantorQ) (by rw [h.con.1]; rfl) l ⟨rfl, w.2.1.trans n.2.2.2.2.1, w.2.2⟩ h.con.2, fun sb S a b => ?_⟩
  · have b := h.lv.2.2; have fb := h.lv.2.1
    cases p with
    | inl p =>
      obtain ⟨_, _, a, d, e, x, y, u⟩ := b
      exact hLs C h.con.1 _ _ _ _ _ _ (hLC C h.con.1 ⟨e.1, x, fb, e.2.1, e.2.2.1, e.2.2.2.1, a⟩ (by unfold Num at e; omega)) (by show Up f p.k (8 + 2 + (p.nv - 10)) r s; rwa [Nat.add_sub_cancel' d])
    | inr p =>
      obtain ⟨_, a, e, x, y, u⟩ := b
      exact hLs C h.con.1 _ _ _ _ _ _ (hLF C h.con.1 ⟨e.1, by simp [fbO, x, fb], e.2.1, e.2.2.1, e.2.2.2.1, a⟩ (by unfold Num at e; omega)) u
  · have e : words C.dK f C.x = C.dl S := List.ext_getElem (by simp [words, R, Cx.dl, a]) fun i l k => by
      have l : i < f.ns := by simpa [words, R] using l
      simp [words, R, Cx.dl, b i l, g, a, l]
    have T := hT C h.fit h.ok t.p sb (S := S) (by omega)
    unfold midQ; rw [e]; split_ifs with y
    · exact Cx.klane0_tr T (by simp [← n.2.2.2.2.2.2.2.2, y])
    · exact Cx.klane_tr T (hK C h.fit h.nd t.ml sb _) (by simpa [← n.2.2.2.2.2.2.2.2] using y)
#print axioms safeQ
#print axioms premQ
end TowerProofs.ReferenceVerifier
