import TowerProofs.TowerNodeRank
/-! The field on two machine words, exact table values, and terms compiled once into a straight-line program. -/
set_option maxRecDepth 20000
namespace TowerProofs.GSeal.ImagePinning
open Rows hiding Prog
open SlotProgramsModel ReferenceVerifier WeightExact Q
structure W where (h l : UInt64)
namespace W
def φ (a : W) : Q := jn a.h a.l
def ψ (q : Q) : W := ⟨(BitVec.toNat q >>> 64).toUInt64, (BitVec.toNat q).toUInt64⟩
instance : Zero W := ⟨⟨0, 0⟩⟩
instance : Add W := ⟨fun a b => ⟨a.h ^^^ b.h, a.l ^^^ b.l⟩⟩
def g2 (b : UInt64) : ℕ → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → W
  | 0, _, _, _, s, r => ⟨s, r⟩
  | n+1, i, h, l, s, r => let m : UInt64 := if (b >>> i) &&& 1 == 1 then 0xffffffffffffffff else 0
      g2 b n (i + 1) (h <<< 1 ||| l >>> 63) (l <<< 1 ^^^ (if h >>> 63 == 1 then 0x87 else 0)) (s ^^^ (h &&& m)) (r ^^^ (l &&& m))
def g1 (b c : UInt64) : ℕ → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → W
  | 0, _, h, l, s, r => g2 c 64 0 h l s r
  | n+1, i, h, l, s, r => let m : UInt64 := if (b >>> i) &&& 1 == 1 then 0xffffffffffffffff else 0
      g1 b c n (i + 1) (h <<< 1 ||| l >>> 63) (l <<< 1 ^^^ (if h >>> 63 == 1 then 0x87 else 0)) (s ^^^ (h &&& m)) (r ^^^ (l &&& m))
def mul (a b : W) : W := if a.h = 0 ∧ a.l = 1 ∨ b.h = 0 ∧ b.l = 0 then b else if a.h = 0 ∧ a.l = 0 then a else g1 a.l a.h 64 0 b.h b.l 0 0
instance : Mul W := ⟨mul⟩
theorem hi_jn (h l) : hi (jn h l) = h := congrArg UInt64.ofBitVec (hi_q2 l.toBitVec h.toBitVec)
theorem lo_jn (h l) : lo (jn h l) = l := congrArg UInt64.ofBitVec (lo_q2 l.toBitVec h.toBitVec)
@[simp] theorem φψ (q) : φ (ψ q) = q := jn_hl q
@[simp] theorem φ0 : φ 0 = 0 := by decide
@[simp] theorem φ_add (a b) : φ (a + b) = φ a + φ b := jn_xor ..
theorem g2_eq (b) : ∀ n i h l s r, φ (g2 b n i h l s r) = goU b (fun _ _ s r => jn s r) n i h l s r
  | 0, _, _, _, _, _ => rfl
  | n + 1, _, _, _, _, _ => g2_eq b n ..
theorem g1_eq (b c) : ∀ n i h l s r, φ (g1 b c n i h l s r) = goU b (goU c (fun _ _ s r => jn s r) 64 0) n i h l s r
  | 0, _, _, _, _, _ => g2_eq ..
  | n + 1, _, _, _, _, _ => g1_eq b c n ..
@[simp] theorem φ_mul (a b) : φ (a * b) = φ a * φ b := by
  obtain ⟨h, l⟩ := a; obtain ⟨s, r⟩ := b
  show φ (mul _ _) = _; unfold mul; dsimp only; split_ifs with x y
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := x; exacts [(one_mul _).symm, (mul_zero _).symm]
  · obtain ⟨rfl, rfl⟩ := y; exact (zero_mul _).symm
  · refine (g1_eq ..).trans (Eq.trans ?_ (if_neg fun e : jn h l = 1#128 => x (.inl ⟨(hi_jn h l).symm.trans (congrArg hi e), (lo_jn h l).symm.trans (congrArg lo e)⟩)).symm)
    simp only [φ, hi_jn, lo_jn]; rfl
theorem φ_eq0 {a} : φ a = 0 ↔ a.h = 0 ∧ a.l = 0 := ⟨fun e => ⟨(hi_jn ..).symm.trans (congrArg hi e), (lo_jn ..).symm.trans (congrArg lo e)⟩, fun e => by cases a; obtain ⟨rfl, rfl⟩ := e; exact φ0⟩
def sq : ℕ → W → W
  | 0, x => x
  | j + 1, x => sq j (x * x)
theorem φ_sq : ∀ j x, φ (sq j x) = ReferenceVerifier.sq j (φ x)
  | 0, _ => rfl
  | j + 1, x => by rw [sq, φ_sq j, φ_mul]; rfl
def inv : ℕ → W → W → W
  | 0, _, r => r
  | n + 1, a, r => let s := a * a; inv n s (r * s)
theorem φ_inv : ∀ n a r, φ (inv n a r) = invGo n (φ a) (φ r)
  | 0, _, _ => rfl
  | n + 1, a, r => by rw [inv, φ_inv n, φ_mul r, φ_mul, invGo]
@[inline] def bit (a : W) (i : ℕ) : Bool := if i < 64 then (a.l >>> i.toUInt64) &&& 1 == 1 else (a.h >>> (i - 64).toUInt64) &&& 1 == 1
theorem bit_eq (a : W) {i} (u : i < 128) : a.bit i = (φ a).bit i := by
  have k : ∀ (x : UInt64) j, j < 64 → ((x >>> j.toUInt64) &&& 1 == 1) = x.toBitVec.getLsbD j := fun x j v => by
    rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toBitVec_inj]
    show (x >>> j.toUInt64).toBitVec &&& 1#64 = 1#64 ↔ _
    rw [tst]; simp [Nat.mod_eq_of_lt v]
  show _ = (a.h.toBitVec ++ a.l.toBitVec : BitVec (64 + 64)).getLsbD i
  rw [BitVec.getLsbD_append, bit]; split <;> exact k _ _ (by omega)
/-- the nonzero images of a map -/
def sp (m : ℕ → Q) : ℕ → List (ℕ × W)
  | 0 => []
  | n + 1 => if m n = 0 then sp m n else (n, ψ (m n)) :: sp m n
def ap (x : W) : List (ℕ × W) → UInt64 → UInt64 → W
  | [], s, r => ⟨s, r⟩
  | e :: l, s, r => if x.bit e.1 then ap x l (s ^^^ e.2.h) (r ^^^ e.2.l) else ap x l s r
theorem φ_ap (m x) : ∀ n ≤ 128, ∀ a : W, φ (ap x (sp m n) a.h a.l) = φ a + apl m (φ x) n
  | 0, _, a => (add_zero _).symm
  | n + 1, u, a => by
    have := φ_ap m x n (by omega)
    rw [sp, apl]; split
    · next e => rw [this, e, add_zero, ite_self]
    · rw [ap, bit_eq _ u]; split
      · exact (this (a + ψ (m n))).trans (by rw [φ_add, φψ]; ring)
      · exact this a
@[specialize] def sm (n : ℕ) (f : ℕ → W) : W := n.fold (fun i _ s => s + f i) 0
@[simp] theorem φ_sm (n f) : φ (sm n f) = SlotProgramsModel.sm n fun i => φ (f i) := by induction n <;> simp_all [sm, SlotProgramsModel.sm, Nat.fold_succ]
@[inline] def rd (a : Array W) (f : ℕ → W) (i : ℕ) : W := if h : i < a.size then a[i] else f i
@[simp] theorem rd_eq (n f i) : rd ((Array.range n).map f) f i = f i := by unfold rd; split <;> simp
theorem gd_map {α} (f : α → W) (g : α → Q) (h : ∀ a, φ (f a) = g a) (a : Array α) (i) : φ ((a.map f).getD i 0) = (a.map g).getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]; cases a[i]? <;> simp [h]
/-- a program with its views and coefficients on machine words; k = any key set -/
structure PW where
  P : Prog
  vw : Array (Array W)
  fm : Array (List (ℕ × ℕ × W))
  k : Std.HashMap ℕ Unit
def pw (P : Prog) : PW := ⟨P, P.view.map (·.map ψ), P.form.map (·.map fun t => (t.1 / 4096, t.1 % 4096 + 4096 * t.2.1, ψ t.2.2)), P.form.foldl (fun m l => l.foldl (fun m t => m.insertIfNew (t.1 % 4096 + 4096 * t.2.1) ()) m) {}⟩
def tP (u : PW) (x : ℕ → ℕ → W) : W :=
  let fi := fun i => x 4 (i / 64) * x 3 (i % 64); let ai := (Array.range 4096).map fi; let fo := fun i => x 7 (i / 64) * x 6 (i % 64); let ao := (Array.range 32768).map fo
  let inn := fun j => if 52 ≤ j % 4096 then fi (j % 4096 - 52) else sm 128 fun b => (u.vw.getD (j / 4096) #[]).getD b 0 * rd ai fi (ppos (j % 4096) b); let m := u.k.map fun j _ => inn j
  let f := u.fm.map fun l => l.foldl (fun s t => s + t.2.2 * (rd ao fo t.1 * match m[t.2.1]? with | some y => y | none => inn t.2.1)) 0
  sm 4 fun k => let s := [u.P.sa, u.P.sb, u.P.sc, u.P.sx].getD k #[]; x 5 k * sm ((s.size + 63) / 64) fun h => x 2 (h / 64) * x 1 (h % 64) * sm 64 fun i => x 0 i * f.getD (s.getD (64 * h + i) 0) 0
theorem φ_tP (P x) : φ (tP (pw P) x) = tabP P (fun i y => φ (x i y)) (inner P.view fun i y => φ (x i y)) := by
  have m : ∀ (k : Std.HashMap ℕ Unit) (f : ℕ → W) j, (match (k.map fun j _ => f j)[j]? with | some y => y | none => f j) = f j := fun k f j => by rw [Std.HashMap.getElem?_map]; cases k[j]? <;> rfl
  simp only [tP, tabP, pw, m, φ_sm, φ_mul, rd_eq, Array.map_map]
  refine congrArg (SlotProgramsModel.sm 4) (funext fun k => congrArg (_ * ·) (congrArg (SlotProgramsModel.sm _) (funext fun h => congrArg (_ * ·) (congrArg (SlotProgramsModel.sm 64) (funext fun i => congrArg (_ * ·) (gd_map _ _ (fun l => ?_) _ _))))))
  rw [Function.comp, List.foldl_map, ← φ0]
  refine (List.foldl_hom φ fun s t => ?_).symm
  have : ∀ v b, φ (((P.view.map (·.map ψ)).getD v #[]).getD b 0) = (P.view.getD v #[]).getD b 0 := fun v b => by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]; cases P.view[v]? <;> simp; next a => cases a[b]? <;> simp
  simp only [φ_add, φ_mul, φψ, apply_ite φ, φ_sm, SlotProgramsModel.inner, this, Nat.add_mul_mod_self_left, Nat.mod_mod, show (t.1 % 4096 + 4096 * t.2.1) / 4096 = t.2.1 by omega]
def tN (t : ℕ) (x : ℕ → ℕ → W) : W := x 1 0 * x 6 0 * x 7 0 * sm 2 fun n =>
  let a := (Array.range 128).map fun g => (Array.range 32).map fun z => x 4 g * x 3 (32 * n + z); let v : ℕ → Pl W := fun g => look (a.getD g #[])
  let l := if t < 4 then t else if t < 7 then t - 3 else t - 7
  let w := if t < 4 then v else fun _ => p0; let u := if t = 0 then wire0 w else if 4 ≤ t ∧ t < 7 then v else fun _ => p0
  let c := fun i => (Array.range 32).map fun z => if t < 7 then 0 else x 4 (64 * i + 32 * n + z) * x 3 0; let cc := c 0; let cd := c 1
  let H := (Array.range 14).map (Rows.hf w l (look cc) (look cd) u); let s := st w l (look cc) (look cd) u 14; let H := fun h => H.getD h ⟨w, w, p0, s⟩
  sm 128 fun g => x 2 g * sm 32 fun z => let k := Fin.ofNat 8 (z / 4); let j := Fin.ofNat 4 z
    x 0 (32 * n + z) * (x 5 0 * hC w l u H s g k j + x 5 1 * hA l u H g k j + x 5 2 * hB u H g k j + if g / 4 = 28 ∧ 4 ≤ t then x 5 3 * u g k j else 0)
theorem hH {M} [Add M] [Zero M] (w l cc cd) (u : ℕ → Pl M) (d g) : let H := fun h => ((Array.range 14).map (Rows.hf w l cc cd u)).getD h d
    hA l u H g = gA w l cc cd u g ∧ hB u H g = gB w l cc cd u g ∧ hC w l u H (st w l cc cd u 14) g = gC w l cc cd u g := by
  by_cases c : g < 112
  · have : ((Array.range 14).map (Rows.hf w l cc cd u)).getD (g / 8) d = Rows.hf w l cc cd u (g / 8) := by simp [show g / 8 < 14 by omega]
    unfold hA hB hC gA gB gC; simp only [this]; exact ⟨trivial, trivial, trivial⟩
  · unfold hA hB hC gA gB gC; simp only [c, false_and, if_false]; exact ⟨trivial, trivial, trivial⟩
theorem φ_tN (t x) : φ (tN t x) = tabN t fun i y => φ (x i y) := by
  have lk : ∀ (f : ℕ → W), look ((Array.range 32).map fun z => φ (f z)) = Pl.map φ (look ((Array.range 32).map f)) := fun f => funext₂ fun k c => (gd_map _ _ (fun _ => rfl) _ _).symm
  have z : (p0 : Pl Q) = Pl.map φ p0 := funext₂ fun _ _ => φ0.symm
  simp only [tN, tabN, φ_mul, φ_sm, φ_add, hH]
  refine congrArg (_ * ·) (congrArg (SlotProgramsModel.sm 2) (funext fun n => ?_))
  generalize hv : (fun g => look (((Array.range 128).map fun g => (Array.range 32).map fun z => x 4 g * x 3 (32 * n + z)).getD g #[])) = v
  have ev : (fun g => look (((Array.range 128).map fun g => (Array.range 32).map fun z => φ (x 4 g) * φ (x 3 (32 * n + z))).getD g #[])) = fun g => Pl.map φ (v g) := by
    subst hv; funext g; by_cases c : g < 128
    · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, c, if_true, Option.map_some, Option.getD_some, ← φ_mul, lk]
    · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, c, if_false, Option.map_none, Option.getD_none]; exact z
  have ec : ∀ i, (fun z => if t < 7 then 0 else φ (x 4 (64 * i + 32 * n + z)) * φ (x 3 0)) = fun z => φ (if t < 7 then 0 else x 4 (64 * i + 32 * n + z) * x 3 0) := fun i => by simp only [apply_ite φ, φ0, φ_mul]
  have ew : (if t < 4 then fun g => Pl.map φ (v g) else fun _ => p0) = fun g => Pl.map φ ((if t < 4 then v else fun _ => p0) g) := by split; exacts [rfl, funext fun _ => z]
  rw [ev, ec, ec, lk, lk, ew]
  generalize (if t < 4 then v else fun _ => p0) = w
  have eu : (if t = 0 then wire0 fun g => Pl.map φ (w g) else if 4 ≤ t ∧ t < 7 then fun g => Pl.map φ (v g) else fun _ => p0) = fun g => Pl.map φ ((if t = 0 then wire0 w else if 4 ≤ t ∧ t < 7 then v else fun _ => p0) g) := by
    split_ifs; exacts [funext (wire0_map φ φ0 w), rfl, funext fun _ => z]
  simp only [eu, gA_map φ φ_add φ0, gB_map φ φ_add φ0, gC_map φ φ_add φ0, apply_ite φ, φ_mul, φ0]; rfl
def tw (T : ℕ → PW) (i : ℕ) (v : List (List W)) : W := let a := (v.map List.toArray).toArray; let x := fun i y => (a.getD i #[]).getD y 0; if i < 11 then tN i x else tP (T i) x
theorem φ_tw (t : SliceQuantum.Nt) (i v) : φ (tw (fun i => pw (t.T i)) i v) = t.tv i (v.map (List.map φ)) := by
  have : (fun i y => φ (((v.map List.toArray).toArray.getD i #[]).getD y 0)) = vx (v.map (List.map φ)) := funext₂ fun i y => by
    simp only [vx, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getD_eq_getElem?_getD]; cases v[i]? <;> simp; next a => cases a[y]? <;> simp
  simp only [tw, apply_ite φ, φ_tN, φ_tP, this]; rfl
end W
open W
inductive Op | var (n : ℕ) | con (c : W) | add (a b : ℕ) | mac (a b c : ℕ) | sc (c : W) (a : ℕ) | frob (j a : ℕ) | view (m : List (ℕ × W)) (a : ℕ) | div (a b : ℕ) | tab (t : ℕ) (f : List (List ℕ))
variable (tw : ℕ → List (List W) → W) (ρ : ℕ → Q)
def Op.ev (v : Array W) : Op → W
  | var n => ψ (ρ n) | con c => c | add a b => v.getD a 0 + v.getD b 0 | mac a b c => v.getD a 0 * v.getD b 0 + v.getD c 0 | sc c a => c * v.getD a 0 | frob j a => W.sq j (v.getD a 0)
  | view m a => W.ap (v.getD a 0) m 0 0 | div a b => v.getD a 0 * W.inv 127 (v.getD b 0) ⟨0, 1⟩ | tab t f => tw t (f.map (List.map (v.getD · 0)))
def slp (o : Array Op) : Array W := o.foldl (fun v x => v.push (x.ev tw ρ v)) #[]
structure Cs where
  o : Array Op := #[]
  m : Std.HashMap ℕ (Tm × ℕ) := {}
  a : Std.HashMap ℕ (Array Q × List (ℕ × W)) := {}
variable (ptr : Tm → ℕ) (pa : Array Q → ℕ)
@[inline] def emit (x : Op) : Cs → ℕ × Cs | ⟨o, m, a⟩ => let n := o.size; (n, ⟨o.push x, m, a⟩)
@[inline] def mem (t : Tm) (s : Cs) (f : Cs → ℕ × Cs) : ℕ × Cs := match s.m[ptr t]? with
  | some x => if @decide _ (withPtrEqDecEq x.1 t fun _ => inferInstance) then (x.2, s) else f s
  | none => match f s with | (i, ⟨o, m, a⟩) => (i, ⟨o, m.insert (ptr t) (t, i), a⟩)
def vie (M : Array Q) (i : ℕ) : Cs → ℕ × Cs | ⟨o, m, a⟩ => match a[pa M]? with
  | some x => emit (.view (if @decide _ (withPtrEqDecEq x.1 M fun _ => inferInstance) then x.2 else sp (M.getD · 0) 128) i) ⟨o, m, a⟩
  | none => let y := sp (M.getD · 0) 128; emit (.view y i) ⟨o, m, a.insert (pa M) (M, y)⟩
mutual
def cp : Tm → Cs → ℕ × Cs
  | t@(.var n), s => mem ptr t s (emit (.var n))
  | t@(.con c), s => mem ptr t s (emit (.con (ψ c)))
  | t@(.add a b), s => mem ptr t s fun s => match cp a s with | (x, s) => match cp b s with | (y, s) => emit (.add x y) s
  | t@(.sc c a), s => mem ptr t s fun s => match cp a s with | (x, s) => emit (.sc (ψ c) x) s
  | t@(.frob j a), s => mem ptr t s fun s => match cp a s with | (x, s) => emit (.frob j x) s
  | t@(.view M a), s => mem ptr t s fun s => match cp a s with | (x, s) => vie pa M x s
  | t@(.div a b), s => mem ptr t s fun s => match cp a s with | (x, s) => match cp b s with | (y, s) => emit (.div x y) s
  | .pair a b r, s => match cp a s with | (x, s) => match cp b s with | (y, s) => match cp r s with | (z, s) => emit (.mac x y z) s
  | t@(.dot a), s => mem ptr t s fun s => cp a s
  | .ent .., s | .sep _, s => emit (.con 0) s
  | t@(.tab i a), s => mem ptr t s fun s => match cpl a s with | (x, s) => emit (.tab i x) s
def cpl : Tm → Cs → List (List ℕ) × Cs
  | .ent a r, s => match cp a s with | (x, s) => match cpl r s with | (z, s) => ((x :: z.headD []) :: z.tail, s)
  | .sep r, s => match cpl r s with | (z, s) => ([] :: z, s)
  | _, s => ([], s)
end
/-- the program, and the registers that must be zero (true) or nonzero (false) -/
def cps : List ReferenceVerifier.Ins → Cs → List (ℕ × Bool) → Array Op × List (ℕ × Bool)
  | [], s, c => (s.o, c)
  | .chk t :: l, s, c => match cp ptr pa t s with | (i, s) => cps l s ((i, true) :: c)
  | .nz t :: l, s, c => match cp ptr pa t s with | (i, s) => cps l s ((i, false) :: c)
  | _ :: l, s, c => cps l s c
def test (p : Array Op × List (ℕ × Bool)) : Bool := let v := slp tw ρ p.1; p.2.all fun c => let y := v.getD c.1 0; decide (y.h = 0 ∧ y.l = 0) = c.2
def Val (o : Array Op) (i : ℕ) (q : Q) : Prop := i < o.size ∧ φ ((slp tw ρ o).getD i 0) = q
variable (tv : ℕ → List (List Q) → Q)
def Cs.Ok (s : Cs) : Prop := (∀ (k : ℕ) x, s.m[k]? = some x → Val tw ρ s.o x.2 (den tv ρ x.1)) ∧ ∀ (k : ℕ) x, s.a[k]? = some x → x.2 = sp (x.1.getD · 0) 128
def Sx (s s' : Cs) : Prop := s'.Ok tw ρ tv ∧ ∀ i q, Val tw ρ s.o i q → Val tw ρ s'.o i q
def Rs (s : Cs) (r : ℕ × Cs) (q : Q) : Prop := Sx tw ρ tv s r.2 ∧ Val tw ρ r.2.o r.1 q
variable {tw ρ tv ptr pa}
theorem slp_size (o) : (slp tw ρ o).size = o.size := by
  refine Array.foldl_induction (fun i (v : Array W) => v.size = i) rfl fun i v h => by rw [Array.size_push, h]
theorem emit_ok {s : Cs} {x : Op} {q} (o : s.Ok tw ρ tv) (e : φ (x.ev tw ρ (slp tw ρ s.o)) = q) : Rs tw ρ tv s (emit x s) q := by
  have p : slp tw ρ (s.o.push x) = (slp tw ρ s.o).push (x.ev tw ρ (slp tw ρ s.o)) := Array.foldl_push ..
  have k : ∀ i q, Val tw ρ s.o i q → Val tw ρ (s.o.push x) i q := fun i q v =>
    ⟨by rw [Array.size_push]; exact v.1.trans (Nat.lt_succ_self _), by rw [p, ← v.2, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push, if_neg (by rw [slp_size]; exact v.1.ne)]⟩
  exact ⟨⟨⟨fun j y m => k _ _ (o.1 j y m), o.2⟩, k⟩, by simp [emit], by show φ ((slp tw ρ (s.o.push x)).getD s.o.size 0) = q; rw [p, ← e, ← slp_size (tw := tw) (ρ := ρ) s.o]; simp⟩
theorem Sx.rs {s s' r q} (a : Sx tw ρ tv s s') (b : Rs tw ρ tv s' r q) : Rs tw ρ tv s r q := ⟨⟨b.1.1, fun i q v => b.1.2 i q (a.2 i q v)⟩, b.2⟩
theorem mem_ok {t} {s : Cs} {f} (o : s.Ok tw ρ tv) (h : Rs tw ρ tv s (f s) (den tv ρ t)) : Rs tw ρ tv s (mem ptr t s f) (den tv ρ t) := by
  unfold mem; split
  · split
    · next x e c => exact ⟨⟨o, fun _ _ => id⟩, @of_decide_eq_true _ (_) c ▸ o.1 _ _ e⟩
    · exact h
  · refine ⟨⟨⟨fun k x e => ?_, h.1.1.2⟩, h.1.2⟩, h.2⟩
    rw [Std.HashMap.getElem?_insert] at e; split at e
    · cases e; exact h.2
    · exact h.1.1.1 k x e
theorem vie_ok {M : Array Q} {i} {s : Cs} {q} (o : s.Ok tw ρ tv) (v : Val tw ρ s.o i q) : Rs tw ρ tv s (vie pa M i s) (apl (M.getD · 0) q 128) := by
  have e : φ ((Op.view (sp (M.getD · 0) 128) i).ev tw ρ (slp tw ρ s.o)) = apl (M.getD · 0) q 128 := (φ_ap _ _ _ le_rfl 0).trans (by rw [φ0, zero_add, v.2])
  unfold vie; dsimp only; split
  · next x m => split
                · next c => exact emit_ok o (by rw [o.2 _ _ m, @of_decide_eq_true _ (_) c]; exact e)
                · exact emit_ok o e
  · refine emit_ok (s := ⟨s.o, s.m, _⟩) ⟨o.1, fun k x m => ?_⟩ e
    rw [Std.HashMap.getElem?_insert] at m; split at m
    · cases m; rfl
    · exact o.2 k x m
variable (ht : ∀ t f, φ (tw t f) = tv t (f.map (List.map φ)))
include ht
theorem cp_ok (t) : ∀ s : Cs, s.Ok tw ρ tv → Rs tw ρ tv s (cp ptr pa t s) (den tv ρ t) ∧ Sx tw ρ tv s (cpl ptr pa t s).2 ∧ List.Forall₂ (List.Forall₂ (Val tw ρ (cpl ptr pa t s).2.o)) (cpl ptr pa t s).1 (ev2 tv ρ t).2 := by
  have n : ∀ {s : Cs}, s.Ok tw ρ tv → Sx tw ρ tv s s ∧ List.Forall₂ (List.Forall₂ (Val tw ρ s.o)) [] [] := fun o => ⟨⟨o, fun _ _ => id⟩, .nil⟩
  induction t with
  | var | con => exact fun s o => ⟨mem_ok o (emit_ok o (φψ _)), n o⟩
  | add a b i j => exact fun s o => have x := (i s o).1; have y := (j _ x.1.1).1; ⟨mem_ok o (x.1.rs (y.1.rs (emit_ok y.1.1 ((φ_add ..).trans (congrArg₂ (· + ·) (y.1.2 _ _ x.2).2 y.2.2))))), n o⟩
  | div a b i j => exact fun s o => have x := (i s o).1; have y := (j _ x.1.1).1
      ⟨mem_ok o (x.1.rs (y.1.rs (emit_ok y.1.1 ((φ_mul ..).trans (congrArg₂ (· * ·) (y.1.2 _ _ x.2).2 ((φ_inv ..).trans (congrArg (invGo 127 · 1) y.2.2))))))), n o⟩
  | sc c a i => exact fun s o => have x := (i s o).1; ⟨mem_ok o (x.1.rs (emit_ok x.1.1 ((φ_mul ..).trans (congrArg₂ (· * ·) (φψ c) x.2.2)))), n o⟩
  | frob c a i => exact fun s o => have x := (i s o).1; ⟨mem_ok o (x.1.rs (emit_ok x.1.1 ((φ_sq ..).trans (congrArg (ReferenceVerifier.sq c) x.2.2)))), n o⟩
  | view M a i => exact fun s o => have x := (i s o).1; ⟨mem_ok o (x.1.rs (vie_ok x.1.1 x.2)), n o⟩
  | dot a i => exact fun s o => ⟨mem_ok o (i s o).1, n o⟩
  | tab k a i =>
    refine fun s o => ⟨mem_ok o ((i s o).2.1.rs (emit_ok (i s o).2.1.1 ((ht ..).trans (congrArg (tv k) ?_)))), n o⟩
    rw [List.map_map, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
    exact (i s o).2.2.imp fun _ _ h => by rw [Function.comp, List.map_map, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]; exact h.imp fun _ _ v => v.2
  | pair a b r i j k => exact fun s o => have x := (i s o).1; have y := (j _ x.1.1).1; have z := (k _ y.1.1).1
      ⟨x.1.rs (y.1.rs (z.1.rs (emit_ok z.1.1 ((φ_add ..).trans (congrArg₂ (· + ·) ((φ_mul ..).trans (congrArg₂ (· * ·) (z.1.2 _ _ (y.1.2 _ _ x.2)).2 (z.1.2 _ _ y.2).2)) z.2.2))))), n o⟩
  | ent a r i k =>
    refine fun s o => have x := (i s o).1; have z := (k _ x.1.1).2; ⟨emit_ok o φ0, ⟨z.1.1, fun _ _ v => z.1.2 _ _ (x.1.2 _ _ v)⟩, ?_⟩
    have := z.2; have u := z.1.2 _ _ x.2
    show List.Forall₂ _ ((_ :: (cpl ptr pa r _).1.headD []) :: (cpl ptr pa r _).1.tail) ((_ :: (ev2 tv ρ r).2.headD []) :: (ev2 tv ρ r).2.tail)
    generalize (cpl ptr pa r _).1 = A, (ev2 tv ρ r).2 = B at this ⊢
    cases this with | nil => exact .cons (.cons u .nil) .nil | cons a b => exact .cons (.cons u a) b
  | sep r k => exact fun s o => ⟨emit_ok o φ0, (k s o).2.1, .cons .nil (k s o).2.2⟩
theorem cps_ok : ∀ l (s : Cs) c, s.Ok tw ρ tv → test tw ρ (cps ptr pa l s c) = true → Holds tv ρ l ∧ ∀ x ∈ c, ∀ q, Val tw ρ s.o x.1 q → decide (q = 0) = x.2
  | [], s, c, _, h => ⟨⟨nofun, nofun⟩, fun x m q v => by have := List.all_eq_true.mp h x m; simp only [← φ_eq0, decide_eq_true_eq] at this; exact v.2 ▸ this⟩
  | .chk t :: l, s, c, o, h | .nz t :: l, s, c, o, h => by
    have x := (cp_ok (ptr := ptr) (pa := pa) ht t s o).1; obtain ⟨a, b⟩ := cps_ok l _ _ x.1.1 h
    have := b _ (.head _) _ x.2
    exact ⟨⟨fun u m => (List.mem_cons.1 m).elim (fun e => by cases e <;> simpa using this) (a.1 u), fun u m => (List.mem_cons.1 m).elim (fun e => by cases e <;> simpa using this) (a.2 u)⟩, fun y m q v => b y (.tail _ m) q (x.1.2 _ _ v)⟩
  | .snd .. :: l, s, c, o, h | .coin .. :: l, s, c, o, h | .com :: l, s, c, o, h | .stm .. :: l, s, c, o, h | .lag _ :: l, s, c, o, h | .opn .. :: l, s, c, o, h =>
    (cps_ok l s c o h).imp_left fun a => ⟨fun u m => a.1 u ((List.mem_cons.1 m).resolve_left nofun), fun u m => a.2 u ((List.mem_cons.1 m).resolve_left nofun)⟩
theorem test_ok {l} (h : test tw ρ (cps ptr pa l {} []) = true) : Holds tv ρ l := (cps_ok ht l _ _ ⟨fun _ _ e => by simp at e, fun _ _ e => by simp at e⟩ h).1
#print axioms test_ok
#print axioms W.φ_tw
end TowerProofs.GSeal.ImagePinning
