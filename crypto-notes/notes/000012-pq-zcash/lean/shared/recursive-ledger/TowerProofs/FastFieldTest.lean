import TowerProofs.OracleFieldKaratsuba
/-! The same test, faster: integer products, atoms of a program shared, half-rounds tabulated, tables computed in parallel tasks. -/
set_option maxRecDepth 20000
namespace TowerProofs.GSeal.ImagePinning
open Rows hiding Prog
open SlotProgramsModel W
deriving instance DecidableEq for W
local infixl:70 " ⊙ " => mulF
@[specialize] def fill (g : ℕ → W) (o c : ℕ) : Array W := c.fold (fun i _ a => a.push (g (o + i))) (.emptyWithCapacity c)
theorem fill_eq (g o c) : fill g o c = (Array.range c).map fun i => g (o + i) := by induction c <;> simp_all [fill, Nat.fold_succ, Array.range_succ]
/-- g on 0 .. n, in pieces of c -/
@[inline] def pt (c n : ℕ) (g : ℕ → W) : Array (Array W) := ((Array.range (n / c + 1)).map fun j => Task.spawn fun _ => fill g (c * j) c).map Task.get
/-- s + (h, l) times entry i -/
@[inline] def mc2 (h l : UInt64) (a : Array (Array W)) (c i : ℕ) (s : W) : W := if u : i / c < a.size then let b := a[i / c]; if v : i % c < b.size then mac h l b[i % c] s else s else s
theorem mc2_eq {c n g} (z : ∀ i, n ≤ i → g i = 0) (p : 0 < c) (h l i s) : mc2 h l (pt c n g) c i s = s + ⟨h, l⟩ * g i := by
  unfold mc2 pt; split
  · simp [Task.spawn, fill_eq, Nat.mod_lt _ p, mac_eq, Nat.div_add_mod]
  · next u => simp at u; rw [z i (Nat.lt_of_div_lt_div u).le]; exact φ_inj (by simp)
@[specialize] def smm (n : ℕ) (f : ℕ → W → W) : W := n.fold (fun i _ s => f i s) 0
theorem smm_eq (n) (g : ℕ → W) : (smm n fun i s => s + g i) = W.sm n g := rfl
inductive Fl | nil | cons (i : ℕ) (h l : UInt64) (t : Fl)
def Fl.l : Fl → List (ℕ × W) | nil => [] | cons i h u t => (i, ⟨h, u⟩) :: t.l
def Fl.sum (a : @& Array (Array W)) : @& Fl → W → W | nil, s => s | cons i h u t, s => t.sum a (mc2 h u a 4096 i s)
structure AW where
  ks : Array ℕ
  am : Array (ℕ × ℕ)
  fm : Array Fl
/-- advice, tested by AW.ok -/
def aw (u : PW) : AW := Id.run do
  let ks := u.k.keysArray; let ki : Std.HashMap ℕ ℕ := .ofList ks.toList.zipIdx; let mut m : Std.HashMap (ℕ × ℕ) ℕ := {}; let mut am := #[]
  for l in u.fm do for t in l do if !m.contains (t.1, t.2.1) then m := m.insert (t.1, t.2.1) am.size; am := am.push (t.1, ki.getD t.2.1 0)
  return ⟨ks, am, u.fm.map (·.foldr (fun t => .cons (m.getD (t.1, t.2.1) 0) t.2.2.h t.2.2.l) .nil)⟩
def AW.ok (a : AW) (u : PW) : Bool := u.fm.map (·.map some) = a.fm.map (·.l.map fun e => a.am[e.1]?.bind fun y => a.ks[y.2]?.map (y.1, ·, e.2))
@[inline] def xb (b : Array (Array W)) (i y : ℕ) : W := (b.getD i #[]).getD y 0
def two (b : @& Array (Array W)) (j i : ℕ) : W := xb b (j + 1) (i / 64) ⊙ xb b j (i % 64)
def tPF (u : PW) (a : AW) (b : Array (Array W)) : W :=
  let ai := fill (two b 3) 0 4096; let ao := fill (two b 6) 0 32768; let x0 := b.getD 0 #[]
  let iv := pt 64 a.ks.size fun q => if h : q < a.ks.size then let j := a.ks[q]; if 52 ≤ j % 4096 then two b 3 (j % 4096 - 52) else let r := u.vw.getD (j / 4096) #[]
    smm 128 fun c s => let y := r.getD c 0; let p := ppos (j % 4096) c; if h : p < ai.size then mac y.h y.l ai[p] s else mac y.h y.l (two b 3 p) s else 0
  let av := pt 4096 a.am.size fun i => if h : i < a.am.size then let y := a.am[i]; if h : y.1 < ao.size then mc2 ao[y.1].h ao[y.1].l iv 64 y.2 0 else let z := two b 6 y.1; mc2 z.h z.l iv 64 y.2 0 else 0
  let fv := pt 4096 a.fm.size fun i => if h : i < a.fm.size then a.fm[i].sum av 0 else 0
  W.sm 4 fun k => let s := [u.P.sa, u.P.sb, u.P.sc, u.P.sx].getD k #[]; let n := (s.size + 63) / 64
    let bv := pt 128 n fun h => if h < n then two b 1 h ⊙ smm 64 fun i t => if v : i < x0.size then mc2 x0[i].h x0[i].l fv 4096 (s.getD (64 * h + i) 0) t else t else 0
    xb b 5 k ⊙ smm n fun h t => mc2 0 1 bv 128 h t
theorem sm_congr {n} {f g : ℕ → W} (h : ∀ i < n, f i = g i) : W.sm n f = W.sm n g := by
  induction n with | zero => rfl | succ n ih => have := ih fun i u => h i (by omega); simp_all [W.sm, Nat.fold_succ]
attribute [local irreducible] W.mul pt in
theorem tPF_eq {u a} (h : AW.ok a u = true) (b) : tPF u a b = tP u (xb b) := by
  have z : ∀ y : W, 0 + y = y := fun y => φ_inj (by simp)
  have o : ∀ y : W, (⟨0, 1⟩ : W) * y = y := fun y => φ_inj (by rw [φ_mul, show W.φ ⟨0, 1⟩ = 1 by decide, one_mul])
  unfold tPF tP; extract_lets ai ao x0 iv av fv _ _ _ _ inn m f
  have e1 : ∀ q h l s, mc2 h l iv 64 q s = s + ⟨h, l⟩ * a.ks[q]?.elim 0 inn := fun q h l s => by
    rw [mc2_eq (fun i v => dif_neg (by omega)) (by omega)]; congr 2; split <;> simp +zetaDelta [*, two, mulF_eq, mac_eq, fill_eq, smm_eq]
  have e2 : ∀ i h l s, mc2 h l av 4096 i s = s + ⟨h, l⟩ * a.am[i]?.elim 0 fun y => two b 6 y.1 * a.ks[y.2]?.elim 0 inn := fun i h l s => by
    rw [mc2_eq (fun i v => dif_neg (by omega)) (by omega)]; congr 2; split <;> simp [*, ao, fill_eq]
  have e3 : ∀ (t : Fl) (l : List (ℕ × ℕ × W)) s, l.map some = t.l.map (fun e => a.am[e.1]?.bind fun y => a.ks[y.2]?.map (y.1, ·, e.2)) → t.sum av s = l.foldl (fun s t => s + t.2.2 * (two b 6 t.1 * inn t.2.1)) s := fun t => by
    induction t with
    | nil => rintro (_ | _) _ ⟨⟩; rfl
    | cons i h v t ih =>
      rintro (_ | ⟨y, l⟩) s c; cases c
      obtain ⟨c, d⟩ := List.cons.inj c; obtain ⟨p, c1, c⟩ := Option.bind_eq_some_iff.1 c.symm; obtain ⟨q, c2, rfl⟩ := Option.map_eq_some_iff.1 c
      rw [Fl.sum, ih l _ d, e2, c1, Option.elim_some, c2]; rfl
  have e4 : ∀ i h l s, mc2 h l fv 4096 i s = s + ⟨h, l⟩ * f.getD i 0 := fun i _ _ s => by
    have c := congrArg (·[i]?) (of_decide_eq_true h); simp only [Array.getElem?_map] at c
    rw [mc2_eq (fun i v => dif_neg (by omega)) (by omega), Array.getD_eq_getD_getElem?, Array.getElem?_map]; congr 2; split
    · next v =>
      rw [Array.getElem?_eq_getElem v] at c; obtain ⟨l, c1, c⟩ := Option.map_eq_some_iff.1 c
      rw [c1, e3 _ l _ c]; refine congrArg (List.foldl · _ _) (funext₂ fun s t => ?_)
      rw [W.rd_eq, Std.HashMap.getElem?_map, two, mulF_eq]; cases u.k[t.2.1]? <;> rfl
    · next v => rw [Array.getElem?_eq_none (Nat.le_of_not_lt v)] at c; rw [Option.map_eq_none_iff.1 c]; rfl
  refine sm_congr fun k _ => (mulF_eq ..).trans (congrArg _ ?_)
  rw [funext₂ fun h t => mc2_eq (fun i v => if_neg (by omega)) (by omega) 0 1 h t, smm_eq]
  refine sm_congr fun h v => ?_
  rw [o, if_pos v, mulF_eq, two, mulF_eq, ← smm_eq]; congr 2; funext i t; split
  · next c => rw [e4, show xb b 0 i = x0[i] from dif_pos c]
  · next c => rw [show xb b 0 i = 0 from dif_neg c]; exact φ_inj (by simp)
def halfF (h : ℕ) (s : Rows.St W) (u : ℕ → Pl W) (m₀ m₁ : Pl W) : Half W :=
  let m₀ := tabA m₀; let m₁ := tabA m₁; let sb' := tabA s.b; let a0 := tabA (pa (pa s.a (look sb')) (u 0)); let a1 := tabA (pa (pa (look a0) (look m₀)) (u 1)); let d1 := tabA (rot (pa s.d (look a1)) 4 0); let c1 := tabA (pa (pa s.c (look d1)) (u 2))
  let b1 := tabA (rot (pa (look sb') (look c1)) 3 0); let a2 := tabA (pa (pa (look a1) (look b1)) (u 3)); let a3 := tabA (pa (pa (look a2) (look m₁)) (u 4)); let d2 := tabA (rot (pa (look d1) (look a3)) 2 0); let c2 := tabA (pa (pa (look c1) (look d2)) (u 5))
  let p := [s.a, look a0, s.c, look a1, look a2, look c1]; let r := [look sb', look m₀, look d1, look b1, look m₁, look d2]
  ⟨fun j => p.getD j p0, fun j => r.getD j p0, pa (look b1) (look c2), ⟨look a3, u 6, rot (look c2) 0 2, rot (look d2) 0 (0 - sb h)⟩⟩
def hs (w : ℕ → Pl W) (l : ℕ) (cc cd : Pl W) (u : ℕ → Pl W) : ℕ → Array (Half W) × Rows.St W
  | 0 => (#[], st w l cc cd u 0)
  | h + 1 => let y := hs w l cc cd u h; let z := halfF h y.2 (fun j => u (8 * h + j)) (msg w l h 0) (msg w l h 1); (y.1.push z, z.next)
theorem hs_eq (w l cc cd u) : ∀ h, hs w l cc cd u h = ((Array.range h).map (Rows.hf w l cc cd u), st w l cc cd u h)
  | 0 => by simp [hs]
  | h + 1 => by rw [hs, hs_eq w l cc cd u h, show halfF = Rows.half by funext; simp only [halfF, look_tab]; rfl, Array.range_succ, Array.append_singleton, Array.map_push]; rfl
def tNF (t : ℕ) (x : ℕ → ℕ → W) : W := x 1 0 ⊙ x 6 0 ⊙ x 7 0 ⊙ W.sm 2 fun n =>
  let a := (Array.range 128).map fun g => (Array.range 32).map fun z => x 4 g ⊙ x 3 (32 * n + z); let v : ℕ → Pl W := fun g => look (a.getD g #[])
  let l := if t < 4 then t else if t < 7 then t - 3 else t - 7
  let w := if t < 4 then v else fun _ => p0; let u := if t = 0 then wire0 w else if 4 ≤ t ∧ t < 7 then v else fun _ => p0
  let c := fun i => (Array.range 32).map fun z => if t < 7 then 0 else x 4 (64 * i + 32 * n + z) ⊙ x 3 0; let cc := c 0; let cd := c 1
  let y := hs w l (look cc) (look cd) u 14; let s := y.2; let H := fun h => y.1.getD h ⟨w, w, p0, s⟩
  W.sm 128 fun g => x 2 g ⊙ W.sm 32 fun z => let k := Fin.ofNat 8 (z / 4); let j := Fin.ofNat 4 z
    x 0 (32 * n + z) ⊙ (x 5 0 ⊙ hC w l u H s g k j + x 5 1 ⊙ hA l u H g k j + x 5 2 ⊙ hB u H g k j + if g / 4 = 28 ∧ 4 ≤ t then x 5 3 ⊙ u g k j else 0)
def twF (u : PW) (a : AW) (i : ℕ) (v : List (List W)) : W := let b := (v.map List.toArray).toArray; if i < 11 then tNF i (xb b) else tPF u a b
theorem twF_eq {u a} (h : AW.ok a u = true) : twF u a = W.tw fun _ => u := by funext i v; simp only [twF, W.tw, tPF_eq h, tNF, tN, hs_eq, mulF_eq]; rfl
/-- advice: the operations that feed a table -/
def feeds (o : Array Op) : Array Bool := o.zipIdx.foldr (fun x m => (match x.1 with
  | .tab _ f => f.flatten | .add a b | .div a b => if m[x.2]! then [a, b] else [] | .mac a b c => if m[x.2]! then [a, b, c] else [] | .sc _ a | .frob _ a | .view _ a => if m[x.2]! then [a] else [] | _ => []).foldl (·.set! · true) m) (o.map fun _ => false)
/-- advice: these operations and the tables alone, renumbered -/
def sub (o : Array Op) : Array Op := let m := feeds o; (o.zipIdx.foldl (fun (s : Array Op × Array ℕ) x => let r := (s.2.getD · 0); let y : Op := match x.1 with
  | .tab t f => .tab t (f.map (List.map r)) | .add a b => .add (r a) (r b) | .div a b => .div (r a) (r b) | .mac a b c => .mac (r a) (r b) (r c) | .sc c a => .sc c (r a) | .frob c a => .frob c (r a) | .view c a => .view c (r a) | y => y
  match s with | (u, v) => let n := u.size; (if m[x.2]! || y matches .tab .. then u.push y else u, v.push n)) (#[], #[])).1
variable (tw : ℕ → List (List W) → W) (nd : Array Op) (ρ : ℕ → Q)
def sqF : ℕ → W → W | 0, x => x | j + 1, x => sqF j (x ⊙ x)
def invF : ℕ → W → W → W | 0, _, r => r | n + 1, a, r => let s := a ⊙ a; invF n s (r ⊙ s)
def evF (v : @& Array W) : @& Op → W
  | .mac a b c => let x := v.getD a 0; let y := v.getD c 0; mac x.h x.l (v.getD b 0) ⟨y.h, y.l⟩ | .sc c a => c ⊙ v.getD a 0 | .frob j a => sqF j (v.getD a 0) | .div a b => v.getD a 0 ⊙ invF 127 (v.getD b 0) ⟨0, 1⟩ | x => x.ev tw ρ v
theorem evF_eq (v x) : evF tw ρ v x = x.ev tw ρ v := by
  have : ∀ j x, sqF j x = W.sq j x := fun j => by induction j <;> simp [sqF, W.sq, mulF_eq, *]
  have i : ∀ j x r, invF j x r = W.inv j x r := fun j => by induction j <;> simp [invF, W.inv, mulF_eq, *]
  cases x; case div => rw [evF, i, mulF_eq, Op.ev]
  all_goals first | exact (mac_eq ..).trans (φ_inj (by simp [Op.ev, add_comm])) | exact mulF_eq .. | exact this .. | rfl
/-- a guess of the arguments of all tables -/
def args (o : Array Op) : List (ℕ × List (List W)) := (o.foldl (fun (s : Array W × List _) x => match s, x with
  | (v, c), .tab t f => let y := f.map (List.map (v.getD · 0)); (v.push 0, (t, y) :: c)
  | (v, c), x => (v.push (evF tw ρ v x), c)) (#[], [])).2
def twC (c : List ((ℕ × List (List W)) × Task W)) (t : ℕ) (f : List (List W)) : W := match c.find? (·.1 = (t, f)) with | some e => e.2.get | none => tw t f
def testP (p : Array Op × List (ℕ × Bool)) : Bool := let c := (args tw ρ nd).map fun e => (e, Task.spawn fun _ => tw e.1 e.2)
  let tc := twC tw c; let v : Array W := p.1.foldl (fun v x => v.push (evF tc ρ v x)) (Array.emptyWithCapacity p.1.size); p.2.all fun c => let y := v.getD c.1 0; decide (y.h = 0 ∧ y.l = 0) = c.2
theorem testP_eq (p) : testP tw nd ρ p = test tw ρ p := by
  simp only [testP, evF_eq]; refine congrArg (test · ρ p) (funext₂ fun t f => ?_)
  unfold twC; split; swap; rfl
  next e h => obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h); have := List.find?_some h; cases of_decide_eq_true this; rfl
/-- a, nd = advice; o = a.ok u, computed once -/
def testF (u : PW) (a : AW) (o : Bool) (p : Array Op × List (ℕ × Bool)) : Bool := if o then testP (twF u a) nd ρ p else test (W.tw fun _ => u) ρ p
theorem testF_eq (u a p) : testF nd ρ u a (a.ok u) p = test (W.tw fun _ => u) ρ p := by unfold testF; split; rw [testP_eq, twF_eq ‹_›]; rfl
#print axioms testF_eq
end TowerProofs.GSeal.ImagePinning
