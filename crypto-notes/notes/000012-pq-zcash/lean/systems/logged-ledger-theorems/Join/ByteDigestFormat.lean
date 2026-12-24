import Join.DigestFormat
import Join.KitSystem
import Join.CallFraming
/-! The digest format on byte strings, for all types. An input of h is a domain byte and a string. Leaves and
approvals (domain 31, framed calls): c_1 on key|nx, ports, rt; rt on pc|tops; c_i on c_(i-1) and the call ms; sheaf calls.
Nodes: columns 17, their tree 18, messages 1..i 19, shared trees 20. Data of another width than its type's, which Check
refuses, are sent to the unused domain 0, so that all maps are total. Any h, any zero fills. -/
open Classical
set_option linter.unusedSimpArgs false
namespace LoggedLedger.Frame
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car
theorem le_mod : ∀ {k a b}, le k a = le k b → a % 256 ^ k = b % 256 ^ k
  | 0, _, _, _ => by omega
  | k + 1, a, b, e => by
    obtain ⟨e1, e2⟩ := List.cons.inj e
    have : a % 256 = b % 256 := congrArg Fin.val e1
    rw [pow_succ', Nat.mod_mul, Nat.mod_mul, this, le_mod e2]
abbrev Nu := Fin (2 ^ 32)
/-- Under one tag and base number, equal widths and strings give equal fields and addends. -/
theorem same {fill t i a a'} {L L' : List Str} (h : a < 2 ^ 56) (h' : a' < 2 ^ 56) (w : L.map List.length = L'.map List.length)
    (e : Fr.str fill ⟨t, i + a, L⟩ = Fr.str fill ⟨t, i + a', L'⟩) : L = L' ∧ a = a' := by
  obtain ⟨x, b⟩ := List.append_inj' e (by simp)
  have := le_mod b
  exact ⟨(pre_inj w x).1, by dsimp only at this; omega⟩
noncomputable def tot (ok : Prop) (x : Byte × Str) (junk : Str) : Byte × Str := if ok then x else (0, junk)
theorem tot_eq {ok ok' x x' j j'} (h : x.1 ≠ 0) (h' : x'.1 ≠ 0) (e : tot ok x j = tot ok' x' j') :
    (ok ∧ ok' ∧ x.2 = x'.2) ∨ j = j' := by
  unfold tot at e
  split_ifs at e with a b b
  exacts [.inl ⟨a, b, congrArg _ e⟩, absurd (congrArg _ e) h, absurd (congrArg _ e).symm h', .inr (Prod.mk.inj e).2]
theorem nu_app {ν ν' : Nu} {s s' : Str} (e : le 4 ν ++ s = le 4 ν' ++ s') : s = s' ∧ ν = ν' :=
  have := List.append_inj e (by simp)
  ⟨this.2, Fin.ext (le_inj ν.2 ν'.2 this.1)⟩

/-- How the carriers read as bytes; lengths, depth and place by type. Key is (key|nx, g, nonce). -/
structure Wire (C : Car) where
  Kd : Type
  [fin : Fintype Kd]
  cls : C.Ty → Kd
  width : Kd → ℕ
  node : C.Ty → Bool
  fill : ℕ → ℕ
  /-- nodes: zeros after message i + 1, constant bytes before message i + 2, zeros after a column -/
  gap : C.Ty → ℕ → ℕ
  mid : C.Ty → ℕ → Str
  cgap : C.Ty → ℕ
  emb : Byte × Str ↪ C.Str
  wb : C.Hash ↪ Wd 64
  sa : C.Salt ↪ Wd 32
  sy : C.Sym ↪ Str
  pt : C.Port ↪ Str × Str × Option C.Sl
  rt : C.Root ↪ (Str × Fin 16 × Nu) × Str × ℕ × List (C.Hash × Nu)
  msg : C.Msg ↪ (Str × Nu) × ℕ × List (C.Hash × Nu)
  dg : C.Dig ≃ Str × ℕ × ℕ
  (lO lI lC lS dep : C.Ty → ℕ)
  lM : C.Ty → ℕ → ℕ
  plc : C.Ty → Option C.Sl → ℕ
  /-- what the header fixes: nx (or m), and the g of an approval (else 0) -/
  nx : C.Hd → Wd 32
  g : C.Ty → C.Hd → Fin 16
namespace Wire
section
variable {C : Car} (Y : Wire C) (h : C.Str → C.Hash) (id : C.Ty)
def fr (t i : ℕ) (L : List Str) : Byte × Str := (31, Fr.str Y.fill ⟨t, i, L⟩)
def hb (s : C.Str) : Str := (Y.wb (h s)).1
def rtc (x : Str × Str) : C.Str := Y.emb (Y.fr 31 (5 * 2 ^ 40 + 0) [x.1, x.2])
/-- Rounds count from 0: the message after round i is message i + 2. -/
def msc (i : ℕ) (x : Str) : C.Str := Y.emb (Y.fr 31 (6 * 2 ^ 40 + (i + 2) + 0) [x])
def R (x : Str × Str) : Str := bif Y.node id then x.1 ++ x.2 else Y.hb h (Y.rtc x)
def Mh (i : ℕ) (x : Str × Nu) : Str × Nu := (bif Y.node id then x.1 else Y.hb h (Y.msc i x.1), x.2)
def s0 (x : (Str × Fin 16 × Nu) × Str × Str) : Byte × Str := bif Y.node id then (19, x.2.1 ++ x.2.2 ++ zero (Y.gap id 0))
  else Y.fr 30 (2 ^ 32 + (x.1.2.2 + 2 ^ 36 * x.1.2.1)) [x.1.1, x.2.1, x.2.2]
/-- The input of round i + 1 from the input c of round i. -/
noncomputable def s1 (i : ℕ) (c : Byte × Str) (m : Str × Nu) : Byte × Str :=
  tot (bif Y.node id then m.1.length = Y.lM id i ∧ m.2 = 0 else m.1.length = 64) (bif Y.node id then
    (19, c.2 ++ Y.mid id i ++ m.1 ++ zero (Y.gap id (i + 1))) else Y.fr 30 ((i + 2) * 2 ^ 32 + m.2) [Y.hb h (Y.emb c), m.1]) (le 4 m.2 ++ m.1)
noncomputable def inp : C.T → Byte × Str
  | .first y r => Y.s0 id ((Y.rt r).1, (Y.pt y).1, Y.R h id ((Y.pt y).2.1, (Y.rt r).2.1))
  | .next τ m => Y.s1 h id (round τ) (inp τ) (Y.Mh h id (round τ) (Y.msg m).1)
noncomputable def nd (i k : ℕ) (z : (C.Hash × C.Hash) × Nu) : C.Str := Y.emb (bif Y.node id then
  tot (z.2 = 0) (20, (Y.wb z.1.1).1 ++ (Y.wb z.1.2).1) (le 4 z.2 ++ ((Y.wb z.1.1).1 ++ (Y.wb z.1.2).1)) else
  Y.fr 31 (7 * 2 ^ 40 + (i + 1) * 2 ^ 34 + (k + 1) * 2 ^ 32 + z.2) [(Y.wb z.1.1).1, (Y.wb z.1.2).1])
def place : C.T → ℕ × List (C.Hash × Nu)
  | .first _ r => (Y.rt r).2.2
  | .next _ m => (Y.msg m).2
/-- The digest: the cut root; a node shows depth and place. -/
noncomputable def D (τ : C.T) : C.Dig := Y.dg.symm ((Y.hb h (top h (Y.nd id (round τ)) 0 (Y.emb (Y.inp h id τ)) (Y.place τ).1
  (Y.place τ).2)).take (Y.width (Y.cls id)), bif Y.node id then ((Y.place τ).2.length, (Y.place τ).1) else 0)
def dig (c : Option C.Sl) (d : C.Dig) : Str × ℕ × ℕ :=
  ((Y.dg d).1, (bif Y.node id then 0 else (Y.dep id, Y.plc id c)) + (Y.dg d).2)
theorem dig_inj (c) : Function.Injective (Y.dig id c) := fun _ _ e =>
  Y.dg.injective (Prod.ext (Prod.mk.inj e).1 (add_left_cancel (Prod.mk.inj e).2))
noncomputable def encLeaf (z : C.Salt × C.Sym) : C.Str := Y.emb (tot ((Y.sy z.2).length = Y.lS id ∧ (Y.node id → (Y.sa z.1).1 = zero 32))
  (bif Y.node id then (17, Y.sy z.2 ++ zero (Y.cgap id)) else Y.fr 28 (0 + 0) [(Y.sa z.1).1, Y.sy z.2]) ((Y.sa z.1).1 ++ Y.sy z.2))
def encNode (k : ℕ) (z : C.Hash × C.Hash) : C.Str := Y.emb (bif Y.node id then (18, (Y.wb z.1).1 ++ (Y.wb z.2).1)
  else Y.fr 29 (k + 1 + 0) [(Y.wb z.1).1, (Y.wb z.2).1])
theorem two {z z' : C.Hash × C.Hash} (e : (Y.wb z.1).1 ++ (Y.wb z.2).1 = (Y.wb z'.1).1 ++ (Y.wb z'.2).1) : z = z' := by
  simpa [Subtype.val_inj, Prod.ext_iff] using List.append_inj e (by simp)
theorem leaf_inj : Function.Injective (Y.encLeaf id) := fun z z' e => by
  have k : (Y.sa z.1).1 = (Y.sa z'.1).1 ∧ Y.sy z.2 = Y.sy z'.2 := by
    refine (tot_eq ?_ ?_ (Y.emb.injective e)).elim (fun ⟨a, b, x⟩ => ?_) fun x => List.append_inj x (by simp)
    iterate 2 cases Y.node id <;> simp [fr]
    cases n : Y.node id <;> simp only [n, Bool.cond_true, Bool.cond_false, fr] at x
    · simpa using (same (by omega) (by omega) (by simp [a.1, b.1]) x).1
    · exact ⟨(a.2 n).trans (b.2 n).symm, List.append_cancel_right x⟩
  exact Prod.ext (Y.sa.injective (Subtype.ext k.1)) (Y.sy.injective k.2)
theorem node_inj (k) : Function.Injective (Y.encNode id k) := fun z z' e => by
  have x := congrArg (·.2) (Y.emb.injective e)
  cases n : Y.node id <;> simp only [n, Bool.cond_true, Bool.cond_false, fr] at x
  · simpa [Subtype.val_inj, Prod.ext_iff] using (same (by omega) (by omega) (by simp) x).1
  · exact Y.two x
def f0 (x : (Str × Fin 16 × Nu) × Str × Str) : Prop :=
  x.2.1.length = Y.lO id ∧ bif Y.node id then x.1 = ([], 0, 0) else x.1.1.length = 64 ∧ x.2.2.length = 64
def At (c : Option C.Sl) (p : ℕ × List (C.Hash × Nu)) : Prop := Y.node id = false → p.2.length = Y.dep id ∧ p.1 = Y.plc id c
/-- The tests of Check on lengths, group, depth, place, nx and g. Nonce fields of leaves stay free (R.fmt may pin them). -/
def Shape (hd : C.Hd) (c : Option C.Sl) : C.T → Prop
  | .first y r => (Y.pt y).2.2 = c ∧ (Y.pt y).1.length = Y.lO id ∧ (Y.pt y).2.1.length = Y.lI id ∧ (Y.rt r).2.1.length = Y.lC id ∧
      Y.At id c (Y.rt r).2.2 ∧ bif Y.node id then (Y.rt r).1 = ([], 0, 0) else
        (Y.rt r).1.1.length = 64 ∧ (Y.rt r).1.1.drop 32 = (Y.nx hd).1 ∧ (Y.rt r).1.2.1 = Y.g id hd
  | .next τ m => Shape hd c τ ∧ (Y.msg m).1.1.length = Y.lM id (round τ) ∧ Y.At id c (Y.msg m).2 ∧
      bif Y.node id then (Y.msg m).1.2 = 0 else (Y.msg m).1.1.take 32 = (Y.nx hd).1
end

variable {S : Sys} (Y : Wire S.toCar)
noncomputable def fmt : Fmt S where
  Cut := Str
  Kd := Y.Kd
  Out := Str
  Inn := Str
  Key := Str × Fin 16 × Nu
  Core := Str
  Rw := Str
  Text := Str × Nu
  Mw := Str × Nu
  Nu := Nu
  fin := Y.fin
  cls := Y.cls
  cut k x := (Y.wb x).1.take (Y.width k)
  nd := Y.nd
  nd_inj id _ _ z z' e := by
    have x := Y.emb.injective e
    cases n : Y.node id <;> simp only [n, Bool.cond_true, Bool.cond_false] at x
    · simpa [Subtype.val_inj, Prod.ext_iff, Fin.val_inj] using same (by omega) (by omega) (by simp) (Prod.mk.inj x).2
    · exact (tot_eq (by simp) (by simp) x).elim (fun ⟨a, b, x⟩ => Prod.ext (Y.two x) (a.trans b.symm))
        fun x => Prod.ext (Y.two (nu_app x).1) (nu_app x).2
  pt := Y.pt
  pt_inj := Y.pt.injective
  rt := Y.rt
  rt_inj := Y.rt.injective
  msg := Y.msg
  msg_inj := Y.msg.injective
  f0 := Y.f0
  fR id x := x.1.length = Y.lI id ∧ x.2.length = Y.lC id
  fM id i x := x.1.length = Y.lM id i
  R := Y.R S.h
  Rc id x := bif Y.node id then [] else [Y.rtc x]
  R_bd id a a' p p' e nc := by
    cases n : Y.node id <;> simp only [R, hb, n, Bool.cond_true, Bool.cond_false] at e nc
    · have x : Y.rtc a = Y.rtc a' := nc _ (by simp) _ (by simp) (congrArg _ e)
      simpa [Prod.ext_iff] using (same (by omega) (by omega) (by simp [p.1, p.2, p'.1, p'.2]) (Prod.mk.inj (Y.emb.injective x)).2).1
    · exact Prod.ext_iff.2 (List.append_inj e (p.1.trans p'.1.symm))
  Mh := Y.Mh S.h
  Mc id i x := bif Y.node id then [] else [Y.msc i x.1]
  M_bd id i a a' p p' e nc := by
    refine Prod.ext ?_ (Prod.mk.inj e).2
    replace e := (Prod.mk.inj e).1
    cases n : Y.node id <;> simp only [hb, n, Bool.cond_true, Bool.cond_false] at e nc
    · have x : Y.msc i a.1 = Y.msc i a'.1 := nc _ (by simp) _ (by simp) (congrArg _ e)
      exact (List.cons.inj (same (by omega) (by omega) (by exact congrArg (· :: []) (p.trans p'.symm))
        (Prod.mk.inj (Y.emb.injective x)).2).1).1
    · exact e
  e0 id _ x := Y.emb (Y.s0 id x)
  e0_inj id _ x x' p p' e := by
    have e := congrArg (·.2) (Y.emb.injective e)
    cases n : Y.node id <;> simp only [f0, s0, fr, n, Bool.cond_true, Bool.cond_false] at e p p'
    · have := same (by omega) (by omega) (by simp [p, p']) e
      simp only [List.cons.injEq, and_true] at this
      exact Prod.ext (Prod.ext this.1.1 (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))) (Prod.ext this.1.2.1 this.1.2.2)
    · exact Prod.ext (p.2.trans p'.2.symm) (Prod.ext_iff.2 (List.append_inj (List.append_cancel_right e) (p.1.trans p'.1.symm)))
  e1 id τ m := Y.emb (Y.s1 S.h id (round τ) (Y.inp S.h id τ) m)
  e1_inj id τ τ' m m' r e := by
    rw [r] at e
    refine (tot_eq ?_ ?_ (Y.emb.injective e)).elim (fun ⟨a, b, x⟩ => ?_) fun x => Prod.ext_iff.2 (nu_app x)
    iterate 2 cases Y.node id <;> simp [fr]
    cases n : Y.node id <;> simp only [n, Bool.cond_true, Bool.cond_false, fr] at x a b
    · have := same (by omega) (by omega) (by simp [a, b, hb]) x
      exact Prod.ext (List.cons.inj (List.cons.inj this.1).2).1 (Fin.ext this.2)
    · exact Prod.ext (List.append_inj' (List.append_cancel_right x) (a.1.trans b.1.symm)).2 (a.2.trans b.2.symm)
  dig := Y.dig
variable (hD : ∀ id τ, S.D id (round τ) τ = Y.D S.h id τ)
include hD
theorem at_eq {id c} (τ : S.T) (a : Y.At id c (Y.place τ)) :
    Y.dig id c (S.D id (round τ) τ) = Y.fmt.at' id (round τ) (Y.emb (Y.inp S.h id τ)) (Y.place τ) := by
  rw [hD, dig, D, Y.dg.apply_symm_apply]
  refine Prod.ext rfl ?_
  cases n : Y.node id
  · exact (add_zero _).trans (Prod.ext (a n).1.symm (a n).2.symm)
  · exact zero_add _
/-- Shape gives fit; this is World.fit for a device whose port and root have the shape. -/
theorem fit {id hd c} : ∀ τ, Y.Shape id hd c τ → Y.fmt.fit id c τ
  | .first y r, ⟨a1, a2, a3, a4, a5, a6⟩ => ⟨⟨a1, ⟨a2, by
      show bif Y.node id then (Y.rt r).1 = _ else (Y.rt r).1.1.length = 64 ∧ (Y.R S.h id _).length = 64
      cases n : Y.node id <;> simp only [n, Bool.cond_true, Bool.cond_false, R, hb] at a6 ⊢
      exacts [⟨a6.1, wd_len _⟩, a6]⟩, Y.at_eq hD (.first y r) a5⟩, a3, a4⟩
  | .next τ m, ⟨_, a2, a3, _⟩ => ⟨a2, Y.at_eq hD (.next τ m) a3⟩
/-- If V tests the shape, Check tests the format. -/
theorem is (hV : ∀ p nv ρ, S.V p nv ρ → Y.Shape p.id p.hd (if S.leaf p.id then some (S.pick p.id nv) else none) p.τ) :
    Y.fmt.Is := fun r b c _ hi => Y.fit hD (hd := r.hd) _
  (Nat.decreasingInduction (motive := fun i _ => Y.Shape r.id r.hd (grp r) (b.τ i)) (fun _ _ s => s.1) (hV _ _ _ c.2.2) hi)
end Wire

variable {C : Car} (R : Kit C) (Y : Wire C)
/-- A kit with these digests, encodings and tests. -/
noncomputable abbrev framed : Kit C :=
  { R with D := fun id _ => Y.D R.h id, encLeaf := Y.encLeaf, encNode := Y.encNode, fmt := fun id hd τ l cl nv ρ =>
      Y.Shape id hd (if R.leaf id then some (R.pick id nv) else none) τ ∧ R.fmt id hd τ l cl nv ρ }
theorem framed_is : (Wire.fmt (S := (framed R Y).sys) Y).Is := Wire.is (S := (framed R Y).sys) Y (fun _ _ => rfl) fun _ _ _ v => v.1.1
theorem framed_inj : (∀ id, Function.Injective ((framed R Y).encLeaf id)) ∧ ∀ id k, Function.Injective ((framed R Y).encNode id k) :=
  ⟨Y.leaf_inj, Y.node_inj⟩
/-- Carriers that are bytes. -/
abbrev bytes (C : Car) : Car :=
  { C with
    Port := Str × Str × Option C.Sl, Msg := (Str × Nu) × ℕ × List (Wd 64 × Nu), Sym := Str, Salt := Wd 32, Str := Byte × Str,
    Hash := Wd 64, Root := (Str × Fin 16 × Nu) × Str × ℕ × List (Wd 64 × Nu), Dig := Str × ℕ × ℕ,
    inhSym := inferInstance, inhPort := inferInstance }
/-- Leaves and approvals cut at 60 bytes, nodes uncut. -/
def Wire.std (C : Car) (node : C.Ty → Bool) (fill : ℕ → ℕ) (gap lM : C.Ty → ℕ → ℕ) (mid : C.Ty → ℕ → Str)
    (cgap lO lI lC lS dep : C.Ty → ℕ) (plc : C.Ty → Option C.Sl → ℕ) (nx : C.Hd → Wd 32)
    (g : C.Ty → C.Hd → Fin 16) : Wire (bytes C) :=
  ⟨Bool, node, fun k => bif k then 64 else 60, node, fill, gap, mid, cgap, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _,
    .refl _, lO, lI, lC, lS, dep, lM, plc, nx, g⟩
end LoggedLedger.Frame
