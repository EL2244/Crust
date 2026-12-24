import CellCircuit.RealBlake3World
import SealedCellLedger.MaskBinding
/-! The native ledger: consensus rules with a free evidence predicate on items. With cell witnesses for all items it is the witness-level ledger, or two strings collide under the real keyed BLAKE3. -/
namespace SealedCell
open TowerField Leaf
variable (E : Env) (P : Par) (hd : List K) (Q : Qy → Prop) (Ev : Dg → Prop)
/-- the item of a fact -/
def itemQ (e : Dg) : Qy := ("agg", aggM hd e)
/-- Tx.OK with its rule on cell items read natively: the item of each cell has evidence. Q = the strings that were hashed. -/
structure Tx.Nat (x : Ctx) (tx : Tx) : Prop where
  c1 : tx.cells ≠ [] ∧ tx.cells.length ≤ 32 ∧ tx.pub.natAbs < 2 ^ 51 ∧ 4 * tx.phi P x < 2 ^ 51
  c2 : tx.h % 8 = 0 ∧ (∀ k, P.del k ≤ tx.h) ∧ tx.h + 11 ≤ x.length ∧ x.length ≤ tx.h + 64
  c3 : ∀ d ∈ tx.ds P x, Q (itemQ hd (ev E d.Q)) ∧ Ev (ev E (itemQ hd (ev E d.Q)))
  tok : tx.j ≠ 0 → ∀ c ∈ tx.cells.head?, c.lk = ev E (tx.tokQ E P x)
  q : All Q (tx.Q E P x)
/-- Reach, with Tx.Nat in place of Tx.OK -/
inductive Led0 : Led → Prop
  | init : Led0 {}
  | tx {s} (tx : Tx) : Led0 s → tx.Nat E P hd Q Ev s.ctx → (nfs tx.cells).Nodup → (∀ y ∈ nfs tx.cells, y ∉ s.filed) →
      Led0 { s with
        leaves := s.leaves ++ (outQ (tx.rung P s.ctx) (cms tx.cells)).map (ev E), filed := s.filed ++ nfs tx.cells,
        pool := s.pool - (tx.out P s.ctx + tx.rung P s.ctx), ext := s.ext + tx.pub, fees := s.fees + (tx.phi P s.ctx + tx.rung P s.ctx), acc := s.acc ++ [(s.ctx, tx)] }
  | openOnly {s} (xin xout : Nat) : Led0 s → xout ≤ xin → Led0 { s with ext := s.ext + xout - xin, fees := s.fees + xin - xout }
  | close {s} {carry : Nat} (mints : List (Nat × Dg)) (xout : Nat) (lay : Nat → Dg) (hash : Dg) : Led0 s → s.ctx.length < 2 ^ 64 → mints.length ≤ 16 → (∀ m ∈ mints, m.1 < 2 ^ 51) →
      (xout : Int) + ((mints.map (·.1)).sum : Nat) + carry ≤ P.subsidy s.ctx.length + s.fees →
      (∀ i, lay i ∈ s.leaves ++ (mintQ s.ctx.length 0 mints).map (ev E) ∨ lay i = ev E emptyQ) → All Q (emptyQ :: (mintQ s.ctx.length 0 mints ++ treeQ E E.depth lay 0)) →
      Led0 { s with
        ctx := s.ctx ++ [(tree E E.depth lay 0, hash)], leaves := s.leaves ++ (mintQ s.ctx.length 0 mints).map (ev E),
        pool := s.pool + ((mints.map (·.1)).sum : Nat), ext := s.ext + xout, fees := carry }
variable {E P hd Q Ev}
theorem tree_vf {V} : ∀ k f o, tree { E with Vf := V } k f o = tree E k f o ∧ treeQ { E with Vf := V } k f o = treeQ E k f o
  | 0, _, _ => ⟨rfl, rfl⟩
  | k + 1, f, o => by simp only [tree, treeQ, tree_vf k]; exact ⟨rfl, trivial⟩
/-- more strings, more evidence; the signature predicate is not read -/
theorem Led0.mono {V} {Q' : Qy → Prop} {Ev' : Dg → Prop} (a : ∀ q, Q q → Q' q) (b : ∀ y, Ev y → Ev' y) {s} (h : Led0 E P hd Q Ev s) : Led0 { E with Vf := V } P hd Q' Ev' s := by
  induction h with
  | init => exact .init
  | tx t _ o u v ih => exact .tx t ih ⟨o.c1, o.c2, fun d m => (o.c3 d m).imp (a _) (b _), o.tok, fun q m => a _ (o.q q m)⟩ u v
  | openOnly _ _ _ u ih => exact .openOnly _ _ ih u
  | close m x l h _ c1 c2 c3 c4 c5 c6 ih =>
    have := Led0.close m x l h ih c1 c2 c3 c4 c5 (fun q m => a _ (c6 q ((tree_vf _ _ _).2 ▸ m)))
    rwa [(tree_vf _ _ _).1] at this
theorem Led0.reach {r} (J : Inj E Q) (l : hd.length = 6) (h : ∀ y, Ev y → ∃ (u v : K) (reg e : Dg), (Q ("agg", reg.l ++ e.l ++ [u, v]) ∧ y = ev E ("agg", reg.l ++ e.l ++ [u, v])) ∧ ObjE E Q r e) {s} (c : Led0 E P hd Q Ev s) : Reach E P Q r s := by
  induction c with
  | init => exact .init
  | tx t _ o u v ih =>
    refine .tx t ih ⟨o.c1, o.c2, fun d m => ?_, o.tok, o.q⟩ u v
    obtain ⟨_, _, _, _, a, b⟩ := h _ (o.c3 d m).2
    cases (l_inj (List.append_inj (by simpa only [itemQ, aggM, List.append_assoc] using J.inj (o.c3 d m).1 a.1 rfl a.2) (by simp [l, D.l])).2).1; exact b
  | openOnly _ _ _ u ih => exact .openOnly _ _ ih u
  | close _ _ _ _ _ c1 c2 c3 c4 c5 c6 ih => exact .close _ _ _ _ ih c1 c2 c3 c4 c5 c6
end SealedCell
namespace Leaf
open TowerField RowChecker SealedCell
variable (C : Cell.Par) (Γ : Gd) (zb cap : Nat) (W : List (Nat → K)) (Q : Qy → Prop)
/-- the true calls held by blocks zb..cap-1 of the witnesses W -/
def LgW : Calls := fun t lf k p q lo hi => RealLg t lf k p q lo hi ∧ ∃ w ∈ W, ∃ b, zb ≤ b ∧ b < cap ∧ let z := blk w b; (t, lf, k, p, q) = (z 166, z 167 &&& 0xff000000ff, d4 z 176, d4 z 168, d4 z 172)
/-- real keyed BLAKE3; a signature is valid if the rows Γ hold on these calls -/
def envW : Env := SealedCell.real C (Γ.Sat (BK (LgW zb cap W)))
/-- the strings of Q and those whose calls lie in W -/
def QW (q : Qy) : Prop := Q q ∨ ∃ y, KH1 (LgW zb cap W) (Cell.kd C q.1) q.2 y
/-- two strings with one name and one digest, or a fact or trapdoor string with digest zero -/
def Brk : Prop := (∃ p q, Q p ∧ Q q ∧ p.1 = q.1 ∧ p.2 ≠ q.2 ∧ Cell.H C p.1 p.2 = Cell.H C q.1 q.2) ∨ ∃ q, Q q ∧ (q.1 = "st" ∨ q.1 = "td") ∧ Cell.H C q.1 q.2 = Z
/-- the premises of SealedCell.main and no_theft -/
def WitW (P : SealedCell.Par) (r : Nat) (s : Led) : Prop := Inj (envW C Γ zb cap W) (QW C zb cap W Q) ∧ Reach (envW C Γ zb cap W) P (QW C zb cap W Q) r s
variable {C Γ zb cap W Q}
theorem led_wit {o g cols find r lg jm a} (h : check ⟨o, zb, cap, tableK g, cols, find, C, Cell.kd C, Γ⟩ r lg jm = .ok a) (hr : r ≤ 16) {P hd V s} {Ev : Dg → Prop} (l : hd.length = 6)
    (x : ∀ y, Ev y → ∃ w ∈ W, Sat RealLg o zb cap g w ∧ d4 w (o + 1) = y) (c : Led0 (SealedCell.real C V) P hd Q Ev s) : WitW C Γ zb cap W Q P r s ∨ Brk C (QW C zb cap W Q) :=
  (inj_or (envW C Γ zb cap W) (QW C zb cap W Q)).imp_left fun J => ⟨J, (c.mono (fun _ => .inl) fun _ => id).reach J l fun y e => by
    obtain ⟨w, m, t, rfl⟩ := x y e
    have L := real_law (Lg := LgW zb cap W) (fun _ _ _ _ _ _ _ x => x.1) C Γ
    exact ⟨_, _, (e_sound h hr (Q := QW C zb cap W Q) ⟨fun d u y a b c => (L.kh d u y a b c).imp_left .inr, L.nf, L.T, L.vf, L.alg, L.depth⟩
      ⟨t.1, fun b p q => ⟨fun on => ((t.2.1 b p q).1 on).imp fun _ x => ⟨⟨x.1, w, m, b, p, q, rfl⟩, x.2⟩, (t.2.1 b p q).2⟩, t.2.2⟩).1⟩⟩
theorem WitW.main {P r s} (w : WitW C Γ zb cap W Q P r s) : type_of% (SealedCell.main w.1 w.2) := SealedCell.main w.1 w.2
theorem WitW.no_theft {P r s N log att a leak} (w : WitW C Γ zb cap W Q P r s) : type_of% (SealedCell.no_theft (N := N) (log := log) (att := att) (a := a) (leak := leak) w.1 w.2) := SealedCell.no_theft w.1 w.2
#print axioms led_wit
end Leaf
