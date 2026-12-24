import TowerProofs.ReferencePcs
/-! The whole reference verifier follows VF. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP Fmt
attribute [local irreducible] instFintypeQ
def Fmt.layG (f : Fmt) : G (List Cl) := if f.pl then do f.plain 4 (← f.coins 5 (22 + lg f.neu + f.gg)) 0 else do
  let c ← f.coins 8 (17 + f.NE); f.layers 4 (eqt (c.take 2)) (eqt (sl c 2 7)) (sl c 9 7) (c.drop 17) (g c 16) (fr (g c 16) 6) 0
def Fmt.run2 (f : Fmt) (q : Lv) : G (LV × LV × LV) := f.pins 0 0 q >>= fun P => new f.ns (.stm 1 · f.ns) >>= fun S => say (.lag 14) >>= fun _ => f.layG >>= fun L =>
  (f.klane (vars 2 f.al.length) >>= fun a => (f.batch (vars 2 f.al.length) (f.pubs S a.rl) a L >>= fun b => f.coins 0 32 >>= fun sg => pure (b, sg)) >>= fun b => pure (a, b)) >>= fun b =>
  (f.levels f.lv 0 P [] (f.v0 b.2.1.2.2 b.2.2) >>= f.tl (fun _ => []) fun GV => [(1, f.conj b.1 L b.2.1.1 b.2.1.2.1 b.2.2 GV)]) >>= fun z => pure (S, z)
attribute [local irreducible] pins klane Fmt.batch levels Fmt.rounds coins conj plain layers pubs eqt eql ip dot ck
theorem run_eq (f : Fmt) : f.run = f.run2 (f.lv.headD ⟨0, 0, 0, 0, 0, 0, 0⟩) >>= fun z => pure z.1 := by
  unfold run run2 layG pcs tl v0
  cases f.pl <;> simp only [G.assoc, G.pure_bind, List.nil_append, if_true, if_false, Bool.false_eq_true]
namespace Cx
variable {Msg Cell γ : Type} [Fintype Cell] {C : Cx Msg Cell} {f : Fmt}
local notation "S0" => C.c.src f.X
theorem plainG_tr {e lab} (p : f.pl = true) (h : C.HP f e) : C.Tr γ f.layG (chalL lab (C.c.rd (5 + f.X) fun w (i : Fin (9 + f.NT + 13)) => w i) fun k => playersX C.dK S0 f.X (9 + f.NT) IndexMaps.ns e 3 (List.ofFn k) 0) (C.RLs f 4) := by
  rw [layG, if_pos p]
  unfold coins
  refine tr_raw fun c l w hw => ?_
  have n : 9 + f.NT + 13 = c.length := by unfold NT; omega
  rw [ofFn_0 _ l hw (by omega), n, ← dl_len (C := C), List.take_length]
  exact plain_tr h 3 (by omega) c 0
attribute [local irreducible] layG tl v0 batchX opnX LvX.comX
theorem tk_stm {α β} {R : α → β → Prop} {n m} {F : LV → G α} {P : Msg → (β → _) → _} (h : ∀ S : LV, S.length = n → (∀ i < n, C.dK C.x i = C.D (g S i)) → C.TK γ (F S) (P C.x) R) :
    C.TK γ (new n (.stm 1 · n) >>= fun S => say (.lag m) >>= fun _ => F S) (fun k => .commit 1 <| .read 1 0 fun x => .send (2 * m) fun _ => P x k) R :=
  fun v k is a x => .stm fun s => .lag fun _ => h (vars v n) (by simp [vars]) (fun i l => by rw [s i l, D_g, dl_vars]; simp [vals, l]) _ k is a x
/-- the link: the tree VF follows the reference instructions and returns the statement's words -/
theorem run_vf {q r L Ls lay} {mid : Msg → IP Msg Cell (ClX Q)} {TF : ℕ → Q} (e : f.lv = q :: r) (hL : C.HLs f 0 0 q r L Ls) (t : ∀ i < 32, TF i = f.TF i)
    (h1 : C.Tr (Msg × List (List Q) × (ℕ → Q)) f.layG lay (C.RLs f 4))
    (h2 : ∀ S : LV, S.length = f.ns → (∀ i < f.ns, C.dK C.x i = C.D (g S i)) → C.Tr (Msg × List (List Q) × (ℕ → Q)) (f.klane (vars 2 f.al.length)) (mid C.x) (C.RK f (vars 2 f.al.length) S)) :
    ∃ o, C.Run (VF C.dK S0 f.X lay 3 1 28 (IndexMaps.pick 0 · [7, 6, 5, 2, 1, 0]) (IndexMaps.pick 0 · [10, 9, 8, 4, 3]) TF L Ls fun s => (mid s).bind fun k => .ret fun _ => k) f.ref (C.x, o) := by
  have key : C.TK (Msg × List (List Q) × (ℕ → Q)) (f.run2 q) (fun k => L.comX C.dK fun P => .commit 1 <| .read 1 0 fun x => .send (2 * 14) fun _ => lay.andThen fun c =>
      (((mid x).bind fun k => .ret fun _ : ℕ => k).bind fun y => batchX C.dK S0 f.X (IndexMaps.pick 0 · [7, 6, 5, 2, 1, 0]) (IndexMaps.pick 0 · [10, 9, 8, 4, 3]) TF (1 + (3 + 1)) fun k => if k < 1 then y k else c (k - 1)).andThen fun b =>
      (opnX C.dK S0 f.X Ls L 0 2 P b.1 b.2).bind fun o => k (x, o)) fun z o => o = (C.x, cutL ((L :: Ls).map (·.R)) (C.dl z.2.1), trunc f.mf (C.dK (C.enc (C.dl z.2.2)))) := by
    refine TK.bind (pins_tk hL.hd) fun P d p => tk_stm fun S l s => TK.bind h1 fun Lc o u => ?_
    simp only [PrePcsSections.assoc, IP.bind]
    refine TK.bind (R := fun b z => z.2 = C.D (f.v0 b.2.1.2.2 b.2.2) ∧ ∀ GV : LV, GV.length = f.LN + 16 → z.1 (C.dl GV) = C.D (f.conj b.1 Lc b.2.1.1 b.2.1.2.1 b.2.2 GV))
      (Tr.bind (h2 S l s) fun a y w => ?_) ?_
    · have := (batch_tr (γ := Msg × List (List Q) × (ℕ → Q)) t w u).bind (f := fun b => pure (a, b)) (q := .ret)
        (R' := fun b z => z.2 = C.D (f.v0 b.2.1.2.2 b.2.2) ∧ ∀ GV : LV, GV.length = f.LN + 16 → z.1 (C.dl GV) = C.D (f.conj b.1 Lc b.2.1.1 b.2.1.2.1 b.2.2 GV)) fun _ _ y => tr_ret y
      rwa [bind_ret] at this
    · rintro b ⟨A, _⟩ ⟨rfl, w⟩
      rw [e]
      exact TK.bind (levels_tk r Ls 0 q L P d [] _ A _ _ hL p fun u l _ => (w u l).trans (by simp [SS])) fun z o y _ _ _ _ x => x _ (congrArg _ y.2)
  have := key (if f.al = [] then 0 else 2 + f.al.length) .ret [] _ fun b x => by rw [show b = _ from x]; exact Run.ret
  rw [ref, run_eq, e]
  exact ⟨_, this⟩
#print axioms run_vf
end Cx
end TowerProofs.ReferenceVerifier
