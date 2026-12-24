import BranchLedger.DummySearch
import BranchLedger.Rules
/-! Non-vacuity across a seam. Epochs of 4; at height 5 the lag falls from 1 to 0, the life from 3 to 1, and the depth rises from 4 to 5.
A mint of block 0 to a 2-of-3 file is spent in block 8, on the deeper tree. -/
open Classical TapeTheorems
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace BranchLedgers.Toy
open Par

inductive Tm where
  | z (n : ℕ)
  | c (a b : Tm)
  deriving DecidableEq
open Tm
def num : Tm → ℕ
  | z n => (n * 7919 + 13) % 2305843009213693951
  | c a b => ((num a + 3) ^ 3 + 31337 * (num b + 5) ^ 5) % 2305843009213693951
def tl : List Tm → Tm
  | [] => z 0
  | a :: l => c a (tl l)
theorem tl_inj : ∀ a b, tl a = tl b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: a, _ :: b, h => by rw [(Tm.c.inj h).1, tl_inj a b (Tm.c.inj h).2]
def fields : Call Tm ℕ Tm ℕ ℕ (List ℕ) ℕ → ℕ × List Tm
  | .vk v => (0, [z v]) | .kd x y => (1, [x, y]) | .ak b k => (2, [z b, k]) | .nk k => (3, [z k]) | .pk a x => (4, [a, x])
  | .ow r p => (5, [z r, p]) | .cm o a j v => (6, [o, z a, z j, z v]) | .k1 k x => (7, [z k, x]) | .k2 k x => (8, [z k, x])
  | .nf k x f => (9, [z k, x, z f]) | .dm s f => (10, [z s, z f]) | .nm y => (11, [y])
  | .B t s a r d n g => (12, [z t, z s, z a, z r, d, z n, z g])
  | .D p x i => (13, p :: z i.toNat :: x.toList) | .fe0 o w k l => (14, [o, z w, z k, z l]) | .fe1 x i => (15, x :: (i.map z).toList)
  | .tx b n R v d a o l => (16, [z b, z n, z R, z v.toNat, z (-v).toNat, z d, tl (a.map z), tl o, tl (l.map z)])
  | .po r h t => (17, [r, h, z t]) | .pp p => (18, [z p]) | .Dk p k => (19, [p, k]) | .bA a => (20, a.map z) | .bg a g => (21, [a, z g])
  | .nd f t l r => (22, [z f, z t, l, r]) | .fl a b d e => (23, [z a, z b, z d, z e]) | .bm t k => (24, [z t, z k])
  | .fm e => (25, [z e]) | .fr r => (26, r.map z)
theorem zs {a b : List ℕ} (h : a.map z = b.map z) : a = b := List.map_injective_iff.mpr (fun _ _ => Tm.z.inj) h
theorem fields_inj : Function.Injective fields := by
  intro a b h
  cases a <;> cases b <;> simp only [fields, Prod.mk.injEq, List.cons.injEq, Tm.z.injEq, Nat.reduceEqDiff, false_and, true_and,
    and_true] at h
  case D.D _ x i _ y j => cases x <;> cases y <;> cases i <;> cases j <;> simp_all
  case fe1.fe1 _ x _ y => cases x <;> cases y <;> simp_all
  case nd.nd => simp_all [Fin.ext_iff]
  case bA.bA => rw [zs h]
  case fr.fr => rw [zs h]
  case tx.tx =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    rw [h1, h2, h3, h6, zs (tl_inj _ _ h7), tl_inj _ _ h8, zs (tl_inj _ _ h9)]
    congr 1; omega
  all_goals simp_all
def hh (x : Call Tm ℕ Tm ℕ ℕ (List ℕ) ℕ) : Tm := c (z (fields x).1) (tl (fields x).2)
theorem hh_inj : Function.Injective hh := fun _ _ h =>
  fields_inj (Prod.ext (Tm.z.inj (Tm.c.inj h).1) (tl_inj _ _ (Tm.c.inj h).2))

abbrev R : Rules where
  br t := if t < 5 then 0 else 1
  cut f := f * 4
  era t := t / 4
  γ b := if b = 0 then 1 else 0
  Λ b := if b = 0 then 3 else 1
  dT b := if b = 0 then 4 else 5
  own _ t := t / 4
  era_cut _ _ := by omega
  own_mono _ _ _ := Nat.div_le_div_right
  own_eq _ _ _ := rfl
  life _ := by split_ifs <;> omega
  gap _ := by split_ifs <;> omega
  deep _ := by split_ifs <;> omega
abbrev P : Par Tm where
  K := ℕ
  Cm := Tm
  Yt := ℕ
  Pc := ℕ × ℕ
  Id := ℕ
  Rest := List ℕ
  Ent := ℕ
  Hn := Unit
  h := hh
  cut := id
  c32 := num
  fmt k := 2 * (k % 2 ^ 61) + 1
  top := 2 ^ 63 - 1
  fmt_pos _ := by omega
  fmt_lt _ := by omega
  xor a b := a ^^^ b
  k0 := 0
  Lk k y := (k, y)
  Fk k := 2 * k
  era := R.era
  γ := R.γ
  Λ := R.Λ
  dE := 2
  dT := R.dT
  era_mono := R.mono
  cites := R.cites
  pb := R.pb
  win := R.win
  oth _ _ := z 0
  oth_ne := by simp
  dP := 2
  dF := 1
  room _ := 3
  mat := 1
  lag := R.lag
  fitT _ _ _ h := (of_decide_eq_true h).1.2
  fitP _ := by decide
  zero := z 0
  leaf x β := c x (z β)
  X := 4
  X_ge := by decide
  leaf_inj := by simp
  leaf_ne := by simp
  tins := id
  cap _ _ := some 2
  ok _ _ _ _ _ := true
def G : Fm P := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ _ _ _ => trivial, by decide, by decide, fun _ => by dsimp only; split_ifs <;> omega, by decide,
  by decide⟩
theorem nc (C : List P.Cl) : NC P C := fun _ _ _ _ e => hh_inj e
theorem s1 {C : List P.Cl} (h : ∀ a ∈ C.map hh, ∀ b ∈ C.map hh, P.bits a = P.bits b → a = b) :
    NoColl (fun x => P.bits (P.h x)) C :=
  fun _ ha _ hb e => hh_inj (h _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) e)
instance (a b : Slot) : Decidable (P.Passes a b) := by unfold Passes; infer_instance
instance (f : P.Form) (i : ℕ) (o : P.Opening) : Decidable (Shows f i o) := by unfold Shows; infer_instance
instance (a b c d p) : Decidable (Step a b c d p) := by cases p <;> unfold Step <;> infer_instance
def φ : P.File := ⟨2, 3, fun p => 2 * p + 10, fun _ => z 1, z 2, fun p => if p = 1 then some (z 3) else none⟩
def o0 : P.Opening := ⟨φ.kd, 3, 4, 5, num (hh (.bm 0 0)), 10, 0⟩
def mint : List (Tm × Unit × ℕ) := [(o0.ow, (), 10)]
def r : P.Req := ⟨1, 3, 2, 0, [], [1, 2, 3], φ.kd, φ, (60 + ·), fun g => if g = 0 then 2 ^ 64 - 7 else 0, fun g => 4 + g, fun g => 1 - g, 4, 2, 9,
  fun i => if i = 2 then some o0 else none, fun i => z (3 - i), fun i => if i < 3 then 3 else 0,
  fun g => if g < 2 then some (2 - 2 * g) else none⟩
def f : P.Form := r.form (90 + ·) 8 1
def ops : List (Op P) := .apply [] mint (fun _ => true) :: List.replicate 7 (.apply [] [] fun _ => true)
def V : View P := ⟨9, [(⟨8, f⟩, r.ports (90 + ·) 8)], minted 0 mint, [(14, r), (10, r)], [o0], [φ]⟩
theorem ins {i y} (h : r.ins i = some y) : i = 2 ∧ y = o0 := by
  simp only [r] at h; split_ifs at h with e; exact ⟨e, (Option.some.inj h).symm⟩
theorem ok : r.Ok := ⟨by decide, by decide, by decide, by decide, by decide, by decide,
  fun _ _ h => by rw [(ins h).1, (ins h).2]; exact ⟨by decide, rfl, by decide, by decide⟩,
  fun i => by simp only [r]; split_ifs <;> decide, ⟨rfl, rfl⟩, by decide +kernel, by decide⟩
theorem seated : r.Seated := ⟨rfl, by decide,
  fun g p h => by simp only [r, φ] at h ⊢; split_ifs at h; cases h; exact ⟨by omega, by omega, if_neg (by omega)⟩, by decide +kernel, rfl⟩
theorem v1 : Valid (P := P) 8 [] V.ms := ⟨.nil, by simp, by simp, .nil, by decide, by decide, by decide⟩
theorem v2 : Valid V.len V.ch V.ms := (valid_ext v1 [f] []).mpr (by decide +kernel)
theorem tx : G.tx r.sd r.parts := ⟨by decide, by decide, by decide, by decide, ⟨rfl, fun a h => by
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; exact (name_lt _).trans G.top⟩, rfl, rfl, trivial, fun _ _ => trivial⟩
theorem wits : ∀ g < 2, ∃ w, Rel (stmt V.ch V.ms f) g (r.ports (90 + ·) 8 g) (g, 14 - 4 * g) w ∧ w.Rng f := fun g hg => by
  have := witness_exists v1 (r := r) (l := 8) (fee := 1) ⟨ok, seated, by decide, by decide, by decide, ⟨2, rfl, by decide⟩, by decide,
    by decide, fun _ _ _ h => ⟨0, 1, by decide, rfl, by rw [(ins h).2]; exact List.mem_cons_self⟩,
    fun _ _ _ _ _ _ h h' _ => (ins h).1.trans (ins h').1.symm⟩ (by decide) (by simp) G.top (by simp [F, slots]) (90 + ·) id id hg
  rw [← f, ← stmt_stable [] [⟨8, f⟩] V.ms [] f (len := 8) (by decide) (by simp) (by simp)] at this
  interval_cases g <;> exact this.imp fun _ x => ⟨x.1, x.2.1⟩
theorem clean : V.Clean := ⟨v2, ⟨by decide, by decide⟩, List.forall_mem_singleton.mpr fun _ hg => tie_holds ok _ _ _ hg,
  by simpa [V] using ok⟩
theorem rng : V.Rng G := ⟨List.forall_mem_singleton.mpr tx, by simpa [V] using tx, List.forall_mem_singleton.mpr ⟨by decide, by decide⟩,
  by decide⟩
theorem short : NoColl (fun x => P.bits (P.h x)) V.short := s1 (by decide +kernel)
theorem toy : ∃ ws, V.Clean ∧ V.Rng G ∧ V.WitsR ws ∧ NC P (V.all ws) ∧ NoColl (fun x => P.bits (P.h x)) V.short ∧ Shows f 2 o0 ∧
    P.ix 1 f.l = 2 ∧ R.Seam 4 ∧ R.dT 0 < R.dT f.sd.br ∧ pool V.ch V.ms = 9 ∧ ∀ g < 2, Appr (P := P) (g, 14 - 4 * g) := by
  obtain ⟨w0, h0⟩ := wits 0 (by decide)
  obtain ⟨w1, h1⟩ := wits 1 (by decide)
  refine ⟨[fun g => ((g, 14 - 4 * g), if g = 0 then w0 else w1)], clean, rng, .cons (fun g (hg : g < 2) => ?_) .nil, nc _, short,
    by decide +kernel, by decide, by decide, by decide, by decide, fun g _ => ⟨7 - 2 * g, g, Prod.ext rfl (by simp only; omega)⟩⟩
  interval_cases g
  exacts [h0, h1]
def σ : P.Sched := R.least ⟨rfl, rfl, rfl, rfl, fun _ _ _ h => h⟩ 1
theorem run : verdicts (St.step σ) (P.st0 σ) (ops ++ [.apply [f] [] fun xs => xs.all fun x => num x.rt == num (root (P := P) [] V.ms 1 8), .undo,
    .apply [f, f] [] fun _ => true]) = List.replicate 10 true ++ [false] := by decide +kernel
/-- The same validator, holding nothing back at the seam: names (a) or roots (not a) go by the rule of the greatest length alone. -/
def bare (a : Bool) (s : St P) (o : Op P) : St P × Bool := let u := s.step σ o; let h := u.1.hi
  ({u.1 with held := u.1.held.filter fun x => !a || h + 1 < R.cut (R.era x.1 + 1) + R.γ (R.br h) + R.Λ (R.br h) + 1
             roots := u.1.roots.filter fun x => a || h < x.1 + R.Λ (R.br h) + 1}, u.2)
def fm (l a b : ℕ) : P.Form := ⟨⟨0, 2, 1, 0, [], [1], [z 1], []⟩, l, 1, z 2, fun i => a + i, fun i => if P.pb 0 l then b + i else 0, []⟩
def late (l a : ℕ) : List (Op P) := .apply [fm 0 10 20] [] (fun _ => true) :: List.replicate 4 (.apply [] [] fun _ => true) ++
  [.undo, .apply [fm l a 30] [] fun _ => true]
theorem full (ops) : verdicts (fullStep 1) (0, 0, [], []) ops = verdicts (St.step σ) (P.st0 σ) ops := (same_verdicts σ ops _ _ _ (rep0 σ)).symm
theorem seam_names : verdicts (bare true) (P.st0 σ) (late 4 10) ≠ verdicts (fullStep 1) (0, 0, [], []) (late 4 10) := by rw [full]; decide +kernel
theorem seam_roots : verdicts (bare false) (P.st0 σ) (late 2 50) ≠ verdicts (fullStep 1) (0, 0, [], []) (late 2 50) := by rw [full]; decide +kernel
end BranchLedgers.Toy
#print axioms BranchLedgers.Toy.toy
#print axioms BranchLedgers.Toy.run
#print axioms BranchLedgers.Toy.seam_names
