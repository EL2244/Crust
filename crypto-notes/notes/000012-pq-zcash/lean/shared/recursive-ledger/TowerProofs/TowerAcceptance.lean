import TowerProofs.TowerBatchRank
import TowerProofs.SortedGlueRows
import CellCircuit.VerifierCalls
/-! One Bool for leaf, cell, batches and seals. Constants are set by norm; levels are tested with their certificates; ok = true gives Ok. -/
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
namespace TowerProofs.SliceQuantum
open TowerProofs.BlakeCipher ReferenceVerifier SlotProgramsModel Leaf ModelParams
def tasks (l : List (Unit → Bool)) : Bool := (l.map fun f => Task.spawn f).all (·.get)
theorem tasks_iff {l} : tasks l = true ↔ ∀ f ∈ l, f () = true := by simp [tasks, Task.spawn]
instance (f q X R nv n k t gq gf) : Decidable (ReferenceVerifier.Num f q X R nv n k t gq gf) := by unfold ReferenceVerifier.Num; infer_instance
instance (c : UdC) : Decidable c.ok := by unfold UdC.ok udOK; infer_instance
instance decUp (f) : ∀ k nv r s, Decidable (ReferenceVerifier.Up f k nv r s)
  | _, _, [], [] => by unfold ReferenceVerifier.Up; infer_instance
  | _, _, _ :: r, p :: s => have := decUp f p.k p.nv r s; by unfold ReferenceVerifier.Up; infer_instance
  | _, _, [], _ :: _ | _, _, _ :: _, [] => isFalse id
instance (f q r s) : ∀ p, Decidable (ReferenceVerifier.Bot f q r s p) | .inl _ | .inr _ => by unfold ReferenceVerifier.Bot; infer_instance
instance (x n w H ρ A t g) : Decidable (CellTableRel.nlX x n w H ρ A t g) := by unfold CellTableRel.nlX; infer_instance
/-- the largest agreement bound that the query round allows -/
def bestA (x n t g : ℕ) : ℕ := (List.range 17).foldr (fun i a => if ((a + 2 ^ i - 1) ^ t * 2 ^ 128 + t * n ^ t) * 2 ^ (132 + x) ≤ 2 ^ g * (n ^ t * 2 ^ 128) then a + 2 ^ i else a) 0
/-- untrusted advice for the leaf and the cell -/
structure AdL (τ ρ : Type) where
  AK : Unit → Adv τ × τ
  VK : Array (Array Q)
  vidK : Array Q → ℕ × Q
  ptr : Tm → ℕ
  cols : Array ℕ
  idx : Array RowChecker.Row → ρ
  find : ρ → RowChecker.Row → ℕ
  lg : ℕ
  jm : ℕ → Jm
variable {τ ρ : Type}
namespace Lf
variable (l : Lf) (a : AdL τ ρ)
def norm : Lf := { l with nl := { l.nl with CB := cbQ } }
def c2 : Bool := let z := l.nl.run (0, 0); agreeK l.KP.VT a.VK a.vidK a.ptr l.kv z.2.2.1 (2 * l.nl.t) z.2.2.2 && GeneratorTree.Ok (z.2.2.1.drop (l.ncap + 1)) (4 + l.nl.CK + l.nl.xq)
def c3 : Bool := let y := a.AK (); KeccakPrograms.okK l.KP.VT false 20 l.ncap l.hh l.nb 63 l.hd l.kv 0 0 0 false && (KeccakPrograms.checkLanes l.KP y.1 y.2 (KeccakPrograms.start false 20 (l.cid.l.map KeccakPrograms.e) l.kv) l.nl.xq && 4 + l.nl.xq ≤ KeccakPrograms.hl l.kv 0)
/-- unitW, unitU on windows of 32 bits -/
def win (A : Array ℕ) (o : ℕ) : Array ℕ := A.map (· >>> o % 2 ^ 32)
def uW (B : Array ℕ) (i j b : ℕ) : Bool := let y := (Array.range 200).map fun i => Rows.mk 64 fun c => NL.pl' i c = NL.pl' (122 + j) b; let z := (y.getD · 0); let H := NL.steps z (fun _ _ => false) 56
  (ReferenceVerifier.NL.R 4).all fun l => (ReferenceVerifier.NL.R 4096).all fun p => let t := NL.tabF z (fun _ _ => false) H l p; (ReferenceVerifier.NL.R 3).all fun k => (B.getD (12288 * l + 4096 * k + p) 0).testBit i = NL.kth t k
def uU (s : ReferenceVerifier.NL) (B : Array ℕ) (i q : ℕ) : Bool := let U := fun (_ : ℕ) i => decide (i = q); let H := NL.steps (fun _ => 0) U 56
  (ReferenceVerifier.NL.R 3).all fun l => let o := s.on l 3 q; (ReferenceVerifier.NL.R 4096).all fun p => let t := NL.tabF (fun _ => 0) U H (l + 1) p; (ReferenceVerifier.NL.R 3).all fun k => ((decide (q < 3584) && (B.getD (12288 * (l + 1) + 4096 * k + p) 0).testBit i) ^^ (decide (p = q) && o)) = NL.kth t k
theorem win_bit (A o x) {i} (h : i < 32) : ((win A o).getD x 0).testBit i = (A.getD x 0).testBit (o + i) := by
  simp only [win, Array.getD_eq_getD_getElem?, Array.getElem?_map]; cases A[x]? <;> simp [-Nat.reducePow, h]
def c4 : Bool := let A := l.nl.amA l.M; l.nl.dagOk l.M && tasks ((List.range 156).map fun j _ => let B := win A (4096 + 32 * j); (List.range 32).all fun i => uW B i (j / 2) (32 * (j % 2) + i)) &&
  tasks ((List.range 128).map fun j _ => let B := win A (32 * j); (List.range 32).all fun i => uU l.nl B i (32 * j + i))
def c5 : Bool := let s := l.nl; (l.KP.w.all fun | .pub k => k < 4 | _ => true) && (decide (0 < l.ncap) &&
    (decide (s.md = 15) && (decide (((s.cb + 7 ≤ s.NI ∧ s.NI ≤ 16 ∧ s.cb ≤ 1) ∧ (2 * s.CLB = 44 + s.nwd ∧ 36 ≤ s.CLB ∧ s.CLB ≤ 39) ∧ s.kd = 16 * s.HH ∧ s.rho = s.r1 + 1 ∧ (0 < s.t ∧ s.t ≤ 32) ∧ s.nb ≤ 16 ∧ s.gq ≤ 64 ∧ s.r1 < 256 ∧ 16 * s.HH + max s.r1 127 ≤ 2048) ∧
      CellTableRel.nlX s.mx (s.t * 2 ^ s.nb) (8 * s.CX + 4 + 16) s.HH (s.r1 + 1) (bestA s.mx (s.t * 2 ^ s.nb) s.t s.gq) s.t s.gq) && (decide (s.kb ≤ s.NI) && ((List.range (2 ^ s.NI)).all (fun b => l.inst (l.pm b) = b) && decide (∀ b < l.cap, l.inst b < 2 ^ s.NI)))))) &&
  (s.rows.all fun q => decide (q.kind < 3 ∧ q.slot < 44 ∧ (36 ≤ q.slot → q.kind = 2) ∧ q.I < 2 ^ s.NI) && q.e.all fun x => decide (x.1 < 2 ^ s.NI ∧ 44 ≤ x.2.1 ∧ x.2.1 < 44 + s.nwd ∧ (x.2.2.1 = 0 ∨ x.2.2.1 = 1 ∧ q.rep = true) ∧ x.2.2.2.length ≤ 3)) &&
  (List.range 8).all fun t => (List.range 128).all fun i => NL.qs ((List.range 8).map fun j => Q.of (2 ^ j) * s.cd (Q.of (2 ^ i) * Q.of (2 ^ ((t * 8 + j) / 8))) ((t * 8 + j) % 8)) = Q.of (2 ^ i) * Q.of (2 ^ t)
def parts : List (Unit → Bool) := [fun _ => l.c2 a, fun _ => l.c3 a, fun _ => l.c4, fun _ => l.c5]
variable {l a}
attribute [local irreducible] agreeK KeccakPrograms.checkLanes KeccakPrograms.okK NL.run in
theorem ok_of (cb : l.nl.CB = cbQ) (h : ∀ f ∈ l.parts a, f () = true) : l.Ok := by
  simp only [parts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, c2, c3, c4, c5, Bool.and_eq_true, decide_eq_true_eq, tasks_iff, List.forall_mem_map, List.mem_range] at h
  obtain ⟨h2, h3, h4, ⟨⟨b1, b3, b4, b5, b6, b7, b8⟩, b9⟩, b0⟩ := h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at h4 b7 b9 b0
  refine ⟨⟨b3, h3.1⟩, ⟨_, _, _, h2.1⟩, ⟨_, _, _, h3.2⟩, ⟨b4, cb, b5.1, _, b5.2⟩, h2.2, ⟨h4.1.1, fun j u b v => ?_, fun q u => ?_⟩,
      ⟨⟨b6, by omega, fun q m => ⟨(b9 q m).1.1, (b9 q m).1.2.1, (b9 q m).1.2.2.1, (b9 q m).1.2.2.2, fun x u => have := (b9 q m).2 x u; ⟨this.1, this.2.1, by omega, this.2.2.2⟩⟩⟩,
        fun q m x u => ((b9 q m).2 x u).2.2.1⟩, fun t l i u => ((qs_eq _).symm.trans (b0 t l i u) :), ⟨b7, b8⟩, fun i k e => ?_⟩
  · have := h4.1.2 (2 * j + b / 32) (by omega) (b % 32) (by omega)
    rw [show (2 * j + b / 32) / 2 = j by omega, show 32 * ((2 * j + b / 32) % 2) + b % 32 = b by omega] at this
    simpa only [uW, NL.unitW, win_bit _ _ _ (Nat.mod_lt b (by omega)), show 4096 + 32 * (2 * j + b / 32) + b % 32 = 4096 + 64 * j + b by omega] using this
  · simpa only [uU, NL.unitU, win_bit _ _ _ (Nat.mod_lt q (by omega)), Nat.div_add_mod] using h4.2 (q / 32) (by omega) (q % 32) (by omega)
  exact of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp b1 _ (Array.mem_of_getElem? e))
end Lf
namespace Ce
variable (c : Ce) (l : Lf) (a : AdL τ ρ)
def c1 : Bool := let R := tableK l.g; let i := a.idx R; (Leaf.check ⟨l.o, l.zb, l.cap, R, a.cols, a.find i, c.C, Cell.kd c.C, c.Γ⟩ c.r a.lg a.jm).toBool && decide (c.r ≤ 16 ∧ c.hd.length = 6)
variable {c l a}
attribute [local irreducible] Leaf.check tableK in
theorem ok_of (h : c.c1 l a = true) : c.Ok l := by
  unfold c1 at h; dsimp only at h; rw [Bool.and_eq_true, decide_eq_true_eq] at h
  generalize e : Leaf.check _ _ _ _ = z at h
  cases z; cases h.1; exact ⟨⟨_, _, _, _, _, e⟩, h.2⟩
end Ce
/-- untrusted advice for the bodies -/
structure AdB (n : ℕ) where
  vid : Array Q → ℕ × Q
  th : ℕ
  ptr : Tm → ℕ
  V : Fin n → List ReferenceVerifier.Ins → Array Fm
namespace Bt
variable (t : Bt)
def norm : Bt := { t with toLf := t.toLf.norm, tbl := fun x => tb1 (t.rk x) fun l => (t.tbl x l).elim id id, vk := fun x => { t.vk x with P := t.KP, f := { (t.vk x).f with CB := cbQ, v := fun i => Q.of (rvL.getD i 0), th := fun i => Q.of (thL.getD i 0) } } }
/-- the node's tags; ground bits and constant words are those of the verifier instructions r -/
def tg (x : Fin (t.n + 1)) (r : List ReferenceVerifier.Ins) : Bool :=
  Tag.tagK t.VT [t.fd x] (t.ns x) (t.body x) (r.filterMap fun | .coin g _ _ => some g | _ => none) (r.flatMap fun | .lag n => List.range' (if n = 3 then 1 else 2) n | _ => [])
variable (b : AdB (t.n + 1))
def t2 (x : Fin (t.n + 1)) : Bool := let r := (t.vk x).ref; agree t.VT b.vid b.th b.ptr (b.V x r) (t.ns x) 1024 0 (t.body x) r && (shp (t.ns x) r && t.tg x r)
def t3 (x : Fin (t.n + 1)) : Bool := let k := t.vk x; (after (t.body x)).isEmpty && okH (t.ro x) (t.tbl x) kk 1024 (t.rk x) (t.body x) 0 0 [] 0 false && k.schedB &&
  decide ((0 < k.f.lv.length ∧ (t.q x).fb = 1 ∧ ReferenceVerifier.Bot k.f (t.q x) k.f.lv.tail (t.lv x).2 (t.lv x).1) ∧
    (k.f.X ≤ 12 ∧ k.f.gg + 3 + k.NRB ≤ 32 ∧ k.f.neu ≤ k.f.nU ∧ k.f.gg + 1 ≤ k.f.LN ∧ k.f.ns = 2 ^ (k.f.gg + 4) ∧ 0 < k.f.neu ∧ k.LC ≤ 16 ∧ 0 < k.P.az.length) ∧
    4 ≤ k.f.X ∧ t.KP.ncall ≤ 64 * k.f.neu ∧ t.rk x < 65536 ∧ t.ns x ≤ 65536)
def parts (a : AdL τ ρ) : List (Unit → Bool) := (fun _ => decide (t.n < 2 ^ 16)) :: t.toLf.parts a ++ (List.finRange (t.n + 1)).flatMap fun x => [fun _ => !t.bat x || t.t2 b x, fun _ => !t.bat x || t.t3 x]
def ok (c : Ce) (a : AdL τ ρ) : Bool := tasks ((fun _ => c.c1 t.norm.toLf a) :: t.norm.parts b a)
variable {t b}
attribute [local irreducible] ReferenceVerifier.agree Tag.tagK okH Vk.schedB Vk.ref ReferenceVerifier.Bot Lf.parts in
theorem ok_all {c} {a : AdL τ ρ} (h : t.ok b c a = true) : t.norm.Ok ∧ c.Ok t.norm.toLf := by
  simp only [ok, tasks_iff, parts, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_finRange, true_implies, List.not_mem_nil, false_implies, implies_true, and_true, decide_eq_true_eq] at h
  refine ⟨⟨Lf.ok_of rfl h.2.1.2, ⟨h.2.1.1, fun x _ _ => tb1_one (rk := t.rk x) (dp := fun l => (t.tbl x l).elim id id)⟩, fun x o => ?_⟩, Ce.ok_of h.1⟩
  have := h.2.2 x
  simp only [o, Bool.not_true, Bool.false_or, t2, t3, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨a1, a2⟩, ⟨⟨a3, a4⟩, a5⟩, a6, a7, a8, a9⟩ := this
  exact ⟨⟨⟨by have := a6.1; revert this; unfold Bt.q; cases (t.norm.vk x).f.lv <;> simp, a6.2⟩, ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩, Vk.sched_of _ a5, a7⟩, ⟨a8, rfl, a9⟩, ⟨a3, a4⟩, ⟨_, _, _, _, a1⟩, a2.1, _, _, a2.2⟩
#print axioms ok_all
end Bt
end TowerProofs.SliceQuantum
