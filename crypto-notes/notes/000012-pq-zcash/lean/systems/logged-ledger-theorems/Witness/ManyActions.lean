import Witness.RuleMutants
import Witness.BranchRuleMutants
/-! The cap on actions. A form of 2^13 actions with no input pays out 2^64 in total, which the 64-bit sums read as 0. -/
set_option maxRecDepth 100000
namespace WitnessLedger.Toy.Many
open Par Tm
/-- A short cut that tells the calls of this chain apart: dummies by their seeds, plans by θ, groups by their numbers, the rest by their tags. -/
def code : Tm → ℕ
  | c (z 11) (c (c (z 10) (c (z s) _)) _) => 4 * s
  | c (z 11) (c (c (z 12) (c (z θ) _)) _) => 4 * θ + 1
  | c (z 21) (c _ (c (z g) _)) => 4 * g + 2
  | c (z k) _ => 4 * k + 3
  | _ => 0
abbrev P : Par Tm := {Toy.P with c32 := code, dP := 14, room := 2 ^ 14 - 1, fitP := by decide}
def G : Fm P := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ _ _ _ => trivial, by decide, by decide, by decide, by decide, by decide⟩
def φ : P.File := ⟨1, 1, fun _ => 50, fun _ => z 1, z 2, fun _ => none⟩
def r : P.Req := ⟨0, 8192, 1, 8192, [], [], φ.kd, φ, id, fun g => 2 ^ 64 - 8192 - (g + 1) * (2 ^ 52 - 2), fun _ => 1, fun _ => 0, 2 ^ 51 - 1, 1, 9,
  fun _ => none, fun _ => z 0, fun _ => 2 ^ 51 - 1, fun _ => none⟩
def f : P.Form := r.form (· + 1) 1 1
def q (g : ℕ) : Ports Tm := r.ports (· + 1) 1 g
def w (g : ℕ) : P.Wit := let g' := prev 8192 g
  ⟨φ.kd, g, g', r.sm g, 1, 0, r.sm g', 1, 0, (r.plan g').D2, 2 ^ 51 - 1, if g = 0 then 1 else 0, 9, fun _ => z 0,
    fun j => if 2 * g + j = 0 then 2 ^ 51 - 2 else 2 ^ 51 - 1, fun j => ⟨false, 0, 0, 0, 0, 0, 0, 0, 2 * g + j + 1, [], fun _ => ⟨0, 0, 0, 0, []⟩⟩,
    ⟨φ.rt, z 2, 1, g = 0, 50, z 1, path P 2 φ.lf 0 4 0, 0⟩⟩
def V : View P := ⟨2, [(⟨1, f⟩, q)], [], [], [], []⟩
def ws : List (View.Ring P) := [fun g => ((0, 50), w g)]
theorem pb : ¬ P.pb 1 = true := by decide
theorem y0 {g j} (hg : g < 4096) (hj : j < 2) : (q g).y0 j = hh (.dm (2 * g + j + 1) 0) := by
  show hh (.dm (if 2 * g + j < 8192 then _ else _) 0) = _
  rw [if_pos (by omega)]
theorem as (g) (hg : g < 4096) : f.sd.as[g]? = some (P.name (r.plan g).B) := by
  have : g < groups r.n := hg
  simp only [f, Req.form, Req.sd, Req.as, List.getElem?_map, List.getElem?_range this, Option.map_some]
theorem cm {i} (hi : i < 8192) : f.cm i = r.out 1 i := by
  rcases i with _ | i
  · rfl
  · have : i < r.n - 1 := Nat.lt_pred_of_succ_lt hi
    simp only [f, Req.form, Form.cm, Form.cms, Req.sd, List.getD_cons_succ]
    rw [List.getD_eq_getElem _ _ (by simpa using this)]
    simp only [List.getElem_map, List.getElem_range', one_mul, add_comm 1 i, Req.out, Nat.add_one_ne_zero, if_false]
theorem rel (x : P.Stmt) (e : x.f = f) {g} (hg : g < 4096) : Rel x g (q g) (0, 50) (w g) := by
  have pv : prev 8192 g < 4096 := prev_lt (n := 8192) hg
  obtain ⟨_, _, _⟩ := x; cases e
  refine ⟨nofun, fun j hj => (y0 hg hj).trans (rfl : _ = P.h ((w g).ycall j (P.ix 1))), fun h => absurd h pb, fun _ _ _ => rfl, nofun, fun j hj => (cm (by omega)).trans ?_, ?_, ?_, ?_, ?_,
    fun j _ => ?_, (by decide : 1 ≤ 9), (by decide : 9 < _), ?_, ?_, rfl, rfl, (by decide : 1 < _ ∧ 1 % 2 = 1), rfl, fun (h : 1 ≤ g) => decide_eq_false (by omega), fun _ => rfl,
    fun _ => ⟨path_length _ _ _ _ _, climb_path (P := P) 2 φ.lf 4 0 0⟩, ?_⟩
  · simp only [Req.out, show (2 * g + j) / 2 = g by omega, show (2 * g + j) % 2 = j by omega]; rfl
  iterate 5 simp only [w, f, r, Req.form]; (try split_ifs) <;> omega
  · simp only [w, f, r, Req.form, Req.sd, prev, groups]; split_ifs <;> first | omega | contradiction
  · refine (congrArg Plan.B ?_ : (r.plan g).B = ((w g).plan r.sd g).B)
    simp only [Req.plan, Wit.plan, Req.wg, r, w, ite_self]; rfl
  · by_cases h : g = 0 <;> simp [w, h, Step, pos_path]
/-- The call that a code stands for. -/
def call (n : ℕ) : P.Cl := match n % 4, n / 4 with
  | 0, s => .nm (hh (.dm s 0)) | 1, g => .nm (r.plan g).B | 2, g => P.alc f.sd.as g
  | _, 11 => .nm (z 0) | _, 16 => P.txc f.sd | _, 20 => .bA f.sd.as | _, _ => .fr []
theorem coded : ∀ a ∈ V.short, ∃ n < 2 ^ 61, code (hh a) = n ∧ call n = a := by
  have k : ∀ n i, i < 4 → (4 * n + i) % 4 = i ∧ (4 * n + i) / 4 = n := fun _ _ _ => by omega
  have d : ∀ s < 2 ^ 20, ∃ n < 2 ^ 61, code (hh (.nm (hh (.dm s 0)))) = n ∧ call n = .nm (hh (.dm s 0)) := fun s _ =>
    ⟨4 * s + 0, by omega, rfl, by simp only [call, k s 0 (by decide)]⟩
  have b : ∀ g < 4096, ∃ n < 2 ^ 61, code (hh (.nm (r.plan g).B)) = n ∧ call n = .nm (r.plan g).B := fun g _ =>
    ⟨4 * g + 1, by omega, rfl, by simp only [call, k g 1 (by decide)]⟩
  have z1 : ∀ g j, ∃ n < 2 ^ 61, code (hh (.nm ((q g).y1 j))) = n ∧ call n = .nm ((q g).y1 j) := fun _ _ => ⟨47, by decide, rfl, rfl⟩
  simp only [V, View.short, tieCalls, scalls, List.flatMap_cons, List.flatMap_nil, List.map_nil, List.append_nil, List.forall_mem_append,
    List.forall_mem_cons, List.forall_mem_flatMap, List.mem_range, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨⟨⟨67, by decide, rfl, rfl⟩, 107, by decide, rfl, rfl⟩, nofun⟩, ⟨⟨83, by decide, rfl, rfl⟩, d 0 (by decide)⟩, fun g (hg : g < 4096) =>
    ⟨⟨4 * g + 2, by omega, rfl, by simp only [call, k g 2 (by decide)]⟩, b g hg, b _ (prev_lt (n := 8192) hg), ?_, ?_, z1 g 0, z1 g 1⟩⟩ <;>
  (rw [y0 hg (by decide)]; exact d _ (by omega))
/-- **The cap is needed**: without it this chain is accepted, and the pool falls below zero. -/
theorem needs : V.Accepts (some .few) G ws ∧ V.Sup [] := by
  have n : ∀ i < 8192, P.filed ((⟨1, f⟩ : P.Mined).slot i) = 2 * (4 * (i + 1)) + 1 ∧ f.nf0 i = 2 * (4 * (i + 1)) + 1 := fun i _ =>
    have : 2 * (4 * (i + 1) % 2 ^ 61) + 1 = 2 * (4 * (i + 1)) + 1 := by omega
    ⟨(if_pos (show P.era 1 = P.ix 1 by decide)).trans this, this⟩
  refine ⟨⟨⟨⟨fun _ => List.pairwise_singleton _ _, fun _ => by decide, List.forall_mem_singleton.2 ⟨fun _ => by decide, fun _ => by decide,
      fun _ => by decide, fun _ => by decide, fun _ => by decide, by decide, (· rfl |>.elim), fun _ => ?_, ?_, fun _ _ _ _ => rfl, fun _ => by decide,
      ⟨2, rfl, by decide⟩, rfl, fun _ => rfl⟩, fun _ => ?_, nofun, fun _ => .nil, fun _ => by decide⟩, fun _ => .nil,
      fun _ => List.forall_mem_singleton.2 fun h => absurd h (by decide), List.forall_mem_singleton.2 fun g (hg : g < 4096) =>
        ⟨fun _ j hj => (if_pos (show 2 * g + j < 8192 by omega)).trans (congrArg P.name (y0 hg hj).symm), fun _ h => absurd h pb,
          fun _ => as g hg, fun _ => as _ (prev_lt (n := 8192) hg), fun _ _ _ => rfl⟩,
      fun _ _ => (· rfl |>.elim), nofun, nofun, .cons (fun g (hg : g < 4096) => ⟨?_, fun _ => ⟨fun _ _ => ⟨(by decide : 0 < _ ∧ 0 < 4), Nat.zero_le _, nofun⟩, ?_⟩⟩) .nil⟩,
    nofun, fun _ _ _ _ e => hh_inj e, fun a x b y e => ?_⟩, .nil, nofun, by decide⟩
  · simp [f, Req.form, Req.sd, r]
  · simp [f, Req.form, Req.sd, Req.as]
  · simp only [V, View.ch, slots, Mined.slots, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun x y l => ⟨fun h => ?_, fun h => pb h.1⟩
    have := (n _ (List.mem_range.1 x)).1.symm.trans (h.2.trans (n _ (List.mem_range.1 y)).2); omega
  · exact rel_but (rel _ rfl hg)
  · simp only [w, r, path_length]; omega
  · obtain ⟨m, _, rfl, u⟩ := coded a (G.mem_only.1 x).1
    obtain ⟨m, _, rfl, v⟩ := coded b (G.mem_only.1 y).1
    have : 2 * (code (hh a) % 2 ^ 61) + 1 = 2 * (code (hh b) % 2 ^ 61) + 1 := e
    rw [← u, ← v, show code (hh a) = code (hh b) by omega]
end WitnessLedger.Toy.Many

namespace BranchLedgers.Toy.Many
open Par Tm
/-- The same chain on the first branch of the seam toy. -/
def code : Tm → ℕ
  | c (z 11) (c (c (z 10) (c (z s) _)) _) => 4 * s
  | c (z 11) (c (c (z 12) (c (z θ) _)) _) => 4 * θ + 1
  | c (z 21) (c _ (c (z g) _)) => 4 * g + 2
  | c (z k) _ => 4 * k + 3
  | _ => 0
abbrev P : Par Tm := {Toy.P with c32 := code, dP := 14, room _ := 2 ^ 14 - 1, fitP _ := by decide}
def G : Fm P := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ _ _ _ => trivial, by decide, by decide, Toy.G.dT, by decide, by decide⟩
def φ : P.File := ⟨1, 1, fun _ => 50, fun _ => z 1, z 2, fun _ => none⟩
def r : P.Req := ⟨0, 8192, 1, 8192, [], [], φ.kd, φ, id, fun g => 2 ^ 64 - 8192 - (g + 1) * (2 ^ 52 - 2), fun _ => 1, fun _ => 0, 2 ^ 51 - 1, 1, 9,
  fun _ => none, fun _ => z 0, fun _ => 2 ^ 51 - 1, fun _ => none⟩
def f : P.Form := r.form (· + 1) 1 1
def q (g : ℕ) : Ports Tm := r.ports (· + 1) 1 g
def w (g : ℕ) : P.Wit := let g' := prev 8192 g
  ⟨φ.kd, g, g', r.sm g, 1, 0, r.sm g', 1, 0, (r.plan g').D2, 2 ^ 51 - 1, if g = 0 then 1 else 0, 9, fun _ => z 0,
    fun j => if 2 * g + j = 0 then 2 ^ 51 - 2 else 2 ^ 51 - 1, fun j => ⟨false, 0, 0, 0, 0, 0, 0, 0, 2 * g + j + 1, [], fun _ => ⟨0, 0, 0, 0, []⟩⟩,
    ⟨φ.rt, z 2, 1, g = 0, 50, z 1, path P 2 φ.lf 0 4 0, 0⟩⟩
def V : View P := ⟨2, [(⟨1, f⟩, q)], [], [], [], []⟩
def ws : List (View.Ring P) := [fun g => ((0, 50), w g)]
theorem pb : ¬ P.pb 0 1 = true := by decide
theorem y0 {g j} (hg : g < 4096) (hj : j < 2) : (q g).y0 j = hh (.dm (2 * g + j + 1) 0) := by
  show hh (.dm (if 2 * g + j < 8192 then _ else _) 0) = _
  rw [if_pos (by omega)]
theorem as (g) (hg : g < 4096) : f.sd.as[g]? = some (P.name (r.plan g).B) := by
  have : g < groups r.n := hg
  simp only [f, Req.form, Req.sd, Req.as, List.getElem?_map, List.getElem?_range this, Option.map_some]
theorem cm {i} (hi : i < 8192) : f.cm i = r.out 1 i := by
  rcases i with _ | i
  · rfl
  · have : i < r.n - 1 := Nat.lt_pred_of_succ_lt hi
    simp only [f, Req.form, Form.cm, Form.cms, Req.sd, List.getD_cons_succ]
    rw [List.getD_eq_getElem _ _ (by simpa using this)]
    simp only [List.getElem_map, List.getElem_range', one_mul, add_comm 1 i, Req.out, Nat.add_one_ne_zero, if_false]
theorem rel (x : P.Stmt) (e : x.f = f) {g} (hg : g < 4096) : Rel x g (q g) (0, 50) (w g) := by
  have pv : prev 8192 g < 4096 := prev_lt (n := 8192) hg
  obtain ⟨_, _, _⟩ := x; cases e
  refine ⟨nofun, fun j hj => (y0 hg hj).trans (rfl : _ = P.h ((w g).ycall j (P.ix 0 1))), fun h => absurd h pb, fun _ _ _ => rfl, nofun, fun j hj => (cm (by omega)).trans ?_, ?_, ?_, ?_, ?_,
    fun j _ => ?_, (by decide : 1 ≤ 9), (by decide : 9 < _), ?_, ?_, rfl, rfl, (by decide : 1 < _ ∧ 1 % 2 = 1), rfl, fun (h : 1 ≤ g) => decide_eq_false (by omega), fun _ => rfl,
    fun _ => ⟨path_length _ _ _ _ _, climb_path (P := P) 2 φ.lf 4 0 0⟩, ?_⟩
  · simp only [Req.out, show (2 * g + j) / 2 = g by omega, show (2 * g + j) % 2 = j by omega]; rfl
  iterate 5 simp only [w, f, r, Req.form]; (try split_ifs) <;> omega
  · simp only [w, f, r, Req.form, Req.sd, prev, groups]; split_ifs <;> first | omega | contradiction
  · refine (congrArg Plan.B ?_ : (r.plan g).B = ((w g).plan r.sd g).B)
    simp only [Req.plan, Wit.plan, Req.wg, r, w, ite_self]; rfl
  · by_cases h : g = 0 <;> simp [w, h, Step, pos_path]
/-- The call that a code stands for. -/
def call (n : ℕ) : P.Cl := match n % 4, n / 4 with
  | 0, s => .nm (hh (.dm s 0)) | 1, g => .nm (r.plan g).B | 2, g => P.alc f.sd.as g
  | _, 11 => .nm (z 0) | _, 16 => P.txc f.sd | _, 20 => .bA f.sd.as | _, _ => .fr []
theorem coded : ∀ a ∈ V.short, ∃ n < 2 ^ 61, code (hh a) = n ∧ call n = a := by
  have k : ∀ n i, i < 4 → (4 * n + i) % 4 = i ∧ (4 * n + i) / 4 = n := fun _ _ _ => by omega
  have d : ∀ s < 2 ^ 20, ∃ n < 2 ^ 61, code (hh (.nm (hh (.dm s 0)))) = n ∧ call n = .nm (hh (.dm s 0)) := fun s _ =>
    ⟨4 * s + 0, by omega, rfl, by simp only [call, k s 0 (by decide)]⟩
  have b : ∀ g < 4096, ∃ n < 2 ^ 61, code (hh (.nm (r.plan g).B)) = n ∧ call n = .nm (r.plan g).B := fun g _ =>
    ⟨4 * g + 1, by omega, rfl, by simp only [call, k g 1 (by decide)]⟩
  have z1 : ∀ g j, ∃ n < 2 ^ 61, code (hh (.nm ((q g).y1 j))) = n ∧ call n = .nm ((q g).y1 j) := fun _ _ => ⟨47, by decide, rfl, rfl⟩
  simp only [V, View.short, tieCalls, scalls, List.flatMap_cons, List.flatMap_nil, List.map_nil, List.append_nil, List.forall_mem_append,
    List.forall_mem_cons, List.forall_mem_flatMap, List.mem_range, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨⟨⟨67, by decide, rfl, rfl⟩, 107, by decide, rfl, rfl⟩, nofun⟩, ⟨⟨83, by decide, rfl, rfl⟩, d 0 (by decide)⟩, fun g (hg : g < 4096) =>
    ⟨⟨4 * g + 2, by omega, rfl, by simp only [call, k g 2 (by decide)]⟩, b g hg, b _ (prev_lt (n := 8192) hg), ?_, ?_, z1 g 0, z1 g 1⟩⟩ <;>
  (rw [y0 hg (by decide)]; exact d _ (by omega))
/-- **The cap is needed**: without it this chain is accepted, and the pool falls below zero. -/
theorem needs : V.Accepts R (some .few) G ws ∧ V.Sup [] := by
  have n : ∀ i < 8192, P.filed ((⟨1, f⟩ : P.Mined).slot i) = 2 * (4 * (i + 1)) + 1 ∧ f.nf0 i = 2 * (4 * (i + 1)) + 1 := fun i _ =>
    have : 2 * (4 * (i + 1) % 2 ^ 61) + 1 = 2 * (4 * (i + 1)) + 1 := by omega
    ⟨(if_pos (show P.era 1 = P.ix 0 1 by decide)).trans this, this⟩
  refine ⟨⟨⟨⟨fun _ => List.pairwise_singleton _ _, fun _ => by decide, List.forall_mem_singleton.2 ⟨fun _ => by decide, ⟨fun _ => by decide, 
      ⟨fun _ => rfl, fun _ => by decide⟩, fun _ h => by cases Nat.lt_one_iff.1 h; exact fun s => absurd rfl s⟩,
      fun _ => by decide, fun _ => by decide, fun _ => by decide, by decide, (· rfl |>.elim), fun _ => ?_, ?_, fun _ _ _ _ => rfl, fun _ => by decide,
      ⟨2, rfl, by decide⟩, rfl, fun _ => rfl⟩, fun _ => ?_, nofun, fun _ => .nil, fun _ => by decide⟩, fun _ => .nil,
      fun _ => List.forall_mem_singleton.2 fun h => absurd h (by decide), List.forall_mem_singleton.2 fun g (hg : g < 4096) =>
        ⟨fun _ j hj => (if_pos (show 2 * g + j < 8192 by omega)).trans (congrArg P.name (y0 hg hj).symm), fun _ h => absurd h pb,
          fun _ => as g hg, fun _ => as _ (prev_lt (n := 8192) hg), fun _ _ _ => rfl⟩,
      fun _ _ => (· rfl |>.elim), nofun, nofun, .cons (fun g (hg : g < 4096) => ⟨?_, fun _ => ⟨fun _ _ => ⟨(by decide : 0 < _ ∧ 0 < 4), Nat.zero_le _, nofun⟩, ?_⟩⟩) .nil⟩,
    nofun, fun _ _ _ _ e => hh_inj e, fun a x b y e => ?_⟩, .nil, nofun, by decide⟩
  · simp [f, Req.form, Req.sd, r]
  · simp [f, Req.form, Req.sd, Req.as]
  · simp only [V, View.ch, slots, Mined.slots, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun x y l => ⟨fun h => ?_, fun h => pb h.1⟩
    have := (n _ (List.mem_range.1 x)).1.symm.trans (h.2.trans (n _ (List.mem_range.1 y)).2); omega
  · exact rel_but (rel _ rfl hg)
  · simp only [w, r, path_length]; omega
  · obtain ⟨m, _, rfl, u⟩ := coded a (G.mem_only.1 x).1
    obtain ⟨m, _, rfl, v⟩ := coded b (G.mem_only.1 y).1
    have : 2 * (code (hh a) % 2 ^ 61) + 1 = 2 * (code (hh b) % 2 ^ 61) + 1 := e
    rw [← u, ← v, show code (hh a) = code (hh b) by omega]
end BranchLedgers.Toy.Many
#print axioms WitnessLedger.Toy.Many.needs
#print axioms BranchLedgers.Toy.Many.needs
