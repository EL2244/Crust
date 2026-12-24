import Vrf.Transparency.Proof.BytesGate
import Vrf.Transparency.Proof.BytesField
/-! The linear steps of the builder, on states of 320 wires. -/
noncomputable section
namespace Vrf.Transparency.Bytes.Gates
open Vrf.Vole Vrf.Math
open Vrf.Ascon (State layer)
variable {rows keys n c D : ℕ} {ns ns' : List Node} {s : List ℕ} {Y : Type} {env : Y → ℕ → F2} {G G' : ℕ → Y → F2}
  {S S' : Y → State F2} {x : Built}

/-- Entry i of a state, lane by lane. -/
def fl (S : State F2) (i : ℕ) : F2 := S (.ofNat 5 (i / 64)) i
theorem fl_at (S : State F2) (a : Fin 5) (j : ZMod 64) : fl S (64 * a + j.val) = S a j := by
  have := j.val_lt
  unfold fl; congr 1
  · exact Fin.ext (by simp; omega)
  · rw [Nat.cast_add, Nat.cast_mul, show ((64 : ℕ) : ZMod 64) = 0 from rfl]; simp
variable (env) in
/-- The wires s have depth D and compute G. -/
def Flat (ns : List Node) (s : List ℕ) (D : ℕ) (G : ℕ → Y → F2) : Prop := s.length = 320 ∧ ∀ i < 320, Has env ns s[i]! D (G i)
theorem Flat.mono (h : Flat env ns s D G) (p : ns <+: ns') : Flat env ns' s D G := ⟨h.1, fun i l => (h.2 i l).mono p⟩
/-- The AND gates come in D depths of 320. -/
def Levels (D : ℕ) (ns : List Node) : Prop := (ands ns).map (·.depth) = (List.range D).flatMap fun d => .replicate 320 (d + 1)
variable (env rows keys) in
/-- At most n nodes, after D rounds, with a state that computes S. -/
structure After (n D : ℕ) (x : Built) (S : Y → State F2) : Prop where
  (wf : Wf rows keys x.1) (len : x.1.length ≤ n) (levels : Levels D x.1) (flat : Flat env x.1 x.2 D fun i y => fl (S y) i)
theorem Flat.state (h : Flat env ns s D G) (e : ∀ (a : Fin 5) (j : ZMod 64) y, G (64 * a + j.val) y = S y a j) :
    Flat env ns s D fun i y => fl (S y) i := ⟨h.1, fun i l => by
  obtain ⟨a, j, rfl⟩ := split320 l
  exact (h.2 _ l).congr fun y => (e ..).trans (fl_at ..).symm⟩
theorem After.congr (h : After rows keys env n D x S) {m} (l : n ≤ m) (e : ∀ y, S y = S' y) : After rows keys env m D x S' :=
  ⟨h.wf, h.len.trans l, h.levels, funext e ▸ h.flat⟩
theorem After.grow (h : After rows keys env n D x S) {y : Built} (g : Grow rows keys c [] x.1 y.1 ∧ Flat env y.1 y.2 D G)
    (e : ∀ (a : Fin 5) (j : ZMod 64) y, G (64 * a + j.val) y = S' y a j) : After rows keys env (n + c) D y S' :=
  ⟨g.1.wf, by have := g.1.len; have := h.len; omega, by rw [Levels, g.1.new, List.append_nil]; exact h.levels, g.2.state e⟩
/-- The wires of a state that is onto are distinct. -/
theorem After.inj (h : After rows keys env n D x S) (onto : S.Surjective) {i j} (hi : i < 320) (hj : j < 320) (e : x.2[i]! = x.2[j]!) :
    i = j := by
  obtain ⟨y, hy⟩ := onto fun a b => if 64 * a + b.val = i then 1 else 0
  have := ((h.flat.2 i hi).value y).symm.trans (e ▸ (h.flat.2 j hj).value y)
  obtain ⟨a, b, rfl⟩ := split320 hi
  obtain ⟨a', b', rfl⟩ := split320 hj
  simp only [fl_at, hy] at this
  by_contra c
  simp [Ne.symm c] at this

/-- Terms T are added to the places from a on. -/
theorem inplace {step : Built → ℕ → Built} (T : ℕ → Y → F2) (a k : ℕ) (hk : a + k ≤ 320) (w : Wf rows keys x.1)
    (h : Flat env x.1 x.2 D G) (hs : ∀ i < k, ∀ z : Built, Wf rows keys z.1 → x.1 <+: z.1 →
      (∀ j < 320, j < a ∨ a + k ≤ j → Has env z.1 z.2[j]! D (G j)) →
      (step z i = z ∧ ∀ y, T i y = 0) ∨ ∃ t d, d ≤ D ∧ step z i = addAt z (a + i) t ∧ Has env z.1 t d (T i)) :
    let z := (List.range k).foldl step x
    Grow rows keys k [] x.1 z.1 ∧ Flat env z.1 z.2 D fun i y => G i y + if a ≤ i ∧ i < a + k then T (i - a) y else 0 := by
  refine foldl_range (fun k (z : Built) => Grow rows keys k [] x.1 z.1 ∧
    Flat env z.1 z.2 D fun i y => G i y + if a ≤ i ∧ i < a + k then T (i - a) y else 0) k
    ⟨w.grow, h.1, fun i l => (h.2 i l).congr fun y => by dsimp only; rw [if_neg (by omega), add_zero]⟩ fun i hi z ⟨g, l, f⟩ => ?_
  rcases hs i hi z g.wf g.pre fun j l o => (f j l).congr fun y => by dsimp only; rw [if_neg (by omega), add_zero] with
    ⟨e, t⟩ | ⟨t, d, hd, e, ht⟩ <;> rw [e]
  · refine ⟨g.mono (by omega), l, fun j o => (f j o).congr fun y => ?_⟩
    by_cases c : j = a + i
    · simp [c, t]
    · exact congrArg _ (if_congr (by omega) rfl rfl)
  · obtain ⟨g', v⟩ := (f (a + i) (by omega)).xor g.wf ht
    refine ⟨(g.trans g').mono le_rfl, by simp [addAt, l], fun j o => ?_⟩
    by_cases c : j = a + i
    · rw [show (addAt z (a + i) t).2[j]! = (gate 2 z.2[a + i]! t z.1).2 by simp [addAt, c, l, c ▸ o]]
      exact (max_eq_left hd ▸ v).congr fun y => by simp [c]
    · rw [show (addAt z (a + i) t).2[j]! = z.2[j]! by simp [addAt, List.getElem?_set_ne (Ne.symm c)]]
      exact ((f j o).mono g'.pre).congr fun y => congrArg _ (if_congr (by omega) rfl rfl)
/-- A new state is made, wire by wire. -/
theorem build {step : Built → ℕ → Built} (L : ℕ → List Node) (w : Wf rows keys ns)
    (hs : ∀ i < 320, ∀ z : Built, Grow rows keys (c * i) ((List.range i).flatMap L) ns z.1 →
      ∃ t, (step z i).2 = z.2 ++ [t] ∧ Grow rows keys c (L i) z.1 (step z i).1 ∧ Has env (step z i).1 t D (G i)) :
    let z := (List.range 320).foldl step (ns, [])
    Grow rows keys (c * 320) ((List.range 320).flatMap L) ns z.1 ∧ Flat env z.1 z.2 D G := by
  refine foldl_range (fun k (z : Built) => Grow rows keys (c * k) ((List.range k).flatMap L) ns z.1 ∧ z.2.length = k ∧
    ∀ i < k, Has env z.1 z.2[i]! D (G i)) 320 ⟨w.grow, rfl, nofun⟩ fun i hi z ⟨g, l, f⟩ => ?_
  obtain ⟨t, e, g', v⟩ := hs i hi z g
  refine ⟨(g.trans g').mono (by rw [mul_add, mul_one]) (by simp [List.range_succ]), by simp [e, l], fun j o => ?_⟩
  by_cases c : j = i
  · rwa [e, c, show (z.2 ++ [t])[i]! = t by simp [← l]]
  · rw [e, show (z.2 ++ [t])[j]! = z.2[j]! by simp [List.getElem?_append_left (show j < z.2.length by omega)]]
    exact (f j (by omega)).mono g'.pre

/-- The input wires from k on are added. -/
theorem After.add (h : After rows keys env n D x S) (a k m : ℕ) (hm : a + m ≤ 320) (hk : k + m ≤ rows + keys) :
    After rows keys env (n + m) D (add x a (.range' k m)) fun y b j =>
      S y b j + if a ≤ 64 * b + j.val ∧ 64 * b + j.val < a + m then env y (k + (64 * b + j.val - a)) else 0 := by
  have := inplace (step := fun x i => addAt x (a + i) (List.range' k m)[i]!) (fun i y => env y (k + i)) a m hm h.wf h.flat
    fun i hi z w _ _ => .inr ⟨_, 0, D.zero_le, rfl, by simpa [hi] using w.has (i := k + i) (by omega)⟩
  rw [Bytes.add, List.length_range']
  exact h.grow this fun a j y => by rw [fl_at]
theorem After.addConst (h : After rows keys env n D x S) (one : ∀ y, env y (rows + keys) = 1) (c : ℕ) :
    After rows keys env (n + 320) D (addConst (rows + keys) x c) fun y b j => S y b j + bit c (64 * b + j.val) := by
  have := inplace (step := fun x i => if c.testBit i then addAt x i (rows + keys) else x) (fun i _ => bit c i) 0 320 le_rfl
    h.wf h.flat fun i hi z w _ _ => by
      by_cases e : c.testBit i
      · exact .inr ⟨_, 0, D.zero_le, by simp [e], (w.has le_rfl).congr fun y => by simp [one, bit, e]⟩
      · exact .inl ⟨by simp [e], fun _ => by simp [bit, e]⟩
  exact h.grow this fun a j y => by have := j.val_lt; rw [fl_at, if_pos (by omega)]; rfl
def mixed (t u : Fin 5) (v : Fin 5 → F2) : Fin 5 → F2 := fun a => v a + if a = t then v u else 0
theorem After.mix (h : After rows keys env n D x S) (t u : Fin 5) (ne : t ≠ u) :
    After rows keys env (n + 64) D (mix x t u) fun y => layer (mixed t u) (S y) := by
  have : t.val ≠ u.val := Fin.val_ne_of_ne ne
  have := inplace (step := fun x i => addAt x (64 * t + i) x.2[64 * u + i]!) (fun i y => fl (S y) (64 * u + i)) (64 * t) 64
    (by omega) h.wf h.flat fun i hi z w _ f => .inr ⟨_, D, le_rfl, rfl, f _ (by omega) (by omega)⟩
  refine h.grow this fun a j y => ?_
  have := j.val_lt
  rw [fl_at]
  by_cases c : a = t
  · subst c; rw [if_pos (by omega), Nat.add_sub_cancel_left, fl_at]; simp [layer, mixed, Ascon.column]
  · have : a.val ≠ t.val := Fin.val_ne_of_ne c
    rw [if_neg (by omega)]; simp [layer, mixed, Ascon.column, c]
theorem After.linear (h : After rows keys env n D x S) : After rows keys env (n + 2 * 320) D (linear x) fun y => Ascon.lin (S y) := by
  rw [Bytes.linear]
  refine h.grow ((build (c := 2) (fun _ => []) h.wf (G := fun i y => fl (Ascon.lin (S y)) i) fun i hi z g => ?_).imp_left
    (·.mono le_rfl)) fun _ _ _ => fl_at ..
  have f := (h.flat.mono g.pre).2
  obtain ⟨g1, v1⟩ := (f i hi).xor g.wf (f (64 * (i / 64) + (i % 64 + (Ascon.turns (.ofNat 5 (i / 64))).1.val) % 64) (by omega))
  obtain ⟨g2, v2⟩ := v1.xor g1.wf
    ((f (64 * (i / 64) + (i % 64 + (Ascon.turns (.ofNat 5 (i / 64))).2.val) % 64) (by omega)).mono g1.pre)
  refine ⟨_, rfl, g1.trans g2, (by simpa only [max_self] using v2 : Has _ _ _ D _).congr fun y => ?_⟩
  obtain ⟨a, j, rfl⟩ := split320 hi
  have := j.val_lt
  rw [show (64 * a + j.val) / 64 = a by omega, show (64 * a + j.val) % 64 = j.val by omega, ← ZMod.val_add, ← ZMod.val_add]
  simp [fl_at, Ascon.lin, Ascon.spread]
end Vrf.Transparency.Bytes.Gates
