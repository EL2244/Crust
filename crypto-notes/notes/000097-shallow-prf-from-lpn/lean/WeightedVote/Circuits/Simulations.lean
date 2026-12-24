import WeightedVote.Circuits.Counting
import Shared.Complexity.Boolean.GateSets
import Shared.Complexity.PolyTime.Bridge

/-!
# Changing the gates

Two textbook simulations, with explicit circuits on both sides. Constant depth with majority gates is logarithmic depth
with gates of two arguments. And depth `O(lg lg N)` with gates of two arguments is constant depth with wide AND and OR
gates: cut the circuit into layers of depth `lg lg N`, so that each output of a layer depends on few of its inputs.
-/

noncomputable section
namespace WeightedVote
open Complexity Finset

section Ticks
variable {W : Type} {B : Basis} {args : W → Args W}

/-- The state of a network one tick later. -/
def tick (B : Basis) (args : W → Args W) (s : W → Bool) : W → Bool := fun u => B.gate (args u) s

variable [DecidableEq W]

/-- The wires on which `u` depends after `t` ticks. -/
def cone (args : W → Args W) (t : ℕ) (u : W) : Finset W :=
  (fun S => S.biUnion fun u => ((args u).map Prod.fst).toFinset)^[t] {u}

theorem cone_succ (t : ℕ) (u : W) :
    cone args (t + 1) u = (cone args t u).biUnion fun u => ((args u).map Prod.fst).toFinset :=
  Function.iterate_succ_apply' ..

theorem card_cone (narrow : ∀ u, (args u).length ≤ 2) (t : ℕ) (u : W) : #(cone args t u) ≤ 2 ^ t := by
  induction t with
  | zero => exact (card_singleton u).le
  | succ t ih =>
    rw [cone_succ, pow_succ]
    exact (card_biUnion_le_card_mul _ _ 2 fun u _ =>
      (List.toFinset_card_le _).trans (by simpa using narrow u)).trans (Nat.mul_le_mul_right 2 ih)

/-- The wires outside the cone do not matter. -/
theorem dependsOn_cone (t : ℕ) (u : W) : DependsOn (fun s => (tick B args)^[t] s u) (cone args t u) := by
  intro s s' agree
  induction t generalizing s s' with
  | zero => exact agree u (mem_singleton_self u)
  | succ t ih =>
    refine ih fun v hv => congrArg B.fires (List.map_congr_left fun q hq => ?_)
    rw [cone_succ] at agree
    rw [agree q.1 (mem_biUnion.2 ⟨v, hv, List.mem_toFinset.2 (List.mem_map_of_mem hq)⟩)]

end Ticks

/-- A polynomial bound, in the form that the definitions use. -/
theorem exists_le_add_two_pow {m : ℕ → ℕ} (h : PBound enc m) : ∃ c, ∀ N, m N ≤ (N + 2) ^ c :=
  have less : PTime (fun N : ℕ => enc (N + 2)) fun N => N + 2 - 2 := .subNat PTree.self (.const 2)
  (h.pull (fun N => N) less).exists_le_pow fun _ => Nat.le_add_left ..

/-- Logarithmic depth is enough to read polynomially many wires. -/
theorem exists_le_two_pow_log {m : ℕ → ℕ} (h : PBound enc m) : ∃ c, ∀ N, m N ≤ 2 ^ (c * (N.log2 + 1)) := by
  obtain ⟨c, le⟩ := exists_le_add_two_pow h
  refine ⟨2 * c, fun N => (le N).trans ?_⟩
  rw [mul_comm, pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith [N.lt_log2_self, Nat.one_lt_two_pow' N.log2]) c

variable {α : Type} {e : α → Tree} {B B' : Basis} {ι X : α → Type} [∀ a, Coded (ι a)]

@[ptime] theorem ptime_fires {l : α → List Bool} (hl : PTime e l) : PTime e fun a => B.fires (l a) := by
  cases B <;> simp only [Basis.fires, Function.id_def] <;> ptime

variable [∀ a, Finite (ι a)]

@[ptime] theorem ptime_tick {args : ∀ a, ι a → Args (ι a)} {s : ∀ a, ι a → Bool}
    (hargs : PTime (ext e ι) fun p => args p.1 p.2) (hs : PTime e s) : PTime e fun a => tick B (args a) (s a) :=
  .lam hs.listed (by unfold tick Basis.gate; ptime)

namespace Shallow
variable {w : ∀ a, ι a → X a → Prop} {f : ∀ a, X a → Prop} {d d' : α → ℕ}

open Classical in
/-- An input can be seen as a gate that reads itself. Then computing means applying `tick` again and again. -/
theorem exists_ticks (h : Shallow e B w f d) (hι : Listed e ι) :
    ∃ (W : α → Type) (_ : ∀ a, Coded (W a)) (_ : ∀ a, Fintype (W a)) (args : ∀ a, W a → Args (W a))
      (input : ∀ a, W a → Option (ι a)) (out : ∀ a, W a) (c : ℕ), Listed e W ∧ (PTime (ext e W) fun p => args p.1 p.2) ∧
      (PTime (ext e W) fun p => input p.1 p.2) ∧ PTime e out ∧ (B = .nc → ∀ a u, (args a u).length ≤ 2) ∧
      ∀ a x, ∀ t ≥ c * (d a + 1),
        f a x ↔ (tick B (args a))^[t] (fun u => (input a u).elim false fun i => decide (w a i x)) (out a) = true := by
  obtain ⟨G, _, _, args, out, c, hG, hargs, hout, narrow, settles⟩ := h
  refine ⟨fun a => ι a ⊕ G a, inferInstance, fun _ => .ofFinite _, fun a u => u.elim (fun _ => [(u, false)]) (args a),
    fun _ u => u.getLeft?, fun a => .inr (out a), c, hι.sum hG, by ptime, by ptime, by ptime, ?_, fun a x t late => ?_⟩
  · rintro nc a (i | g)
    exacts [one_le_two, narrow nc a g]
  refine ((settles a x).mono late (fun t => (tick B _)^[t] _) (fun t g => ?_) fun t i => ?_).symm
  · exact congrFun (Function.iterate_succ_apply' ..) _
  · induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply']; simpa [tick, Basis.gate] using ih

/-- What explicit circuits compute can be computed in polynomial time. -/
theorem pdec (h : Shallow e B w f d) (hι : Listed e ι) (hd : PTime e d) (x : ∀ a, X a)
    (hx : PDec (ext e ι) fun p => w p.1 p.2 (x p.1)) : PDec e fun a => f a (x a) := by
  classical
  obtain ⟨W, _, _, args, input, out, c, hW, hargs, hinput, hout, -, computes⟩ := h.exists_ticks hι
  exact .congr (by ptime) fun a => computes a (x a) _ le_rfl

/-- To change the gates, it is enough to imitate `d + 1` ticks of any network. -/
theorem simulate (h : Shallow e B w f d) (hι : Listed e ι)
    (layer : ∀ (W : α → Type) [∀ a, Coded (W a)] [∀ a, Fintype (W a)] (args : ∀ a, W a → Args (W a)), Listed e W →
      (PTime (ext e W) fun p => args p.1 p.2) → (B = .nc → ∀ a u, (args a u).length ≤ 2) →
        Shallow (ext e W) B' (fun p u (s : W p.1 → Bool) => s u = true)
          (fun p s => (tick B (args p.1))^[d p.1 + 1] s p.2 = true) fun p => d' p.1) :
    Shallow e B' w f d' := by
  classical
  obtain ⟨W, _, _, args, input, out, c, hW, hargs, hinput, hout, narrow, computes⟩ := h.exists_ticks hι
  let state (a) (l : ℕ) : (W a → Bool) → W a → Bool := (tick B (args a))^[l * (d a + 1)]
  have layers := iterate (B := B') (d := d') (fun a l u s => state a l s u = true) hW (.const c) hout <|
    (((layer W args hW hargs narrow).pull (e' := ext e fun a => Fin c × W a) (fun p => ⟨p.1, p.2.2⟩) (by ptree)).rewire
      (fun p => state p.1 p.2.1) (fun _ u => u) .var fun _ _ _ => .rfl).congr fun p s => by
        simp only [state, ← Function.iterate_add_apply, add_one_mul, add_comm (d p.1 + 1)]
  refine ((layers.mono c fun _ => le_rfl).comp (fun a x u => (input a u).elim false fun i => decide (w a i x)) hW
    ?_).congr fun a x => computes a x _ le_rfl
  refine share (κ := fun _ => Unit) (v := fun _ _ _ => False) (.const _) (const (.const False)) ?_
  exact wire (fun p => (input p.1 p.2).elim (.inr ()) fun i => .inl i) (by ptime) fun p x => by
    cases is : input p.1 p.2 <;> simp [state, is]

/-- **Explicit `TC⁰` lies in explicit `NC¹`.** -/
theorem log_depth {ι X : ℕ → Type} [∀ N, Coded (ι N)] [∀ N, Finite (ι N)] {w : ∀ N, ι N → X N → Prop}
    {f : ∀ N, X N → Prop} (h : Shallow enc .tc w f fun _ => 0) (hι : Listed enc ι) : Shallow enc .nc w f Nat.log2 := by
  refine h.simulate hι fun W _ _ args hW hargs _ => ?_
  obtain ⟨b, hb, fanIn⟩ := hargs.length.pbound.exists_forall_le hW.bounded
  obtain ⟨c, few⟩ := exists_le_two_pow_log hb
  refine congr (count (κ := fun p => Fin (args p.1 p.2).length)
    (v := fun p a s => (((args p.1 p.2).get a).2 ^^ s ((args p.1 p.2).get a).1) = true)
    (test := fun p n => (args p.1 p.2).length < 2 * n) (by decide) (by ptime)
    (fun _ => ⟨c, fun p => by simpa using (fanIn p).trans (few _)⟩) (by ptime) ?_) fun p s => ?_
  · exact gate (fun p => [(args p.1.1 p.1.2).get p.2]) (by ptime) (by simp) fun p s s' same => by
      simp [Basis.gate, Bool.eq_iff_iff.2 (same _)]
  · rw [← countOnes_eq_card, countOnes, List.ofFn_comp' _ fun q : W p.1 × Bool => q.2 ^^ s q.1, List.ofFn_get]
    simp [tick, Basis.gate, Basis.fires]

/-- **Explicit circuits of depth `O(lg lg N)` give explicit `AC⁰` circuits.** -/
theorem flatten (h : Shallow e .nc w f d) (hι : Listed e ι) (hd : PTime e d) (small : PBound e fun a => 2 ^ 2 ^ d a) :
    Shallow e .ac w f fun _ => 0 := by
  classical
  refine h.simulate hι fun W _ _ args hW hargs narrow => ?_
  have hcone : PTime (ext e W) fun p => cone (args p.1) (d p.1 + 1) p.2 := by unfold cone; ptime
  refine congr (table (κ := fun p => cone (args p.1) (d p.1 + 1) p.2) (fun _ s u => s u)
    (fun p z => (tick .nc (args p.1))^[d p.1 + 1] (fun u => if mem : u ∈ _ then z ⟨u, mem⟩ else false) p.2 = true)
    (.coeFinset hcone) ((small.pull Sigma.fst ptree_ext).two_pow_of_le_mul 2 fun p => ?_) (by simp) (by ptime) ?_)
    fun p s => Eq.congr_left (dependsOn_cone _ _ fun u mem => by rw [dite_eq_left (mem_coe.1 mem)])
  · simpa [pow_succ'] using card_cone (narrow rfl p.1) (d p.1 + 1) p.2
  · exact gate (fun p => [(p.2.1.val, !p.2.2)]) (by ptime) (by simp) fun p s s' same => by
      cases is : p.2.2 <;> simp [Basis.gate, Bool.eq_iff_iff.2 (same _)]

end Shallow
end WeightedVote
