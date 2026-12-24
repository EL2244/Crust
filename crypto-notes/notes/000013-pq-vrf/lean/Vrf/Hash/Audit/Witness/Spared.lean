import Vrf.Hash.Audit.Proof.Spared
import Vrf.Hash.Audit.Witness.Salted
/-! # Bias under the hashed salt, with free narrow trees: pins, and the price of one try -/
noncomputable section
namespace Vrf.Hash.Audit.Salted
open Classical Common Vrf.Core Vrf.Hash.Bias.Witness
open Quantum.Textbook (pr)

/-- Only the nodes of narrow trees are left out of w, and the claims have the stated terms. -/
def SparedWired : Prop := (∀ (X Msg : Type) k (e : Pt k Node Msg ↪ X),
    (∀ p, outside e (e (.wide p)) = true) ∧ (∀ v, outside e (e (.heads v)) = true) ∧
    (∀ s a y, outside e (e (.narrow s a y)) = false) ∧ ∀ x, x ∉ Set.range e → outside e x = true) ∧
  (Spared ↔ ∀ (X Msg : Type) [Fintype Msg] k (e : Pt k Node Msg ↪ X) (n : ℕ) W (ε : ℝ) A (q w : ℕ), 0 ≤ ε →
    (∀ pk, ¬ W pk [] ∧ pr (unif (k.Pos × Msg → Node)) (fun f => ∃ l, W pk l ∧ ∀ z ∈ l, f z.1 = z.2) ≤ ε) →
    Law.Calls All A q → Law.Calls (outside e) A w →
    let N : ℝ := q + 2 ^ (k.h + 2) + n * (k.L + k.h + 2) + 2 * k.h + 4
    shows e (scheme e fun v => oracle e (.heads v)).verify W (n := n) (rom X) A ≤
      (w + 1 + n * (k.L + 2)) * ε + N / 2 ^ 128 + (2 ^ k.h + 2) * N ^ 2 / 2 ^ 256) ∧
  (SparedPage ↔ ∀ (X Msg : Type) [Fintype Msg] (e : Pt (.table 20 (by decide)) Node Msg ↪ X) W (ε : ℝ) A (q w : ℕ), 0 ≤ ε →
    (∀ pk, ¬ W pk [] ∧ pr (unif ((Fin (2 ^ 20) × Fin 1) × Msg → Node)) (fun f => ∃ l, W pk l ∧ ∀ z ∈ l, f z.1 = z.2) ≤ ε) →
    Law.Calls All A q → Law.Calls (outside e) A w → q ≤ 2 ^ 99 →
    shows e (scheme e fun v => oracle e (.heads v)).verify W (n := 1) (rom X) A ≤ (w + 4) * ε + 1 / 2 ^ 27)
/-- One try of an owner: a new head at p, the salt, the whole tree under it, and the output. -/
def attempt {X Msg : Type} {k : Kind} (e : Pt k Node Msg ↪ X) (ρ : Str k.own) (v : k.Heads) (p : k.Pos) (x : Str k.size) (m : Msg) :
    Prog X (Nodes X) Node := do
  let y ← head (oracle e) ρ p x; let v := Function.update v p.1 y
  let pk ← oracle e (.heads v) >>= audit (oracle e) ρ v; output (oracle e) pk p x m
/-- A try has L + 2 calls outside the trees at each height, which is three for a table. At 2^20 slots and ε = 1/1,000 the
bound for one try is below 1/100, where that of `Fair` is above 4,000. -/
def OneTry : Prop := (∀ (X Msg : Type) k (e : Pt k Node Msg ↪ X) ρ v p x m,
    Law.Calls (outside e) (attempt e ρ v p x m) (k.L + 2)) ∧
  ((3 + 4) * (1 / 1000) + 1 / 2 ^ 27 : ℝ) < 1 / 100 ∧ (4000 : ℝ) < 2 ^ (20 + 2) * (1 / 1000)
/-- An owner with one slot: it hashes the head at p, leaves the other heads as they are, and shows one proof. -/
def single {X Msg : Type} {k : Kind} (e : Pt k Node Msg ↪ X) (ρ : Str k.own) (v : k.Heads) (p : k.Pos) (x : Str k.size) (m : Msg) :
    Prog X (Nodes X) (Str k.own × k.Heads × Claims k Msg 1) := do
  let y ← head (oracle e) ρ p x; let v := Function.update v p.1 y
  let salt ← oracle e (.heads v)
  (fun π => (ρ, v, fun _ => ((p, m), x, π))) <$> path (th (oracle e) salt) join k.h v p.1
/-- That owner's proof is always accepted. At 2^20 slots it meets the premises with two calls outside the trees, and shows an
output whose first byte is 0 with chance below 1/40. -/
def OneSlot : Prop := (∀ (X Msg : Type) k (e : Pt k Node Msg ↪ X) ρ v p x m,
    shows e (hashed e).verify (fun _ l => l.map (·.1) = [(p, m)]) (rom X) (single e ρ v p x m) = 1 ∧
    Law.Calls (outside e) (single e ρ v p x m) (k.L + 1) ∧ Law.Calls All (single e ρ v p x m) (k.L + 1 + 2 * 2 ^ k.h)) ∧
  ∀ (X Msg : Type) [Fintype Msg] (e : Pt (.table 20 (by decide)) Node Msg ↪ X) ρ v p x m,
    shows e (hashed e).verify (fun _ l => ∃ y : Node, y 0 = 0 ∧ l = [((p, m), y)]) (rom X) (single e ρ v p x m) < 1 / 40
theorem sparedWired : SparedWired := ⟨fun _ _ _ e => ⟨outside_wide e, outside_heads e, outside_narrow e,
  fun _ n => decide_eq_true fun ⟨_, _, _, t⟩ => n ⟨_, t⟩⟩, .rfl, .rfl⟩
theorem oneTry : OneTry := by
  refine ⟨fun X Msg k e ρ v p x m => ?_, by norm_num, by norm_num⟩
  let C := Cost.calls (Nodes X) (outside e)
  have o x : C.le (oracle e x) 1 := calls_call (R := Nodes X) (outside e) (e x)
  exact calls_seq (cost_head C o ..) fun y => calls_seq (a := 1 + 0) (b := 1) (calls_seq (o _) fun s => outside_audit e ..) fun _ => o _
theorem single_calls {X Msg : Type} {k} (e : Pt k Node Msg ↪ X) (ρ v p x m) :
    Law.Calls (outside e) (single e ρ v p x m) (k.L + 1) ∧ Law.Calls All (single e ρ v p x m) (k.L + 1 + 2 * 2 ^ k.h) := by
  constructor
  · let C := Cost.calls (Nodes X) (outside e)
    have o x : C.le (oracle e x) 1 := calls_call (R := Nodes X) (outside e) (e x)
    have t s a x : C.le (th (oracle e) s a x) 0 := C.map _ ⟨by rw [outside_narrow]; rfl, fun _ => trivial⟩
    exact calls_seq (cost_head C o ..) fun y => calls_seq (a := 1) (b := 0) (o _) fun s => C.map _
      (C.mono (C.siblings (par := par (th (oracle e) s) join k.h) (leaf := leaf (th (oracle e) s) k.h _) (a := 0) (b := 0)
        (fun _ _ _ _ => t ..) (fun _ => t ..) k.h _) (by omega))
  · let C := Cost.calls (Nodes X) All
    have o x : C.le (oracle e x) 1 := calls_call (R := Nodes X) All (e x)
    have t s a x : C.le (th (oracle e) s a x) 1 := C.map _ (o _)
    have : 2 ^ k.h - 1 ≤ 2 ^ k.h := Nat.sub_le ..
    rw [add_assoc]
    exact calls_seq (cost_head C o ..) fun y => calls_seq (a := 1) (b := 2 * 2 ^ k.h) (o _) fun s => C.map _
      (C.mono (C.siblings (par := par (th (oracle e) s) join k.h) (leaf := leaf (th (oracle e) s) k.h _) (a := 1) (b := 1)
        (fun _ _ _ _ => t ..) (fun _ => t ..) k.h _) (by omega))
theorem oneSlot : OneSlot := by
  refine ⟨fun X Msg k e ρ v p x m => ⟨Witness.rom_sure fun g => ?_, single_calls ..⟩, fun X Msg _ e ρ v p x m => ?_⟩
  · have H := sim_oracle e g
    let G p := g (e p)
    let v' : k.Heads := Function.update v p.1 (head (M := Id) G ρ p x)
    let π : k.Proof := (x, path (M := Id) (th (M := Id) G (G (.heads v'))) join k.h v' p.1)
    refine (fixed_shows e g _ _ (ρ := ρ) (v := v') (l := fun _ => ((p, m), π)) ?_).trans ?_
    · simp only [single, fixed_bind, show ∀ a b c, fixed g _ = _ from sim_head _ H, PMF.pure_bind, show ∀ a, fixed g _ = _ from H,
        fixed_map, show ∀ s a b, fixed g _ = _ from fun s => sim_path _ (sim_th _ H s) join k.h, PMF.pure_map]
      rfl
    refine all_shown (y := fun _ => output (M := Id) G _ p x m)
      (fun i => (fixed_verify e (fun v => oracle e (.heads v)) g ..).trans
        (congrArg _ (if_pos ((opens_iff ..).2 ⟨path_length .., ?_⟩)))) (by simp)
    refine Eq.trans ?_ (implied_path _ join k.h _ p.1)
    congr 1
    exact (Function.update_self p.1 (head (M := Id) G ρ p x) v).symm
  · have c := single_calls e ρ v p x m
    refine (sparedPage X Msg e _ (1 / 256) _ _ _ (by norm_num) (fun _ => ⟨nofun, ?_⟩) c.2 c.1 (by norm_num [Kind.L, Kind.h])).trans_lt
      (by norm_num [Kind.L])
    refine le_trans (le_of_le_of_eq (Bias.pr_mono _ ?_) (pr_point (p, m) fun y : Node => y 0 = 0)) (by rw [pr_zero])
    rintro f ⟨_, ⟨y, a, rfl⟩, t⟩
    exact (congrFun (t _ List.mem_cons_self) 0).trans a
end Vrf.Hash.Audit.Salted
