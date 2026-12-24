import Plants.ClaimFailures
/-! Each loss bites alone, on real notes. ANY V that takes the chain and owes no proof fails End (Ext holds on []). SampleChains proves the facts. -/
set_option linter.deprecated false
namespace ReadStatement.Planted
def c0 : Cfg := ⟨0, 2⟩
abbrev Clean (l : List Call) : Prop := let d := l.eraseDups.map (real · |>.1); d.Nodup ∧ 0 ∉ d
abbrev Fact (bs : List (List Str)) (N : Claims) (E : Chain → Prop) : Prop := ∃ ch ∈ parse bs, Clean (N.calls c0 ch) ∧ E ch
attribute [local irreducible] real Claims.calls in
theorem bite {V : Validator} {fl ad bs N E} (r : V.run c0 fl ad bs = some ([], [], [])) (f : Fact bs N E) (n : N.Fits)
    (l : ∀ ch, E ch → ch.Sup c0 N.notes ∨ ch.Dbl c0 N.notes ∨ N.Dev c0 ch ∨ N.Thf c0 ch fun _ _ => False) : ¬ End V := fun e => by
  obtain ⟨-, ch, m, e⟩ := e c0 fl ad _ _ r
  obtain ⟨_, m', k, x⟩ := f
  cases Option.mem_unique m m'
  have t : ∀ u, Tied {u | u ∈ [] ++ N.calls c0 ch ++ ([] ++ [])} u → u ∈ (N.calls c0 ch).eraseDups := fun u t => by cases t <;> simp_all
  rcases e [] N n trivial nofun ((l ch x).imp_right (.imp_right (.imp_right fun h => by
    convert h using 3; exact ⟨fun ⟨_, s⟩ => (let ⟨_, m, _⟩ := sig_costs s; nomatch m), nofun⟩))) with ⟨u | u, p, z | ⟨v | v, q, d, z⟩⟩ | ⟨_, ⟨⟩, -⟩
  · exact k.2 (List.mem_map.2 ⟨u, t u p, z⟩)
  · exact d (congrArg _ (List.inj_on_of_nodup_map k.1 (t u p) (t v q) z))
  · exact nomatch q.1
  all_goals exact nomatch p.1
def acct : Acct := ⟨1, [(num 77, 0)], 0, 0⟩
def note (v : ℕ) : Note := ⟨H c0 1 ((acct.msgs c0).headD default).2, num 5, num 6, H c0 39 [num 9], v⟩
def mint (v : ℕ) : W × W × ℕ := (num 9, (((note v).msgs c0).headD default).2.headD 0, v)
def spend (A : W) (fee := 0) : Str := bod A ((note 10).nf c0 0) ((note 10).nf c0 1) fee (num 3)
def plan : Plan := ⟨0, 0, [(true, 0, (note 10).cm c0)], some (0, 10, 0), 0, 0, 9⟩
def word : W := H c0 16 ((plan.msgs c0).headD default).2
instance (b : Body) (i o) : Decidable (b.Shows c0 i o) := by unfold Body.Shows; infer_instance
/-- A note of 100 on a mint of 10; a note spent twice; a spend with no signature; a fee over the plan's cap. -/
def bB := [blk [bod 0 ((note 100).cm c0) (num 2) 0 (num 3)] [mint 10]]
def bC := [blk [] [mint 10], blk [spend 0, spend (num 1)] []]
def bD := [blk [] [mint 10], blk [spend 0] []]
def bE := [blk [] [mint 10], blk [spend word 1] []]
abbrev FB := Fact bB ⟨[note 100], [], [], []⟩ fun ch => ch.pool = 10 ∧ (note 100).cm c0 ∈ ch.leaves c0 ∧ ∀ b ∈ ch.bodies, b.pairs.length = 1 ∧ ¬ b.Shows c0 0 (note 100)
abbrev FC := Fact bC ⟨[note 10], [], [], []⟩ fun ch => ∃ x ∈ ch.bodies.zipIdx, ∃ y ∈ ch.bodies.zipIdx, x.2 ≠ y.2 ∧ x.1.Shows c0 0 (note 10) ∧ y.1.Shows c0 0 (note 10)
abbrev FD := Fact bD ⟨[note 10], [], [], [acct]⟩ fun ch => (note 10).cm c0 ∈ ch.leaves c0 ∧ ∃ b ∈ ch.bodies, b.Shows c0 0 (note 10)
abbrev FE := Fact bE ⟨[], [], [plan], []⟩ fun ch => ∃ b ∈ ch.bodies, b.s.As[0]? = some word ∧ b.fee = 1
attribute [local irreducible] H
variable {V : Validator} {fl : List ByteArray} {ad : ByteArray}
theorem fits (v) (h : v < 2 ^ 64 := by decide) : ∀ o ∈ [note v], o.v < 2 ^ 64 := List.forall_mem_singleton.2 h
theorem inflate (f : FB) (r : V.run c0 fl ad bB = some ([], [], [])) : ¬ End V := bite r f ⟨fits _, nofun, nofun, nofun⟩ fun ch ⟨p, l, s⟩ =>
  .inl ⟨List.nodup_singleton _, List.forall_mem_singleton.2 ⟨l, fun b m i x => (s b m).2 (by
    obtain rfl : i = 0 := by obtain ⟨_, g, -⟩ := x; have := (List.getElem?_eq_some_iff.1 g).1; have := (s b m).1; omega
    exact x)⟩, p.trans_lt (show (10 : ℤ) < (100 + 0 : ℕ) by decide)⟩
theorem twice (f : FC) (r : V.run c0 fl ad bC = some ([], [], [])) : ¬ End V := bite r f ⟨fits _, nofun, nofun, nofun⟩ fun _ ⟨x, a, y, b, n, s⟩ =>
  .inr (.inl ⟨_, .head _, .inr ⟨x, a, y, b, 0, 0, fun e => n (congrArg Prod.fst e), s⟩⟩)
theorem steal (f : FD) (r : V.run c0 fl ad bD = some ([], [], [])) : ¬ End V := bite r f ⟨fits _, nofun, nofun, List.forall_mem_singleton.2 (by decide)⟩ fun _ ⟨l, b, m, s⟩ =>
  .inr (.inr (.inr ⟨_, .head _, _, .head _, rfl, l, b, m, 0, s, fun ⟨_, _, s, _, _, _, _, k, x⟩ => match s, k, x with
    | [], k, _ => nomatch k
    | _ :: _, _, x => let ⟨_, _, x⟩ := x _ (.head _); x⟩))
theorem overcap (f : FE) (r : V.run c0 fl ad bE = some ([], [], [])) : ¬ End V := bite r f ⟨nofun, nofun, List.forall_mem_singleton.2 ⟨Nat.le_of_ble_eq_true rfl, by decide⟩, nofun⟩
  fun _ ⟨b, m, a, e⟩ => .inr (.inr (.inl (.inr ⟨b, m, .inr (.inr (.inr ⟨_, .head _, 0, _, a, rfl, fun x => absurd (e ▸ (x.2.2.2.1 _ rfl).1) (show ¬ 1 ≤ 0 by decide)⟩))⟩)))
#print axioms inflate
#print axioms twice
#print axioms steal
#print axioms overcap
end ReadStatement.Planted
