import WalkOutflow
/-! The page's examples are runs of the model, and the model without rule V2 overspends. -/
namespace ThinSettlement.Example
open LedgerKernel ThinSettlement
/-- Tags name their slot, and a record is read as it stands. Every account starts in epoch 5. -/
def P : Par (Nat × Nat × Nat) (Nat × Nat × Nat) := ⟨fun _ => 5, fun _ => 16 * 729, fun a _ n => (a, n, 0), fun a _ n c => (a, n, c+1), fun _ _ _ r => r, fun _ _ _ _ r => r.1⟩
abbrev L (now : Nat) (l : List (Nat × (Nat × Nat × Nat) × Nat × Nat × Nat)) : Led (Nat × Nat × Nat) (Nat × Nat × Nat) :=
  ⟨now, fun e k => (l.find? fun y => y.1 = e ∧ y.2.1 = k).map (·.2.2)⟩
def start : St (Nat × Nat × Nat) (Nat × Nat × Nat) := ⟨⟨L 5 [], [], fun _ _ _ => False⟩, [], [], [], 0, 0⟩
theorem file (now l e k r) (h : now ≤ e) : Le (L now l) (L now (l ++ [(e, k, r)])) := by
  refine ⟨Nat.le_refl _, fun e' k' r' q => ?_, fun e' k' q => ?_⟩
  · simp only [List.find?_append, Option.map_eq_some_iff] at *
    obtain ⟨y, a, b⟩ := q; exact ⟨y, by rw [a]; rfl, b⟩
  · have : e ≠ e' := by simp only at q; omega
    simp [List.find?_append, this]
/-- Alice (account 0) receives 100 and pays 30 at (5,0). She pays 20 at (7,1), reserving four vouchers of 5,
and then 3 from a voucher to Bob, who pays 2 from that note at once. -/
theorem alice : Init start ∧ ∃ t, Star (Step P) start t ∧ t.outs = [(1, 2), (0, 3), (0, 20), (0, 30)] ∧ t.fund = 100 ∧ t.withdrawn = 52 ∧
    t.ex = [(1, 0, 0), (0, 1, 1), (0, 1, 0), (0, 0, 0)] := by
  refine ⟨⟨rfl, rfl, rfl, fun _ _ _ h => h, rfl, rfl, rfl⟩, _, .tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _)
      (.fund (notes := [(0, 0, 100)])))
      (.pay (notes := []) (out := 30) (.main (a := 0) (ep := 5) (n := 0) (r := (30, 0, 0)) (.init (g0 P 0) 0) ?_ ?_ rfl (file 5 [] 5 (0, 0, 0) (30, 0, 0) ?_) rfl rfl
        (.fact (.claim (q := 0) (v := 100) (.init (g0 P 0) 0) ?_ ?_)) ?_) ?_))
      (.grow (M := L 7 [(5, (0, 0, 0), 30, 0, 0)]) ⟨?_, fun _ _ _ h => h, fun _ _ _ => rfl⟩))
      (.pay (notes := []) (out := 20) (.main (a := 0) (ep := 7) (n := 1) (r := (20, 4, 5))
        (.keep (.keep (.keep (.init (g0 P 0) 0) rfl) rfl) rfl) ?_ ?_ rfl (file 7 _ 7 (0, 1, 0) (20, 4, 5) ?_) rfl rfl
        (.fact (.claim (q := 0) (v := 100) (.init (g0 P 0) 0) ?_ ?_)) ?_) ?_))
      .anchor)
      (.pay (notes := [(1, 1, 3)]) (out := 0) (.child (a := 0) (i := 0) (r := (3, 0, 0))
        (.new (.keep (.keep (.keep (.init (g0 P 0) 0) rfl) rfl) rfl) rfl) ?_ ?_ rfl (file 7 _ 7 (0, 1, 1) (3, 0, 0) ?_) rfl ?_
        (.fact (.claim (q := 0) (v := 100) (.init (g0 P 0) 0) ?_ ?_)) ?_) ?_))
      (.pay (notes := []) (out := 2) (.main (a := 1) (ep := 7) (n := 0) (r := (2, 0, 0))
        (.keep (.keep (.init (g0 P 1) 0) rfl) rfl) ?_ ?_ rfl (file 7 _ 7 (1, 0, 0) (2, 0, 0) ?_) rfl rfl
        (.received (new := [(1, 1, 3)]) (q := 1) (v := 3) (.head _) (.init (g0 P 1) 0) rfl (.head _)) ?_) ?_), rfl, rfl, rfl, rfl⟩
  all_goals first | decide | simp [start]
/-- Without Bob's payment: epoch 7 closes, a fact that charges 53, as with the four vouchers settled, is saved, and Alice pays her last 47.
The bounds of solvent and pool are attained. -/
theorem refund : ∃ t, Star (Step P) start t ∧ val 0 t.outs = 100 ∧ cr 0 t.log = 100 ∧ t.fund = 100 ∧ t.withdrawn = 100 ∧
    t.L = L 8 [(5, (0, 0, 0), 30, 0, 0), (7, (0, 1, 0), 20, 4, 5), (7, (0, 1, 1), 3, 0, 0), (8, (0, 2, 0), 47, 0, 0)] ∧
    t.outs = [(0, 47), (0, 3), (0, 20), (0, 30)] ∧ ∃ w c, t.facts 0 w c ∧ w.frm = g0 P 0 ∧ w.fr = ⟨8, 2⟩ ∧ w.D = 53 ∧ c.C = 100 := by
  refine ⟨_, .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _)
      (.fund (notes := [(0, 0, 100)])))
      (.pay (notes := []) (out := 30) (.main (a := 0) (ep := 5) (n := 0) (r := (30, 0, 0)) (.init (g0 P 0) 0) ?_ ?_ rfl (file 5 [] 5 (0, 0, 0) (30, 0, 0) ?_) rfl rfl
        (.fact (.claim (q := 0) (v := 100) (.init (g0 P 0) 0) ?_ ?_)) ?_) ?_))
      (.grow (M := L 7 [(5, (0, 0, 0), 30, 0, 0)]) ⟨?_, fun _ _ _ h => h, fun _ _ _ => rfl⟩))
      (.pay (notes := []) (out := 20) (.main (a := 0) (ep := 7) (n := 1) (r := (20, 4, 5))
        (.keep (.keep (.keep (.init (g0 P 0) 0) rfl) rfl) rfl) ?_ ?_ rfl (file 7 _ 7 (0, 1, 0) (20, 4, 5) ?_) rfl rfl
        (.fact (.claim (q := 0) (v := 100) (.init (g0 P 0) 0) ?_ ?_)) ?_) ?_))
      (.pay (notes := []) (out := 3) (.child (a := 0) (i := 0) (r := (3, 0, 0))
        (.new (.keep (.keep (.keep (.init (g0 P 0) 0) rfl) rfl) rfl) rfl) ?_ ?_ rfl (file 7 _ 7 (0, 1, 1) (3, 0, 0) ?_) rfl ?_
        (.fact (.claim (q := 0) (v := 100) (.init (g0 P 0) 0) ?_ ?_)) ?_) ?_))
      (.grow (M := L 8 [(5, (0, 0, 0), 30, 0, 0), (7, (0, 1, 0), 20, 4, 5), (7, (0, 1, 1), 3, 0, 0)]) ⟨?_, fun _ _ _ h => h, fun _ _ _ => rfl⟩))
      (.save (a := 0) (.claim (q := 0) (v := 100) (.keep (.settle (v := 0) (.settle (v := 0) (.settle (v := 0) (.settle (v := 3)
        (.new (.keep (.keep (.keep (.init (g0 P 0) 0) rfl) rfl) rfl) rfl) ?_ rfl) ?_ rfl) ?_ rfl) ?_ rfl) rfl) ?_ ?_)))
      (.pay (notes := []) (out := 47) (.main (a := 0) (ep := 8) (n := 2) (r := (47, 0, 0)) (.load (.inr ⟨rfl, rfl, rfl⟩)) ?_ ?_ rfl
        (file 8 _ 8 (0, 2, 0) (47, 0, 0) ?_) rfl rfl (.fact (.load (.inr ⟨rfl, rfl, rfl⟩))) ?_) ?_), rfl, rfl, rfl, rfl,
    rfl, rfl, _, _, .inr ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  all_goals first | decide | simp [start]
/-- The rule Join, on two saved facts. -/
theorem join {K R} {p : Par K R} {s a w c w' c'} (h : s.facts a w c) (h' : s.facts a w' c') : Der p s a w c' ∧
    (w.fr = w'.frm → Der p s a ⟨w.frm, w'.fr, w.D + w'.D, w.hold⟩ c ∧ Der p s a ⟨w.frm, w'.fr, w.D + w'.D, w'.hold⟩ c) ∧
    (c.hi ≤ c'.lo → Der p s a w ⟨c.lo, c'.hi, c.C + c'.C⟩) :=
  ⟨.mix (.load h) (.load h'), fun e => ⟨.cat1 (.load h) (.load h') e, .cat2 (.load h) (.load h') e⟩, .add (.load h) (.load h')⟩
/-- One link, which is missing or present, with its weights, against credits of 40. -/
def one (filed : Bool) (lo up : Nat) : View Nat Unit := ⟨fun s => if filed ∧ s = 0 then some (1, ()) else none, fun _ => lo, fun _ => up, 40⟩
/-- The link of Section A as a history: a record of 20 with vouchers, a voucher that pays 3, and the end of the epoch. -/
theorem history : let as := [.extend [] 20, .raise [()] () 3, .idle]
    History 0 (one false 0 40) as (one true 23 23) ∧ sm Lab.spent as = 23 ∧ sm (Lab.raised ()) as = 3 := by
  refine ⟨.cons (u := one true 20 40) (.extend (s' := 1) (x := ()) ⟨?_, ?_, ?_, ?_⟩ (.nil _) rfl rfl ?_ ?_)
    (.cons (u := one true 23 38) (.raise ⟨?_, ?_, ?_, ?_⟩ (.cons (s' := 1) rfl (.nil _)) ?_ ?_ ?_) (.cons (.idle ⟨?_, ?_, ?_, ?_⟩) (.nil _))), rfl, ?_⟩
  all_goals simp [one, sm, Lab.raised]
/-- The same link on the ledger: between 23 and 38 after the voucher, and 23 once the epoch has closed. -/
theorem weights : let l := [(7, (0, 1, 0), 20, 4, 5), (7, (0, 1, 1), 3, 0, 0)]; let y : Lk := ⟨1, 7, 1, 20, 4, 5⟩
    nx P 0 (L 7 l) ⟨7, 1⟩ = some (⟨7, 2⟩, y) ∧ lo P 0 (L 7 l) y = 23 ∧ up P 0 (L 7 l) y = 38 ∧ lo P 0 (L 8 l) y = 23 ∧ up P 0 (L 8 l) y = 23 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- The steps of the model, and one more: a main spend whose tag is already taken. -/
inductive NoV2 : St (Nat × Nat × Nat) (Nat × Nat × Nat) → St (Nat × Nat × Nat) (Nat × Nat × Nat) → Prop
  | step {s t} : Step P s t → NoV2 s t
  | again {s a ep n D h c cost C} : Der P s.toSnap a ⟨g0 P a, ⟨ep, n⟩, D, h⟩ c → ¬ ep < s.L.now → ep < P.stop a → (s.L.R ep (P.key a ep n)).isSome → Avail P s a C → D + cost ≤ C →
      NoV2 s {s with outs := (a, cost) :: s.outs, ex := (a, n, 0) :: s.ex}
theorem noV2_overspends : ∃ t, Star NoV2 start t ∧ cr 0 t.log < val 0 t.outs ∧ cnt (0, 0, 0) t.ex = 2 := by
  refine ⟨_, .tail (.tail (.tail (.refl _) (.step (.fund (notes := [(0, 0, 100)]))))
    (.step (.pay (notes := []) (out := 100) (.main (a := 0) (ep := 5) (n := 0) (r := (100, 0, 0)) (.init (g0 P 0) 0) ?_ ?_ rfl (file 5 [] 5 (0, 0, 0) (100, 0, 0) ?_) rfl rfl
      (.fact (.claim (q := 0) (v := 100) (.init (g0 P 0) 0) ?_ ?_)) ?_) ?_)))
    (.again (cost := 100) (.init (g0 P 0) 0) ?_ ?_ rfl (.fact (.claim (q := 0) (v := 100) (.init (g0 P 0) 0) ?_ ?_)) ?_), ?_⟩
  all_goals first | decide | simp [start]
#print axioms alice
#print axioms refund
#print axioms join
#print axioms history
#print axioms weights
#print axioms noV2_overspends
end ThinSettlement.Example
