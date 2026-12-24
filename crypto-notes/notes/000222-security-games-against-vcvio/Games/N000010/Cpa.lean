import Games.Layer.Cpa
import Games.N000010.Cca
/-! The game `Frm.Sec.cpa` of note 000010 compared with the standard IND-CPA game with one challenge. -/
open Sylvanite Classical Games.Rational
open Frm hiding run
namespace Games.N000010
variable {K Pb C M HX HY : Type}

/-- After the challenge `c`: the answer is false once anything is to be decrypted. -/
noncomputable def after (c : C) : Guesser HX HY C M → Dice HX (fun _ => HY) Bool
  | .ret g => .pure g
  | .ask (.inl x) k => .query x fun y => after c (k (.inl y))
  | .ask (.inr (.inl _)) _ => .pure false
  | .ask (.inr (.inr _)) k => after c (k (.inr (.inr c)))
  | .coin d k => roll (fun b => after c (k b)) (.pure false) d.atoms 1
/-- Up to the challenge: the messages and the rest of the run. -/
noncomputable def before (m₀ : M) : Guesser HX HY C M → Dice HX (fun _ => HY) (M × M × (C → Dice HX (fun _ => HY) Bool))
  | .ret g => .pure (m₀, m₀, fun _ => .pure g)
  | .ask (.inl x) k => .query x fun y => before m₀ (k (.inl y))
  | .ask (.inr (.inl _)) _ => .pure (m₀, m₀, fun _ => .pure false)
  | .ask (.inr (.inr q)) k => .pure (q.2, q.1, fun c => after c (k (.inr (.inr c))))
  | .coin d k => roll (fun b => before m₀ (k b)) (.pure (m₀, m₀, fun _ => .pure false)) d.atoms 1

variable (F : Alg K Pb C (Option M) HX HY) (enc : Pb → M → Prog HX HY C) (k₀ : Pb × K) (c₀ : C)
  (u : List HY) (hu : u ≠ []) (he : ∀ p m, Total (enc p m)) (k : K)

set_option quotPrecheck false
local notation "φ" => List.map fun e : HX × HY => (Sigma.mk e.1 e.2 : Σ _ : HX, HY)
local notation "O" => ro fun _ : HX => entry u hu
local notation "G" => Sec.cpa F.pub enc
local notation "won" => fun r : (Bool × List C × Option ((M × M) × C)) × Table HX HY => ENNReal.ofReal (ind (r.1.1 && !decide (Sec.Void G r.1.2.2 (· ∈ r.1.2.1))) : ℚ)
local notation "bit" => fun r : Bool × Log HX fun _ => HY => ENNReal.ofReal (ind r.1 : ℚ)
local notation "note" b:max B:max s:max τ:max => mean (run (lazy u) (via (Sec.oracles G F k b) B s) τ) won

theorem voided (q c) (l : List C) : Sec.Void G (some (q, c)) (· ∈ l) ↔ l ≠ [] :=
  ⟨fun ⟨_, _, _, _, _, m⟩ => List.ne_nil_of_mem m, fun h => let ⟨d, m⟩ := List.exists_mem_of_ne_nil _ h; ⟨q, c, d, rfl, trivial, m⟩⟩
theorem unasked (l : List C) : ¬ Sec.Void G none (· ∈ l) := nofun

theorem after_eq (b q c) (B : Guesser HX HY C M) (l τ) :
    (note b B (l, some (q, c)) τ) = if l = [] then Ex ((dice (after c B)).run O (φ τ)) bit else 0 := by
  have L := lazy_answers (x := True) (Q := HX) u hu
  induction B generalizing l τ with
  | ret g => by_cases h : l = [] <;> simp [via, run, mean_pure, after, dice, Comp.run, Rational.Ex_pure, voided, h, ind, -List.not_mem_nil]
  | ask x n ih =>
    rcases x with x | d | q' <;>
      simp only [via, Sec.oracles, Sec.once, Comp.call, Skel.Prog.map, Skel.Prog.bind, mean_run_bind, run, mean_bind, mean_pure, ih, after]
    · split
      · simp only [dice, Comp.run, Rational.Ex_bind]
        exact (L τ x fun r => Ex ((dice (after c (n (.inl r.1)))).run _ r.2) bit).eq trivial
      · exact mean_zero _
    · simp [mean_zero, dice, Comp.run, Rational.Ex_pure, ind]
  | coin d n ih =>
    simp only [via, run, mean_bind, ih, after]
    split
    · exact (roll_le (S := ⟨HX, _⟩) _ _ _ (fun b => after c (n b)) _ d).eq (.inr (Ex_false ..))
    · exact mean_zero _

include hu in
/-- Once something was decrypted, the bit does not matter. -/
theorem spoilt (b) (B : Guesser HX HY C M) (d l τ) : (note b B (d :: l, none) τ) = note false B (d :: l, none) τ := by
  induction B generalizing d l τ with
  | ret g => rfl
  | ask x n ih =>
    rcases x with x | d' | q' <;>
      simp only [via, Sec.oracles, Sec.once, Comp.call, Skel.Prog.map, Skel.Prog.bind, mean_run_bind, run, mean_bind, mean_pure, ih,
        after_eq F enc u hu, List.cons_ne_nil, if_false, mean_zero]
  | coin d n ih => simp only [via, run, mean_bind, ih]

/-- What the runs gain that decrypt before the challenge. -/
noncomputable def rest : Guesser HX HY C M → Table HX HY → ENNReal
  | .ret _, _ | .ask (.inr (.inr _)) _, _ => 0
  | .ask (.inl x) n, τ => mean (lazy u τ x) fun r => rest (n (.inl r.1)) r.2
  | .ask (.inr (.inl d)) n, τ => note false (.ask (.inr (.inl d)) n) ([], none) τ
  | .coin d n, τ => mean d fun b => rest (n b) τ

theorem mean_add {α : Type} (d : Skel.Dist α) (f g) : mean d (fun a => f a + g a) = mean d f + mean d g := by
  simp only [mean, mul_add, List.sum_map_add]

include he in
theorem before_eq (b m₀) (B : Guesser HX HY C M) (τ) :
    (note b B ([], none) τ) = (Ex ((dice (before m₀ B)).run O (φ τ)) fun o =>
      Ex (((cipher F enc k₀ c₀).encrypt (F.pub k) (if b then o.1.1 else o.1.2.1)).run O o.2) fun c => Ex ((dice (o.1.2.2 c.1)).run O c.2) bit) +
        rest F enc u k B τ := by
  have L := lazy_answers (x := True) (Q := HX) u hu
  induction B generalizing τ with
  | ret g => simp [via, run, mean_pure, before, dice, Comp.run, Rational.Ex_pure, unasked, Ex_const, rest, -List.not_mem_nil]
  | ask x n ih =>
    rcases x with x | d | q <;>
      simp only [via, Sec.oracles, Sec.once, Comp.call, Skel.Prog.map, Skel.Prog.bind, mean_run_bind, run, mean_bind, mean_pure, ih, before, rest,
        dice, Comp.run, Rational.Ex_bind, Rational.Ex_pure, after_eq F enc u hu, mean_add, spoilt F enc u hu k b, if_true, add_zero]
    · exact congrArg (· + _) ((L τ x fun r => Ex ((dice (before m₀ (n (.inl r.1)))).run _ r.2) _).eq trivial)
    · simp [ind, Ex_const]
    · refine Eq.trans ?_ ((toDice_plays _ c₀ _ (fun _ => he _ _) _ _ _ _ _ L τ _).eq trivial)
      cases b <;> rfl
  | coin d n ih =>
    simp only [via, run, mean_bind, ih, before, mean_add, rest]
    refine congrArg (· + _) ((roll_le (S := ⟨HX, _⟩) _ _ _ (fun b => before m₀ (n b)) _ d).eq (.inr ?_))
    simp [dice, Comp.run, Rational.Ex_pure, ind, Ex_const]

include he in
/-- An adversary of the note answers true as often as an adversary with dice in the standard game, up to a term that does not depend on
the bit. So the two have the same advantage. -/
theorem cpa_eq (hg : F.gen.mass = 1) (m₀) (B : Pb → Guesser HX HY C M) : ∃ r, ∀ b,
    ENNReal.ofReal ((Sec.cpa F.pub enc).single F u B b : ℚ) = rom (fun _ => entry u hu)
      ((cipher F enc k₀ c₀).cpa (fun p => dice (before m₀ (B p))) (fun t c => dice (t c)) b) true + r := by
  have L := lazy_answers (x := True) (Q := HX) u hu
  refine ⟨mean F.gen fun k => rest F enc u k (B (F.pub k)) [], fun b => ?_⟩
  simp only [apply_true, rom, Cipher.cpa, Rational.Ex_map, run_bind, Rational.Ex_bind]
  refine Eq.trans ?_ (congrArg (· + _) ((toDice_plays _ k₀ (.coin F.gen fun k => .ret (F.pub k, k))
    (fun _ => And.intro hg fun _ _ => trivial) _ _ _ _ _ L [] _).eq trivial))
  simp only [run, mean_bind, mean_pure, ← mean_add, Sec.single]
  refine (mean_eq _ _ fun _ => E_nonneg _ fun _ => ind_nonneg _).symm.trans (congrArg _ (funext fun k => ?_))
  refine Eq.trans ?_ (before_eq F enc k₀ c₀ u hu he k b m₀ _ [])
  rw [mean_eq _ _ fun _ => ind_nonneg _]
  simp only [Skel.Prog.out, E_map, E_bind, E_pure, E_run_map, id]

/-- After the challenge the budget of hash queries is kept. -/
theorem after_cost (c : C) (B : Guesser HX HY C M) (n) (h : B.Budget (Sum.elim (fun _ => 1) fun _ => 0) n) : (dice (after c B)).QBound n := by
  induction B generalizing n with
  | ret g => exact .pure _ _
  | ask x k ih =>
    rcases x with x | d | q
    · exact cost_query.2 ⟨h.1, fun y => ih _ _ (h.2 _)⟩
    · exact .pure _ _
    · exact ih _ _ (h.2 _)
  | coin d k ih => exact roll_cost (S := ⟨HX, _⟩) (fun b => after c (k b)) _ _ d.nn (fun p hp h0 => ih _ _ (h _ ⟨_, hp, h0⟩)) _

/-- So it is before. -/
theorem before_cost (m₀ : M) (B : Guesser HX HY C M) (n) (h : B.Budget (Sum.elim (fun _ => 1) fun _ => 0) n) : (dice (before m₀ B)).QBound n := by
  induction B generalizing n with
  | ret g => exact .pure _ _
  | ask x k ih =>
    rcases x with x | d | q
    exacts [cost_query.2 ⟨h.1, fun y => ih _ _ (h.2 _)⟩, .pure _ _, .pure _ _]
  | coin d k ih => exact roll_cost (S := ⟨HX, _⟩) (fun b => before m₀ (k b)) _ _ d.nn (fun p hp h0 => ih _ _ (h _ ⟨_, hp, h0⟩)) _

end Games.N000010
