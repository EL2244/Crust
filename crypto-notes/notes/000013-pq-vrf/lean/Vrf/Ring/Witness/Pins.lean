import Vrf.Ring.Witness.Shared
import Vrf.Ring.Statement.Listed
import Vrf.Ring.Witness.AnyKey
import Vrf.Ring.Proof.Tree.Table
/-! Pins for dishonest keys beside honest members, for the count of values and for the trial game. -/
set_option linter.unusedSimpArgs false
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Function Vrf.Ideal Vrf.Nizk Scheme
open scoped ENNReal
theorem pr_pure (W : Ideal.World) (p : Prop) : W.Pr (fun _ => pure p) = if p then 1 else 0 := by
  rw [worldPr_eq, mean_congr _ (g' := fun _ => ind p) fun ω _ => by rw [lawWith_pure, mean_pure]]
  by_cases h : p <;> simp [ind, h]
variable {names lax deaf : Prop} {σ : PairSt → Bool}
/-- Asks for a proof on the member's ring, and hands it in with the message `m`. -/
def echo (m : Bool) : (pair names lax deaf σ).Crowd 1 Bool := fun pk =>
  (fun r : Option (Bool × Option (Bool × Bool)) => [⟨[pk 0], (), m, r.elim false (·.1), (r.bind (·.2)).getD (false, false)⟩]) <$>
    call (R := Two (Ask.Reply _) fun _ => Bool) (.inl (ask [pk 0]))
theorem echo_fits (m) : (echo m : (pair names lax deaf σ).Crowd 1 Bool).Fits (fun _ => true) 0 0 0 1 1 ∧
    ∀ a h v k, ¬ (echo m : (pair names lax deaf σ).Crowd 1 Bool).Fits (fun _ => true) a h v 0 k :=
  ⟨⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩,
    fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ => le_rfl⟩, fun _ _ _ _ h => absurd (h.prove fun _ => true).1 (Nat.not_succ_le_zero 0)⟩
/-- A replay under another message counts against a verifier that ignores the message, and a replay of the statement does not. -/
theorem echo_wins (m : Bool) : (pair names False True σ).real (crowded _ (echo m)) = if m then 1 else 0 := by
  rw [Scheme.real_eq]
  show (across fun ω k => mean (lawWith ((pair names False True σ).members ω k) _ _) _).toReal = _
  unfold crowded fresher echo
  simp only [serve_map, serve_call, forEach]
  have e (k) (g : List Bool) (T) : lawWith ((pair names False True σ).members (U := 1) () k)
      ((pair names False True σ).base (up (Prog.ret g))) T = .pure (g, T) := rfl
  have v (k) (s π T) : lawWith ((pair names False True σ).members (U := 1) () k)
      ((pair names False True σ).base ((pair names False True σ).verify s π)) T = .pure (decide (s.root ≠ []), T) := by
    erw [members_base, both_verify]; simp [PMF.pure_map]
  cases m <;> simp only [aside_unif, mean_lawWith_seq] <;> simp [across, Scheme.whole, verdict, passes, ind, lawWith_map, mean_lawWith_map, mean_lawWith_seq, lawWith_call, noting, beside, members_prove, members_value, members_base, both_verify, Calc.pure, PMF.pure_map, mean_map, mem_both, keys, vals] <;> simp [beside_up, e, v]
  · rw [mean_congr _ (g' := fun _ => 0) fun k _ => if_neg fun ⟨l, h, lt⟩ => by
      rcases l with _ | ⟨u, l⟩
      · simp at lt
      · exact h u List.mem_cons_self]
    simp
  · rw [mean_congr _ (g' := fun _ => 1) fun k _ => if_pos ⟨[_], fun u h => List.mem_singleton.1 h, by simp [Finset.filter_singleton]⟩]
    simp
/-- A surplus among some of the accepted proofs counts, though a further proof lists enough keys. -/
theorem surplus_part : (toy plain False True).surplus coin
    (.ret [sub [] true true, sub [true] true true] : Toy plain False True) = 1 := by
  simp [wrong, surplus, reaches, owned_eq, ownRun, accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept, mean_ask, mean_ret, ownerLaw, look, mean_bit, outputs, Labeller.present, pick_plain, Calc.pure, hitsAll, ind]
  iterate 2 rw [if_pos ⟨[_], List.cons_subset_cons _ (List.nil_subset _), by simp⟩]
  simp [two_real]
/-- One key under two names counts for nothing, and two keys have equal values with chance 1/2. -/
def named2 (t : Bool) : Bits' := .ask (.show true true) fun _ => .ask (.show t false) fun _ => .ask (.try true ()) fun y =>
  .ask (.try t ()) fun y' => .ret [⟨[true], (), y⟩, ⟨[false], (), y'⟩]
theorem names_pin : trial (.pure ()) equal (named2 true) = 0 ∧ trial (.pure ()) equal (named2 false) = 1 / 2 := by
  constructor <;> unfold named2 <;> simp [trial_eq, mean_ask, mean_ret, board, look, mean_bit, Board.Fair, equal, ind]
  rw [ENNReal.inv_two_add_inv_two]; norm_num
end Vrf.Ring.Witness
