import Vrf.Hash.Audit.Proof.Hashed
/-! Two openings of the narrow tree under the hashed salt. -/
noncomputable section
namespace Vrf.Hash.Audit.Salted
open Classical Common Vrf.Core Function
open scoped ENNReal
variable {X Msg : Type} {k : Kind} (e : Pt k Node Msg ↪ X)
abbrev Two' (k : Kind) := k.Heads × Fin (2 ^ k.h) × (Node × List Half) × Node × List Half
def both (s : Node) (r : Half) (a : Two' k) : Prog X (Nodes X) Prop := do
  let u ← accepts (th (oracle e) s) join k.h r a.2.1 a.2.2.1; let u' ← accepts (th (oracle e) s) join k.h r a.2.1 a.2.2.2
  pure (u ∧ u' ∧ a.2.2.1 ≠ a.2.2.2)
def twice (B : Prog X (Nodes X) (Two' k)) : Prog X (Nodes X) Prop := do
  let a ← B; let s ← oracle e (.heads a.1); both e s (← root (th (oracle e) s) join k.h a.1) a
def judge (a : Two' k) (K : Keys k) : Prog X (Nodes X) Prop :=
  if t : ∃ κ ∈ K, κ.1 = a.1 then both e t.choose.2.1 t.choose.2.2 a else pure False
def shown (B : Prog X (Nodes X) (Two' k)) := B >>= fun a => oracle e (.heads a.1) >>= fun _ => pure a
def given (B : Prog X (Nodes X) (Two' k)) := (shown e B).serve (give e) [] >>= fun r => judge e r.1 r.2
theorem twice_le (B) {E} (hE : Quantum.Tabled E All) : E.Pr (twice e B) ≤ E.Pr (given e B) := tabled_le hE fun g => by
  have H := sim_oracle e g
  rw [given, shown, serve_seq, twice]
  simp only [fixed_bind, PMF.bind_bind]
  rw [← fixed_served e g B []]
  simp only [PMF.bind_map, ← mean_ind_true, mean_bind]
  refine mean_mono _ fun ⟨a, K⟩ m => ?_
  obtain ⟨K', h, r, n⟩ := fixed_give e g (e (.heads a.1)) K
  have r := r (fixed_serve_inv (Inv := Right e g) (fun x K a y hy => by
    obtain ⟨K', h, b, -⟩ := fixed_give e g x K
    rw [h] at hy; cases (PMF.mem_support_pure_iff ..).1 hy; exact b a) B [] nofun _ m)
  have t := n a.1 rfl
  obtain ⟨r₁, r₂⟩ := r _ t.choose_spec.1
  simp only [comp, oracle, serve_seq, serve_call, serve_pure, fixed_bind, h, PMF.pure_bind, mean_pure, fixed_pure, judge, dif_pos t]
  rw [r₂, r₁, t.choose_spec.2, show fixed g (call _) = PMF.pure (g _) from rfl, PMF.pure_bind]
  erw [sim_root _ (sim_th _ H _), PMF.pure_bind]
  rfl
theorem judge_le (a K T) : mean (lawWith (ro fun _ => unif Node) (judge e a K) T) (fun r => ind r.1) ≤
    ind (Bad e K T) + (2 * (k.h + 1) : ℕ) * .ofReal (1 / 2 ^ 128) := by
  unfold judge; split
  swap; · exact (mean_pure ..).le.trans (ind_false.le.trans zero_le)
  rename_i t
  refine le_trans (mean_mono _ fun y hy => ind_mono fun w => (?_ : Bad e K y.2)) ?_
  · obtain ⟨u, hu, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨v, hv, hy⟩ := mem_lawWith_seq.1 hy
    obtain rfl := mem_lawWith_pure.1 hy
    obtain ⟨g, ag⟩ := agree_fill v.2
    exact .inr ⟨_, _, ⟨_, t.choose_spec.1⟩, split_of_opens (opens_of_accepts _ (at' e _) _ hu w.1 (run_le _ (r := v) _ hv) ag)
      (opens_of_accepts _ (at' e _) _ hv w.2.1 (fun _ _ h => h) ag) w.2.2⟩
  · refine mean_lawWith_le_calls (o := All) (Ψ := fun T => ind (Bad e K T)) (Inv := fun _ _ => True) (c := All)
      (n := 2 * (k.h + 1)) (fun _ _ _ _ _ _ _ => trivial) (fun x T _ _ _ => by simpa using bad_step e K x T) ?_ ?_ trivial <;>
    exact Law.calls_mono (calls_seq (calls_accepts (at' e _) _ ..) fun _ =>
        calls_seq (b := 0) (calls_accepts (at' e _) _ ..) fun _ => trivial) (by omega)
theorem twice_rom {B} {q : ℕ} (hB : Law.Calls All B q) :
    (rom X).Pr (twice e B) ≤ (q + 1) * (1 / 2 ^ 128 + (q + 1) / 2 ^ 256) + 2 * (k.h + 1) / 2 ^ 128 := by
  have hs : Law.Calls All (shown e B) (q + 1) := calls_seq hB fun _ => calls_seq (b := 0) (calls_call ..) fun _ => trivial
  refine (twice_le e B (tabled_rom X)).trans (Env.pr_le_ofReal _ (by positivity) ?_)
  rw [Env.law_true]
  refine (mean_pure ..).le.trans ((mean_lawWith_seq ..).le.trans ((mean_mono _ fun r _ => judge_le e r.1.1 r.1.2 r.2).trans ?_))
  rw [mean_add_const]
  refine (add_le_add_left ((mean_lawWith_serve ..).le.trans (mean_lawWith_le_calls (o := All) (c := All)
    (Ψ := fun u => ind (Bad e u.1 u.2)) (Inv := Inv e (q + 1)) (fun x u _ l i => give_inv e l i)
    (δ := .ofReal (1 / 2 ^ 128) + (q + 1 : ℕ) * (Fintype.card Node : ℝ≥0∞)⁻¹)
    (fun x u _ _ i => (give_le e i).trans_eq (by rw [Bool.toNat_true, Nat.cast_one, one_mul])) hs hs ⟨by simp [used], by simp⟩)) _).trans (le_of_eq ?_)
  rw [ind_neg (by simp), zero_add, ← ENNReal.ofReal_natCast (Fintype.card _), card_str, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; push_cast; ring
end Vrf.Hash.Audit.Salted
