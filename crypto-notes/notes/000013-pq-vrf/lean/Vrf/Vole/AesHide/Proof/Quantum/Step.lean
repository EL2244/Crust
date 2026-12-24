import Vrf.Vole.AesHide.Proof.Quantum.Tape
import Vrf.Qrom.Played
import Quantum.Lift.Proof.Ladder
/-! # One hidden move for each request, and kernels that are close -/
noncomputable section
namespace Vrf.Vole.Moves
open Classical Common Nizk Qrom Late
open scoped ENNReal
variable {G Z St Pf X Ω α : Type} {RG : G → Type} {V : Z → Type}

theorem calls_serve {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
    {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (hk : ∀ x s, Law.Calls o' (k x s) (o x).toNat) {p : Prog Q R α} {n : ℕ}
    (h : Law.Calls o p n) (s : σ) : Law.Calls o' (p.serve k s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw d f ih => exact fun b hb => ih b (h b hb) s
  | ask x f ih => exact lawCalls_mono (lawCalls_bind (hk x s) fun r => ih r.1 (h.2 _) r.2) (by have := h.1; omega)
theorem Reads.noDraw {a o : Z → Bool} {p : Prog Z V α} {j} (h : Reads a o p j) : NoDraw p := by
  induction p generalizing j with
  | ret a => trivial
  | draw d f ih => exact h.elim
  | ask x f ih => exact fun r => ih r (h.2.2 r)
def lift (z : Z) : Prog (Ask' G Z) (Ans' RG V X) (V z) := call (R := Ans' RG V X) (.inl (.inr z))
theorem reads_lift {p : Prog Z V α} {j} (h : Reads Qrom.all Qrom.all p j) :
    Reads oracle' hash' (p.via (lift (RG := RG) (X := X))) j := by
  induction p generalizing j with
  | ret a => trivial
  | draw d f ih => exact h.elim
  | ask x f ih => exact ⟨rfl, h.2.1, fun r => ih r (h.2.2 r)⟩
theorem Reads.calls {a o : Z → Bool} {p : Prog Z V α} {j} (h : Reads a o p j) : Law.Calls o p j := by
  induction p generalizing j with
  | ret a => trivial
  | draw d f ih => exact h.elim
  | ask x f ih => exact ⟨h.2.1, fun r => ih r (h.2.2 r)⟩
theorem calls_lift {p : Prog Z V α} {o : Ask' G Z → Bool} {k j} (ho : ∀ z, (o (.inl (.inr z))).toNat ≤ k) (h : Law.Calls Qrom.all p j) :
    Law.Calls o (p.via (lift (RG := RG) (X := X))) (k * j) :=
  Hop.calls_via h fun z => Hop.calls_call _ ((ho z).trans (Nat.mul_one k).ge)

variable [Group Ω] (side : Table RG) (tab : Ω → Table V) (ν : PMF (X × Ω))
theorem free_lift (p : Prog Z V α) (u : Ω) : lawWith (free side tab ν) (p.via lift) u = (fixed (tab u) p).map (·, u) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, u) a).symm
  | draw d f ih => exact (congrArg d.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x f ih => exact (PMF.pure_bind ..).trans (ih _)

variable (f : Ω → (z : Z) → Prog Z V (V z)) (uses : St → Prop) (L : St → X → Prog Z V (Option Pf × Ω)) (L₀ : St → Prog Z V (Option Pf × Ω))
/-- The desk as a player of the base game. It keeps the product of its own moves. -/
def wrap : (c : Ask G Z St Unit) → List (St × Option Pf) × Ω →
    Prog (Ask' G Z) (Ans' RG V X) (c.Reply RG V Pf × List (St × Option Pf) × Ω)
  | .other x, t => (·, t) <$> call (R := Ans' RG V X) (.inl (.inl x))
  | .hash z, t => (·, t) <$> (f t.2 z).via lift
  | .prove s _, t => (t.1.find? fun y => decide (y.1 = s)).elim
      ((fun y => (y.1, (s, y.1) :: t.1, y.2 * t.2)) <$> if uses s then
        call (R := Ans' RG V X) (.inr ()) >>= fun x => ((L s x).via (f t.2)).via lift else ((L₀ s).via (f t.2)).via lift)
      fun y => pure (y.2, t)
variable {tab f} (hf : ∀ ρ z, Reads Qrom.all Qrom.all (f ρ z) 1 ∧ ∀ u, val (tab u) (f ρ z) = tab (ρ * u) z)
include hf
theorem fixed_moved (ρ u) (p : Prog Z V α) : fixed (tab u) (p.via (f ρ)) = fixed (tab (ρ * u)) p :=
  Math.fixed_via _ _ _ (fun z => by rw [fixed_eq_val _ (Reads.noDraw (hf ρ z).1), (hf ρ z).2]) p
theorem wrap_eq [Fintype Ω] (p : Asker RG V St Unit Pf Prop) :
    (mean (unif Ω) fun u => mean (lawWith (free side tab ν) (Prod.fst <$> p.serve (wrap f uses L L₀) ([], 1)) u) fun r => ind r.1).toReal =
      wins side tab (fun s u => if uses s then ν.bind fun y => (fixed (tab (u * y.2)) (L s y.1)).map fun r => (r.1, r.2 * (u * y.2))
        else (fixed (tab u) (L₀ s)).map fun r => (r.1, r.2 * u)) p := by
  rw [wins, played, mean_bind]
  refine congrArg _ (mean_congr _ fun u _ => ?_)
  rw [lawWith_map, mean_map, mean_lawWith_serve]
  refine (through (fun t : (List (St × Option Pf) × Ω) × Ω => (t.1.1, t.1.2 * t.2)) (Inv := fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun x t _ ψ => ?_) p (fun r => ind r.1) _ trivial).trans (by rw [one_mul])
  cases x with
  | other x => simp only [under, wrap, stand, lawWith_map, lawWith_call, free, mean_map, mean_pure]; rfl
  | hash z =>
    simp only [under, wrap, stand, lawWith_map, free_lift, mean_map, mean_pure, fixed_eq_val _ (Reads.noDraw (hf _ z).1), (hf _ z).2]
  | prove s w =>
    simp only [under, wrap, stand]
    cases t.1.1.find? fun y => decide (y.1 = s) with
    | some y => simp only [Option.elim, mean_map]; exact (mean_pure ..).trans (mean_pure ..).symm
    | none =>
      simp only [Option.elim, lawWith_map, mean_map]
      split_ifs
      · simp only [lawWith_call_seq, free, mean_bind, mean_map, free_lift, fixed_moved hf, mul_assoc, id]
      · simp only [mean_map, free_lift, fixed_moved hf, mul_assoc, id]
theorem wrap_calls {o : Ask' G Z → Bool} {a k r : ℕ} (hL : ∀ s x, Law.Calls Qrom.all (L s x) r) (hL₀ : ∀ s, Law.Calls Qrom.all (L₀ s) r)
    (hm : (o (.inr ())).toNat ≤ a) (ho : ∀ z, (o (.inl (.inr z))).toNat ≤ k) (s t) :
    Law.Calls o (wrap (RG := RG) f uses L L₀ (.prove s ()) t) (a + k * r) := by
  have v {p : Prog Z V (Option Pf × Ω)} (h : Law.Calls Qrom.all p r) :
      Law.Calls o ((p.via (f t.2)).via (lift (RG := RG) (X := X))) (k * r) :=
    calls_lift ho (lawCalls_mono (Hop.calls_via (k := 1) h fun z => Reads.calls (hf _ z).1) (Nat.one_mul r).le)
  unfold wrap
  dsimp only
  cases t.1.find? fun y => decide (y.1 = s) with
  | some y => trivial
  | none =>
    refine lawCalls_map _ ?_
    split_ifs
    · exact lawCalls_bind (Hop.calls_call _ hm) fun x => v (hL s x)
    · exact lawCalls_mono (v (hL₀ s)) (Nat.le_add_left ..)
omit hf

theorem step : Step := by
  intro G Z St Pf X Ω RG V _ _ _ _ side tab μ a uses L L₀ p j q d h n r ε hε loc hL hL₀ hp rare
  choose f hf using loc
  choose P cP eP using hL
  choose P₀ cP₀ eP₀ using hL₀
  have ne : ∀ c : Ask G Z St Unit, Nonempty (c.Reply RG V Pf) := fun c => by cases c <;> infer_instance
  let ν : PMF (X × Ω) := μ.bind fun x => (a x).map (x, ·)
  have played := (playing.1 Unit _ _ _ _ _ j q d h).2.2.2.1 p hp.1
  have := playing.2.1 Unit Unit _ _ Prop Prop _ _ _ ⟨_, fun _ => pure ((), ([], 1)), wrap (RG := RG) f uses P P₀, fun a _ => pure a⟩ _ _
    oracle' hash' j q d h 1 0 ((0 + 1 * r) * n) 0 played (fun
      | .other g, s, _ => ⟨call (R := Ans' RG V X) (.inl (.inl g)), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
      | .hash z, s, _ => ⟨_, reads_lift (hf s.2 z).1, rfl⟩)
    (fun _ => Quantum.Lifting.own_of_calls (by intro x hx; cases x <;> first | rfl | exact (hx rfl).elim) (fun
      | .prove s _, l, _ => wrap_calls uses P P₀ hf cP cP₀ le_rfl (fun _ => le_rfl) s l
      | .other _, _, hx | .hash _, _, hx => (hx rfl).elim) hp.2 _) fun _ _ => trivial
  have cnt := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
  rw [mul_one, show 0 + (0 + 1 * r) * n + 0 + 1 * h = h + n * r by ring] at cnt
  have calls : Law.Calls Sum.isRight (Prod.fst <$> p.serve (wrap (RG := RG) f uses P P₀) ([], 1)) n :=
    lawCalls_map _ (calls_serve (fun
      | .other g, t => lawCalls_map _ (Hop.calls_call _ le_rfl)
      | .hash z, t => lawCalls_map _ (calls_lift (k := 0) (fun _ => le_rfl) (Reads.calls (hf _ z).1))
      | .prove s _, t => lawCalls_mono (wrap_calls uses P P₀ hf cP cP₀ (a := 1) (k := 0) le_rfl (fun _ => le_rfl) s t) (by simp)) hp.2 _)
  have := base side tab ν _ hε (fun u z => by simpa only [ν, mean_bind, mean_map] using rare u z) cnt calls
  replace this := (congrArg₂ (|· - ·|) (wrap_eq side _ uses P P₀ hf p) (wrap_eq side _ uses P P₀ hf p)).symm.trans_le this
  convert this using 4 with s u s u <;> funext s u <;>
    simp only [ν, eP, eP₀, PMF.bind_map, PMF.bind_bind, PMF.map_bind, Function.comp_def, mul_one, PMF.bind_const]

theorem close : Close := by
  intro G Z St Pf Ω RG V _ _ side tab K K' p n η hη calls le
  have one (φ : Prop → ℝ≥0∞) (h1 : ∀ a, φ a ≤ 1) {p : Asker RG V St Unit Pf Prop} {n : ℕ} (calls : Law.Calls (· matches .prove ..) p n) t :
      mean (lawWith (stand side tab id K) p t) (fun r => φ r.1) ≤
        mean (lawWith (stand side tab id K') p t) (fun r => φ r.1) + n * .ofReal η := by
    induction p generalizing n t with
    | ret a => simp only [lawWith_ret, mean_pure]; exact le_self_add
    | draw d f ih =>
      simp only [lawWith_draw, mean_bind, ← mean_add_const]; exact mean_mono _ fun b hb => (ih b (calls b hb) t).trans_eq (mean_add_const ..).symm
    | ask x f ih =>
      have up (r t) := (ih r (calls.2 r) t).trans (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 (Nat.sub_le ..)) _))
      cases x with
      | other x => simp only [lawWith_ask, stand, PMF.pure_bind]; exact up ..
      | hash z => simp only [lawWith_ask, stand, PMF.pure_bind]; exact up ..
      | prove s w =>
        simp only [lawWith_ask, stand]
        cases t.1.find? fun y => decide (y.1 = s) with
        | some y => simp only [Option.elim, PMF.pure_bind]; exact up ..
        | none =>
          simp only [Option.elim, mean_bind, mean_map, id]
          have h1' : 1 ≤ n := calls.1
          obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          refine (mean_mono _ fun r _ => ih _ (calls.2 _) _).trans ?_
          rw [mean_add_const, Nat.cast_succ, add_mul, one_mul, add_comm (n * _ : ℝ≥0∞), ← add_assoc]
          exact add_le_add (le s t.2 _ fun y => mean_le_one _ fun _ => h1 _) le_rfl
  have := gap_le ((played side tab id K' p)) (played side tab id K p) (e := n * .ofReal η) (by finiteness) fun out => by
    simp only [played, mean_bind, ← mean_add_const]
    exact mean_mono _ fun u _ => (one (fun a => ind (out a)) (fun _ => ind_le_one _) calls _).trans_eq (mean_add_const ..).symm
  rwa [abs_sub_comm, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hη] at this
end Vrf.Vole.Moves
