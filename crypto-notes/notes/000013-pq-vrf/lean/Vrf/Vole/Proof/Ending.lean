import Vrf.Vole.Statement.Endings
import Vrf.Vole.Proof.CompleteRun
import Vrf.Vole.Proof.ExplainParts
/-! # One description of the endings -/
noncomputable section
namespace Vrf.Vole.Ending
open Classical Common Gadget Shape
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} (μ : Ending X)

def single : Prop := match μ with | plain | two => False | _ => True
/-- There is no third hash. -/
def brief : Prop := match μ with | two | least .. => True | _ => False
theorem brief_ok (ok : μ.Ok R) (b : μ.brief) : IsEmpty R.NH ∧ S.dm = 0 := by cases μ <;> first | exact ok | exact b.elim
theorem rounds_eq (k a h l) : (μ.chain R).rounds k a h l = (digests R X).rounds k a h l := by
  induction k generalizing h l with
  | zero => rfl
  | succ k ih => exact bind_congr fun _ => bind_congr fun _ => ih ..
theorem wide (ok : μ.Ok R) (inj : Function.Injective S.lift) (c) (h : μ.takes c) : S.Wide c := by
  cases μ
  exacts [.of_ne inj h, .of_ne inj h, .inr ok, .of_ne inj h, .of_ne inj h]
theorem val_last (g : (z : Pt R X) → z.Ans) (h i) : val g ((μ.chain R).last h i) =
    if (g (.grind h i)).val < X.num then some (μ.chal (g (.grind h i), g (.delta h i))) else none := by
  cases μ
  iterate 2
    refine (val_bind ..).trans ((val_ite ..).trans ?_)
    rfl
  all_goals rfl
theorem noDraw_last (h i) : NoDraw ((μ.chain R).last h i) := by
  cases μ
  iterate 2 exact noDraw_bind (noDraw_call _) fun _ => noDraw_ite (noDraw_map _ (noDraw_call _)) trivial
  all_goals exact noDraw_map _ (noDraw_call _)
theorem noDraw_chi (h) : NoDraw ((μ.chain R).chi h) := by cases μ <;> first | exact noDraw_call _ | trivial
theorem noDraw_third (h a b) : NoDraw ((μ.chain R).third h a b) := by cases μ <;> first | exact noDraw_call _ | trivial
theorem plain_chain : (μ.chain R).Plain :=
  ⟨fun _ _ _ _ => noDraw_call _, fun _ => noDraw_call _, fun _ _ _ _ => noDraw_call _, fun _ _ => noDraw_call _,
    fun _ _ _ => noDraw_call _, μ.noDraw_chi, μ.noDraw_third, μ.noDraw_last⟩
section Calls
variable {o : Pt R X → Bool}
theorem calls_chi (h) : ((μ.chain R).chi h).Calls o 1 := by cases μ <;> first | exact .call_one _ | trivial
theorem calls_third (h a b) : ((μ.chain R).third h a b).Calls o 1 := by cases μ <;> first | exact .call_one _ | trivial
theorem calls_last (h i) : ((μ.chain R).last h i).Calls o 2 := by
  cases μ
  iterate 2 exact (Prog.Calls.call_one _).bind (b := 1) fun _ => .ite (Prog.Calls.call_one _).map (.pure _ _)
  all_goals exact ((Prog.Calls.call_one _).mono (by omega)).map
theorem quiet_chi {h} (e : o (.chi h) = false) : ((μ.chain R).chi h).Calls o 0 := by
  cases μ <;> first | exact .call_zero e _ | trivial
theorem quiet_third {h a b} (e : o (.third h a b) = false) : ((μ.chain R).third h a b).Calls o 0 := by
  cases μ <;> first | exact .call_zero e _ | trivial
theorem quiet_last {h i} (e : o (.grind h i) = false) (e' : o (.delta h i) = false) : ((μ.chain R).last h i).Calls o 0 := by
  cases μ
  iterate 2 exact (Prog.Calls.call_zero e _).bind (b := 0) fun _ => .ite (Prog.Calls.call_zero e' _).map (.pure _ _)
  all_goals exact (Prog.Calls.call_zero e _).map
end Calls
/-- The simulator takes the first valid counter. -/
theorem found_eq {T e sa co} (short op pa) (p : Fin X.counters → Fin X.den × S.Chal) :
    μ.found short (hashedFaker (T := T) (e := e) (C := μ.chain R) (sa := sa) (co := co) id rfl short op pa).found p =
    ((List.finRange _).find? fun i => decide (μ.Valid short (p i))).map fun i => (i, μ.chal (p i)) := by
  cases μ
  iterate 2
    refine congrArg (Option.map _) (congrArg (List.find? · _) (funext fun i => ?_))
    exact decide_eq_decide.2 .rfl
  all_goals rfl

variable {Z : Type} {V : Z → Type} (O : Ops R Z V)
def search := match μ with | one .. => O.searchAll | _ => O.search
theorem search_nil (h rv) : μ.search O h rv [] = pure none := by cases μ <;> rfl
theorem search_cons (h rv i l) : μ.search O h rv (i :: l) = O.C.last h i >>= fun y => y.elim (μ.search O h rv l) fun c =>
    if μ.takes c then rv c >>= fun o => o.elim (μ.search O h rv l) fun o => pure (some (i, c, o)) else μ.search O h rv l := by
  cases μ <;> refine bind_congr fun y => ?_ <;> rcases y with _ | c <;> try rfl
  all_goals first
    | exact (ite_not ..).symm.trans (ite_congr rfl (fun _ => bind_congr fun o => by cases o <;> rfl) fun _ => rfl)
    | exact (bind_congr fun o => by cases o <;> rfl).trans (if_pos trivial).symm
theorem prove_eq (x w) : μ.prove O x w = (do
    let sent ← O.nonce; let σ ← O.salt x.1 sent; let k ← O.coins x.1 σ w
    let r ← O.upto x w σ (← O.T.grow σ k.1 (w ∘ .inl)) k.2
    Option.map (fun y => r.2 y.2.1 sent y.1 y.2.2) <$> μ.search O r.1 (O.T.reveal σ k.1 (w ∘ .inl)) (List.finRange _)) := by
  cases μ
  exacts [O.parts.1 x w, O.parts.1 x w, rfl, O.parts.1 x w, O.parts.1 x w]
theorem verify_eq (s π) : μ.verify O s π = (do
    let σ ← O.salt s π.sent
    let some (f, q) ← O.recover σ π | pure false
    let h ← O.C.replay s σ f q π.later
    (fun c => decide (μ.takes π.later.c ∧ c = some π.later.c)) <$> O.C.last h π.later.ctr) := by
  cases μ <;> refine bind_congr fun σ => bind_congr fun y => ?_ <;> rcases y with _ | ⟨f, q⟩ <;> try rfl
  all_goals
    refine bind_congr fun h => (bind_pure_comp ..).trans (congrArg (· <$> _) (funext fun c => decide_eq_decide.2 ?_))
    simp [takes]
end Vrf.Vole.Ending
