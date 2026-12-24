import Witness.PlantsMet
/-! Validators and a host that meet the premises of halts, halts_after and capped_loses. -/
namespace ByteValidator.Witness
open PlantedCases
variable (W : Warden) (fl : W.Files)
include fl
/-- It asks for no approval and closes the block s. -/
def closes (W : Warden) (s : Str) : Host W := ⟨Unit, fun _ _ _ _ => some e1, fun _ _ _ _ _ => .done ((), []), fun _ _ => .done s⟩
theorem halts_met (s) : ¬ Thaws (only W [[]]) (closes _ s) := halts (W := only W [[]]) (c := c0) (fl := fl) (bs := []) (ch := ⟨0, [], [], [], []⟩) (by unfold parse; rfl)
  (fun _ => only_takes W (.head _) _ _ _ _) (fun _ => rfl) (by decide) fun _ _ _ => by_contra fun a => by simpa using only_mem W a
theorem capped_met (s) {o m} (h : (o, m) ∈ [(tA, 0), (tB, 1)]) : ¬ Thaws (only W [o.1, o.1 ++ [eb []]]) (closes _ s) :=
  capped_loses (W := only W _) (fl := fl) (fun _ => True) h (fun _ => only_takes W (.head _) _ _ _ _) (fun _ _ => rfl) (fun _ _ => .done trivial)
    (fun _ _ _ _ a ch q => .inl (capped_no W h a ch q)) ⟨(), .done, fun _ => rfl⟩
/-- It takes the empty chain only, once the point [1] is in the log. -/
def asks (W : Warden) : Warden := {W with run := fun _ _ _ g bs => if bs = [] then (g [1]).map fun _ => ⟨[], [], []⟩ else none}
theorem after_met (s) : ¬ Thaws (asks W) (closes _ s) := by
  refine halts_after (W := asks W) (Z := .ask [1] fun a => .out (c0, fl, fun _ => .out ⟨[], [([1], a)], none, []⟩)) (L := Classical.choice inferInstance) (T := 1) (n := 0)
    (fun _ _ _ _ _ h => if_neg (List.ne_nil_of_length_pos h)) (fun _ => .ask fun _ => .done ⟨rfl, rfl⟩) (lt_of_lt_of_eq (by norm_num) (Pr_one fun ⟨r, ω⟩ => ?_).symm)
  obtain ⟨a, l, e⟩ := List.exists_cons_of_length_pos (l := List.ofFn ω) (List.length_ofFn.trans_gt (by norm_num))
  refine ⟨c0, fl, ⟨[], [([1], a)], none, []⟩, by rw [e]; rfl, ⟨0, [], [], [], []⟩, by unfold parse; rfl, List.forall_mem_singleton.2 ?_, nofun, nofun, by decide⟩
  generalize hP : ply _ _ _ r = P
  have p : P.pt ω 0 = [1] := hP ▸ rfl
  have g : ∀ k, P.G ω (k + 1) [1] = some a := fun k => by
    induction k with
    | zero => rw [Play.G, if_pos p, e]; rfl
    | succ k ih => rw [Play.G, ih]; rfl
  exact (congrArg (P.G ω · [1]) (Nat.add_comm ..)).trans (g _)
end ByteValidator.Witness
#print axioms ByteValidator.Witness.halts_met
#print axioms ByteValidator.Witness.capped_met
#print axioms ByteValidator.Witness.after_met
