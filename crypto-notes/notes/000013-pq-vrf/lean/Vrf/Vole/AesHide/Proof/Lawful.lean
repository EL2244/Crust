import Vrf.Vole.AesHide.Statement.Wrappers
import Vrf.Vole.AesHide.Proof.Quantum.Costs
import Vrf.Vole.AesHide.Proof.Quiet
import Vrf.Vole.Proof.CompleteCipher
/-! # The systems with AES trees are lawful -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Fintype
attribute [local irreducible] List.finRange
variable {P : Params}

theorem each_one (z : Z P) (_ : linked z = false) : ((fun _ => true) z).toNat ≤ 1 := le_rfl
theorem prove_with {chi third} (hc : ∀ h, Cost (fun _ => true) (chi h) P.nh) (ht : ∀ h a b, Cost (fun _ => true) (third h a b) 1)
    (ok : P.Ok) (x w) : Cost (fun _ => true) ((opsWith P chi third).prove x w) (2 ^ 33 + 148 + 2 * nvHide P) := by
  have ha : ∀ z : Z P, linkOf z = none → (Qrom.all z).toNat ≤ 1 := fun _ _ => le_rfl
  have := card_Coin ok
  have se (h σ x δ) : Cost Qrom.all ((opsWith P chi third).search h ((opsWith P chi third).T.reveal σ x δ) (List.finRange _))
      (2 ^ 33 + nodeCalls P) := (cost_search _ h (Own.last ha h) (fun _ => Own.trees ha fun _ => Own.reveal ha ..) _).mono (by
    rw [List.length_finRange]; exact le_of_eq (by show 2 ^ 32 * _ + _ = _; ring))
  have co (s σ w) : Cost Qrom.all ((opsWith P chi third).coins s σ w) (1 + card (Coin P) * 1) :=
    .bind (cost_hash _) fun k => Own.spent ha k
  have cm (w σ k) : Cost Qrom.all ((opsWith P chi third).commit w σ k) ((nodeCalls P + leafCalls P + 8 * card P.G.E) * 1) :=
    Own.commit ha w σ k
  have tk (s σ f m y u v) : Cost Qrom.all ((opsWith P chi third).C.talk s σ f m y u v)
      (8 * 1 + 1 + (4 * (128 + P.tl + P.dm + P.nq) * 1 + (1 + (0 + (P.nh + 1))))) :=
    .bind (.bind (Own.lanes ha _) fun _ => cost_hash _) fun _ => .bind (Own.one ha _) fun _ => .bind (cost_hash _) fun _ =>
      .bind (.pure _ 0) fun _ => .bind (hc _) fun _ => .last (ht ..)
  rw [Ops.prove_eq]
  refine .mono (.bind (.pure _ 0) fun _ => .bind (cost_hash _) fun _ => .bind (co ..) fun _ =>
    .bind (.bind (cm ..) fun _ => .last (tk ..)) fun _ => .map (se ..)) ?_
  rw [nvHide, ← tree_calls]; omega
/-- The counts for any chain that keeps the first messages and spends no more on the third. -/
theorem lawful_of (chi third) (hc : ∀ h, Cost (fun _ => true) (chi h) P.nh) (ht : ∀ h a b, Cost (fun _ => true) (third h a b) 1)
    (ok : P.Ok) (t : ℕ) : let O := opsWith P chi third
    ∀ F : Faker O, (∀ σ π, (F.note σ π).Calls (fun _ => true) (nodeCalls P + leafCalls P + keys P)) →
      (O.system F (Outer.fixed P.R ((), fun _ _ => ())) True t).Lawful t (2 ^ 33 + 148 + 2 * nvHide P) (nvHide P) (2 * nvHide P) := by
  intro O F hn
  have rc (σ) (π : Proof O) : Cost (fun _ => true) (O.recover σ π) ((nodeCalls P + leafCalls P + 4 * card P.G.E) * 1) :=
    cost_recover each_one σ ⟨π.1, π.2, π.3, π.4, π.5, π.6.1, π.6.2, π.6.3, π.6.4, π.6.5, π.6.6, π.6.7⟩
  have v (s) (π : Proof O) : Cost (fun _ => true) (O.verify s π) (nvHide P) := by
    refine .mono (.bind (cost_hash _) fun σ => .bind (rc σ π) (b := (8 * 1 + 1 + (4 * (128 + P.tl + P.dm + P.nq) * 1 +
      (1 + (0 + (P.nh + 1))))) + 2 * 1) fun x => ?_) (by rw [nvHide, ← tree_calls]; omega)
    cases x with
    | none => exact .pure _ _
    | some y =>
      exact .bind (.bind (cost_first each_one _ _ _ ()) fun _ => .bind (cost_one each_one _) fun _ => .bind (cost_hash _) fun _ =>
        .bind (.pure _ _) fun _ => .bind (hc _) fun _ => ht ..) fun _ => .last (cost_last each_one ..)
  refine ⟨fun _ => .inl rfl, fun _ => rfl, fun s π => (Cost.ite (v s π) (.pure _ _)).1, fun _ _ => List.length_take_le ..,
    fun s w => Prog.Calls.law (.sample_bind fun y => ?_), fun s π => (Cost.ite (v s π) (.pure _ _)).2.law, fun s l => Prog.Calls.law ?_⟩
  · exact (prove_with hc ht ok ..).2
  · simp only [Ops.system]
    split
    · trivial
    refine .sample_bind fun x => Prog.Calls.bind_le (a := 2 * nvHide P) (b := 0) ?_ (fun _ => trivial) le_rfl
    refine Prog.Calls.bind_le (a := 0) trivial (fun _ => (cost_hash _).2.bind (b := 2 * nvHide P - 1) fun σ => .sample_bind fun plan => ?_)
      (by unfold nvHide; omega)
    rcases F.found plan with _ | ⟨i, c⟩
    · trivial
    iterate 7 refine .sample_bind fun _ => ?_
    refine (rc ..).2.bind_le (b := 8 * 1 + 1 + (4 * (128 + P.tl + P.dm + P.nq) * 1 + (1 + (0 + (P.nh + (1 +
      (nodeCalls P + leafCalls P + keys P + 0))))))) (fun y => ?_) (by rw [nvHide, ← tree_calls]; omega)
    rcases y with _ | ⟨f, q⟩
    · trivial
    exact (cost_first each_one _ _ _ ()).2.bind fun _ => (cost_one each_one _).2.bind fun _ => (cost_hash _).2.bind fun _ =>
      Prog.Calls.bind (a := 0) trivial fun _ => (hc _).2.bind fun _ => (ht ..).2.bind fun _ => (hn ..).bind fun _ => trivial
theorem lawful : Lawful := fun P t ok => by
  have n (σ π) : ((faker P).note σ π).Calls (fun _ => true) (nodeCalls P + leafCalls P + keys P) :=
    (cost_note each_one σ π).2.mono (by omega)
  have n' (σ π) : ((padded P).note σ π).Calls (fun _ => true) (nodeCalls P + leafCalls P + keys P) :=
    (n σ π).bind (b := 0) fun _ => .sample_bind fun _ => trivial
  have a := lawful_of (chain P).chi (chain P).third (fun h => (cost_chi each_one h).mono (by omega)) (fun _ _ _ => cost_hash _) ok t
  have b := lawful_of (P := P) (fun _ => pure 0) (fun h _ _ => pure h) (fun _ => .pure _ _) (fun _ _ _ => .pure _ _) ok t
  exact ⟨a _ n, a _ n', b _ fun σ π => n σ (withThird π), b _ fun σ π => n' σ (withThird π)⟩
end Vrf.Vole.Cipher
