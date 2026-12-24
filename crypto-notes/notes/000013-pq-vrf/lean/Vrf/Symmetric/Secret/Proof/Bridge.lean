import Vrf.Symmetric.Secret.Proof.Ascon
import Vrf.Symmetric.Proof.Drawn
import Vrf.Symmetric.Sharp.Main
/-! # The reduction meets the bound for an ideal permutation -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Vole Qrom
open Common hiding right
open Quantum (Code)

namespace AsconVrf
open Vrf.Ascon
variable {In Z Z' P P' : Type} {V : Z → Type} {V' : Z' → Type} {X : Keys.Expand T V'} {e : (z : Z') → Prog Z V (V' z)} {he h₁ h₂}
  {rel rel' : St In → Bits Wit → Prop} {Γ' : Nizk.System rel' V P' (Bits (Fin 128))} (Γ : Nizk.System rel V P (Bits (Fin 128)))
  (J : Subjects V (St In)) (rc : P → P') (W : Watch V (St In) P) (once : Prop) (A : Caller X e he h₁ h₂ Γ')
/-- The reduction before the calls are put in order. -/
def Caller.inner (pk : PK) := let F := frame X In e he h₁ h₂
  (passing _ (F.lister Γ W once (0 : Block))).run ((passing _ (F.renamer Γ' Γ J rc)).run ((passingLayer _ (F.spy Γ' (unif Cipher.Dg))).run A)) pk
theorem drawn_inner (d pk) : drawn d (A.inner Γ J rc W once pk) =
    (frame X In e he h₁ h₂).reduction Γ' Γ J rc W once (0 : Block) (unif Cipher.Dg) (fun k => drawn d (A k)) pk := by
  simp only [Caller.inner, drawn_passing, drawn_layer]; rfl
theorem at_ascon (E) : (keyedOn X In e).listing (beside E (.fixed (both Ascon.P))) (A.lister Γ J rc W once) =
    (frame X In e he h₁ h₂).keyed.listing E ((frame X In e he h₁ h₂).reduction Γ' Γ J rc W once (0 : Block) (unif Cipher.Dg) A.real) := by
  refine ((Ideal.Main.atAscon _ _ _ _ X In e he h₁ h₂ E).1 _).trans (Prog.Same.pr (.right _ fun y => .left (.serve ?_ _ _) _) E)
  have := drawn_inner Γ J rc W once A (fun a => .pure (both Ascon.P a)) y.1
  refine Eq.mp (congrArg (Prog.Same _) this) ?_
  refine Eq.mpr (congrArg (Prog.Same · _) (via_via ..)) (Prog.Same.via_host _ fun c => ?_)
  rcases c with (c | m) | a
  · simp only [left, via_call]; exact .refl _
  · simp only [Core.right, via_call]; exact .refl _
  · simp only [left, Core.right, via_call]; exact (Prog.Same.sample_pure _ pure).symm
theorem run_point (z) : Law.Calls (Sum.elim points fun _ => false) (run (In := In) e (X.hash _ z)) (points (In := In) (.inl z)).toNat :=
  ⟨le_rfl, fun _ => trivial⟩
theorem point_costs : (frame X In e he h₁ h₂).Costs (Sum.elim points fun _ => false) 1 1 1 0 0 := by
  have z {α} (p : Prog Z V α) : Law.Calls (Sum.elim (points (In := In)) fun _ => false) (right (R := Ans X In) p) 0 := calls_right (calls_none _ fun _ => rfl)
  refine ⟨fun s _ k _ => Law.calls_map.2 ?_, fun pk => ?_, fun _ _ => Hop.calls_call _ le_rfl, fun _ _ _ => trivial, fun _ _ => trivial⟩
  · simp only [Keys.Expand.commit, run_bind, run_right]
    exact Hop.calls_le (run_point _) (fun _ => Hop.calls_add (Hop.calls_add (run_point _) fun _ => z _) fun _ =>
      Hop.calls_add (m := 0) (Hop.calls_add (run_point _) fun _ => z _) fun _ => trivial) le_rfl
  · simp only [Keys.Expand.read, run_bind, run_right]
    exact Hop.calls_le (run_point _) (fun _ => Hop.calls_add (run_point _) fun _ => Hop.calls_add (run_point _) fun _ =>
      Hop.calls_add (z _) fun _ => Hop.calls_add (m := 0) (z _) fun _ => trivial) le_rfl
theorem ideal_le {E : Env Z V} (hE : Whole E) (hf : fat X In e E ≤ 1 / 2 ^ 234) {h v q n l g b j t na} (s : A.Spends h v q n l g)
    (hb : ∀ pk, Law.Calls Sum.isRight ((frame X In e he h₁ h₂).read pk) b) (hj : ∀ z, (W.salted z).length ≤ j)
    (ht : ∀ u z, (Γ.guess u z).length ≤ t) (ha : ∀ s π, Law.Calls (fun _ => true) (W.audit s π) na) :
    (keyedOn X In e).listing (idealWorld X In E) (A.lister Γ J rc W once) ≤
      idealErr h (v + q + 2 * n + l + 4) (n + l) (g + j * (q + b)) (t * (q + b + n * na)) := by
  have hd (m : Bool × Block) (r : Block) : r ∈ (unif Block).support := PMF.mem_support_uniformOfFintype r
  have c (pk) := drawn_inner Γ J rc W once A (fun _ => unif Block) pk ▸ reductionCounts _ _ _ _ _ _ _ _ (frame X In e he h₁ h₂) _ _ Γ' Γ J rc W once
    (0 : Block) _ (unif Cipher.Dg) (fun k => drawn (fun _ => unif Block) (A k)) q n l g b pk hb (fun k => calls_drawn _ (s.proof k))
    (fun k => calls_drawn _ (s.request k)) (fun k => calls_drawn _ (s.challenge k)) fun k => calls_drawn _ (s.outer k)
  have u := Symmetric.cut _ _ _ (keyedOn X In e) (A.lister Γ J rc W once) (t * (q + b + n * na)) fun pk => by
    unfold Caller.lister; refine Ends.via ?_ _; exact ends_of_drawn hd ((c pk).2.2.1 t na ht ha)
  have r (pk) := calls_of_drawn hd (c pk).1
  refine (u.1 _).symm.trans_le ((Sharp.asconListing _ _ _ _ X In e E he h₁ h₂ hE _ h (v + 2 * 1 + (q + n) * (1 + 0) + (n + l)) (n + l)
    (g + j * (q + b)) _ 0 (fun pk => ⟨u.2.2 _ _ _ ?_, u.2.2 _ _ _ ?_, u.2.2 _ _ _ ?_, u.2.2 _ _ _ ?_, u.2.1 pk⟩) hf).1.trans_eq
    (by congr 1; ring))
  · refine Nizk.calls_via_one (fun c => ?_) (passing_calls _ (passing_calls _ (layer_calls _ s.perm)) pk)
    rcases c with (c | m | m | m) | a <;> first | exact Hop.calls_call _ le_rfl | exact m.elim
  · refine calls_via_two (fun c => ?_) (calls_of_drawn hd ((c pk).2.2.2.2 points v _ _ _ _ _ point_costs fun k => calls_drawn _ (s.points k))) (r pk)
    rcases c with ((((m | m | m) | m) | m) | m | m | m) | a <;> exact Hop.calls_call _ le_rfl
  · refine Nizk.calls_via_one (fun c => ?_) (r pk)
    rcases c with (c | m | m | m) | a <;> exact Hop.calls_call _ le_rfl
  · refine Nizk.calls_via_one (fun c => ?_) (calls_of_drawn hd ((c pk).2.1 j hj))
    rcases c with (c | m | (m | m) | m) | a <;> first | exact Hop.calls_call _ le_rfl | exact m.elim
theorem crateBridge : CrateBridge := fun In _ u _ ν hc hw hν A h v q n l g s => by
  have a := stream_calls (params In u)
  refine ⟨(crateSecret In u ν hc hw hν _ q n ⟨fun k => calls_drawn _ (s.proof k), fun k => calls_drawn _ (s.request k)⟩).trans_eq
    (congrArg _ (at_ascon _ _ _ _ _ A _).symm), (ideal_le _ _ _ _ _ A (Proof.whole_beside (Proof.whole_random _)
      (Proof.whole_beside (Proof.whole_table ..) (Proof.whole_table ..))) ((Ideal.Main.thin In).2 _) s (b := 2 * (320 * 1)) (j := 1)
      (isRight_eq ▸ read_calls (a _ 1 fun _ => le_rfl) (a _ 1 fun _ => le_rfl)) (fun z => ?_) (fun _ _ => List.length_take_le ..)
      fun s π => Cipher.calls_verify (P := params In u) s π).trans_eq (by rw [one_mul, ← add_assoc])⟩
  rcases z with z | z; (cases z <;> simp [wary, Cipher.salted]); simp [wary, Cipher.salted]
theorem hashedBridge : HashedBridge := fun In G c z co t ε H A h v q n l g s => by
  have hT := Proof.whole_tabled (Proof.whole_random (law direct In)) fun _ => true
  refine ⟨(hashed_le In G c z co t H _ q n ⟨fun k => calls_drawn _ (s.proof k), fun k => calls_drawn _ (s.request k)⟩).trans_eq
    (congrArg _ (at_ascon _ _ _ _ _ A _).symm), (ideal_le _ _ _ .none _ A (Proof.whole_random _) ((Ideal.Main.thin In).1 _ _ _) s (b := 0) (j := 0) (na := 0)
      (isRight_eq ▸ hash_read In) (fun _ => le_rfl) (fun _ _ => List.length_take_le ..) fun _ _ => trivial).trans_eq (by simp)⟩
end AsconVrf
end Vrf.Symmetric
