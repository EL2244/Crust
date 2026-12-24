import Vrf.Symmetric.Secret.Proof.Delta
import Vrf.Symmetric.Secret.Proof.Bridge
import Vrf.Symmetric.Statement.DeltaBridge
/-! # The two players of δ meet the bounds for an ideal permutation -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Vrf.Core Vole Qrom Vrf.Ascon
open Common hiding right
variable {In Z Z' P P' : Type} {V : Z → Type} {V' : Z' → Type} {X : Keys.Expand T V'} {e : (z : Z') → Prog Z V (V' z)} {he h₁ h₂}
  {rel rel' : St In → Bits Wit → Prop} {Γ' : Nizk.System rel' V P' (Bits (Fin 128))} (Γ : Nizk.System rel V P (Bits (Fin 128)))
  (J : Subjects V (St In)) (rc : P → P') (W : Watch V (St In) P) (once : Prop) (A : Judge X e he h₁ h₂ Γ')
theorem computed_ordered {M α : Type} {RM : M → Type} (p : Prog _ (Two (Two (Two (Ans X In) V) RM) fun _ : Bool × Block => Block) α) :
    (computed X In (arranged p)).Same (drawn (fun a => .pure (both Ascon.P a)) p) := by
  refine Eq.mpr (congrArg (Prog.Same · _) (via_via ..)) (Prog.Same.via_host _ fun c => ?_)
  rcases c with (c | m) | a
  · simp only [left, via_call]; exact .refl _
  · simp only [Core.right, via_call]; exact .refl _
  · simp only [left, Core.right, via_call]; exact (Prog.Same.sample_pure _ pure).symm
def Judge.first (pk : PK) := let F := frame X In e he h₁ h₂
  (passing _ (F.lister Γ W once (0 : Block))).run ((passing _ (F.renamer Γ' Γ J rc)).run fun k => Prod.snd <$> A.held k) pk
def Judge.second (pk : PK) := (passing _ ((frame X In e he h₁ h₂).teller Γ' Γ J rc once (0 : Block))).run A.held pk
theorem drawn_first (d pk) : drawn d (A.first Γ J rc W once pk) =
    (frame X In e he h₁ h₂).listed Γ' Γ J rc once W (0 : Block) (unif Cipher.Dg) (fun k => drawn d (A k)) pk := by
  refine (drawn_passing ..).trans (congrArg (Quantum.Code.run _ · pk) (funext fun k => (drawn_passing ..).trans
    (congrArg (Quantum.Code.run _ · k) (funext fun k => (via_map ..).trans (congrArg _ (drawn_layer ..))))))
theorem drawn_second (d pk) : drawn d (A.second Γ J rc once pk) =
    (frame X In e he h₁ h₂).told' Γ' Γ J rc once (0 : Block) (unif Cipher.Dg) (fun k => drawn d (A k)) pk := by
  simp only [Judge.second, drawn_passing, Judge.held, drawn_layer]; rfl
theorem listed_at (E) : (keyedOn X In e).listing (beside E (.fixed (both Ascon.P))) (A.listed Γ J rc W once) =
    (frame X In e he h₁ h₂).keyed.listing E ((frame X In e he h₁ h₂).listed Γ' Γ J rc once W (0 : Block) (unif Cipher.Dg) A.real) := by
  refine ((Ideal.Main.atAscon _ _ _ _ X In e he h₁ h₂ E).1 _).trans (Prog.Same.pr (.right _ fun y => .left (.serve ?_ _ _) _) E)
  exact Eq.mp (congrArg (Prog.Same _) (drawn_first Γ J rc W once A (fun a => .pure (both Ascon.P a)) y.1)) (computed_ordered (A.first Γ J rc W once y.1))
theorem told_at (E ω η) : (keyedOn X In e).telling (beside E (.fixed (both Ascon.P))) ω η (A.told Γ J rc once) =
    (frame X In e he h₁ h₂).keyed.telling E ω η ((frame X In e he h₁ h₂).told' Γ' Γ J rc once (0 : Block) (unif Cipher.Dg) A.real) := by
  have s (k) := Eq.mp (congrArg (Prog.Same _) (drawn_second Γ J rc once A _ k)) (computed_ordered (A.second Γ J rc once k))
  refine ((Ideal.Main.atAscon _ _ _ _ X In e he h₁ h₂ E).2 _ _ _).trans (congrArg abs (congrArg₂ (· - ·)
    (Prog.Same.pr (.right _ fun y => .left (.serve (s _) _ _) _) E) ?_))
  exact (Qrom.Normal.beside_pr _ E _).symm.trans ((Prog.Same.pr (.right _ fun y => .left (.serve (s _) _ _) _) _).trans (Qrom.Normal.beside_pr _ E _))
theorem ideal_both {E : Env Z V} (hE : Whole E) (hf : fat X In e E ≤ 1 / 2 ^ 234) {h v q n g b j t na} (s : A.Spends h v q n g)
    (hb : ∀ pk, Law.Calls Sum.isRight ((frame X In e he h₁ h₂).read pk) b) (hj : ∀ z, (W.salted z).length ≤ j)
    (ht : ∀ u z, (Γ.guess u z).length ≤ t) (ha : ∀ s π, Law.Calls (fun _ => true) (W.audit s π) na) :
    (keyedOn X In e).listing (idealWorld X In E) (A.listed Γ J rc W once) ≤
      idealErr h (v + q + 3 * n + 4) (2 * n) (g + j * (q + b)) (t * (q + b + n * na)) ∧
    (keyedOn X In e).telling (idealWorld X In E) (unif _) (unif _) (A.told Γ J rc once) ≤ idealErr h (v + q + 2 * n + 3) n 0 0 := by
  have hd (m : Bool × Block) (r : Block) : r ∈ (unif Block).support := PMF.mem_support_uniformOfFintype r
  have c (pk) := drawn_first Γ J rc W once A (fun _ => unif Block) pk ▸ drawn_second Γ J rc once A (fun _ => unif Block) pk ▸
    deltaCounts _ _ _ _ _ _ _ _ (frame X In e he h₁ h₂) _ _ Γ' Γ J rc W once
    (0 : Block) _ (unif Cipher.Dg) (fun k => drawn (fun _ => unif Block) (A k)) q n g b pk hb (fun k => calls_drawn _ (s.proof k))
    (fun k => calls_drawn _ (s.request k)) fun k => calls_drawn _ (s.outer k)
  have u := Symmetric.cut _ _ _ (keyedOn X In e) (A.listed Γ J rc W once) (t * (q + b + n * na)) fun pk => by
    unfold Judge.listed arranged; refine Ends.via ?_ _; exact ends_of_drawn hd ((c pk).2.2.1 t na ht ha)
  have r (pk) := calls_of_drawn hd (c pk).1
  have r' (pk) := calls_of_drawn hd (c pk).2.2.2.1
  have p (pk) := (c pk).2.2.2.2.2 points v _ _ _ _ _ point_costs fun k => calls_drawn _ (s.points k)
  have held := layer_calls ((frame X In e he h₁ h₂).holder Γ' (unif Cipher.Dg)) s.perm
  constructor
  · refine (u.1 _).symm.trans_le ((Sharp.asconListing _ _ _ _ X In e E he h₁ h₂ hE _ h (v + 2 * 1 + (q + n) * (1 + 0) + 2 * n) (2 * n)
      (g + j * (q + b)) _ 0 (fun pk => ⟨u.2.2 _ _ _ ?_, u.2.2 _ _ _ ?_, u.2.2 _ _ _ ?_, u.2.2 _ _ _ ?_, u.2.1 pk⟩) hf).1.trans_eq (by congr 1; ring))
    · refine Nizk.calls_via_one (fun c => ?_) (passing_calls _ (passing_calls _ fun k => Law.calls_map.2 (held k)) pk)
      rcases c with (c | m | m | m) | a <;> first | exact Hop.calls_call _ le_rfl | exact m.elim
    · refine calls_via_two (fun c => ?_) (calls_of_drawn hd (p pk).1) (r pk)
      rcases c with ((((m | m | m) | m) | m) | m | m | m) | a <;> exact Hop.calls_call _ le_rfl
    · refine Nizk.calls_via_one (fun c => ?_) (r pk)
      rcases c with (c | m | m | m) | a <;> exact Hop.calls_call _ le_rfl
    · refine Nizk.calls_via_one (fun c => ?_) (calls_of_drawn hd ((c pk).2.1 j hj))
      rcases c with (c | m | (m | m) | m) | a <;> first | exact Hop.calls_call _ le_rfl | exact m.elim
  refine (Sharp.asconTelling _ _ _ _ X In e E he h₁ h₂ hE _ (h + 0) (v + 1 + (q + n) * (1 + 0) + n) n 0 (fun pk => ⟨?_, ?_, ?_⟩) hf).1.trans_eq
    (by congr 1; ring)
  · refine calls_via_two (fun c => ?_) (passing_calls _ held pk) (calls_of_drawn hd (c pk).2.2.2.2.1)
    rcases c with (c | m | m | m) | a <;> exact Hop.calls_call _ le_rfl
  · refine calls_via_two (fun c => ?_) (calls_of_drawn hd (p pk).2) (r' pk)
    rcases c with ((((m | m | m) | m) | m) | m | m | m) | a <;> exact Hop.calls_call _ le_rfl
  · refine Nizk.calls_via_one (fun c => ?_) (r' pk)
    rcases c with (c | m | m | m) | a <;> exact Hop.calls_call _ le_rfl
theorem crateDeltaBridge : CrateDeltaBridge := fun In _ u _ ν hc hw hν A h v q n g s => by
  have a := stream_calls (params In u)
  have i := ideal_both (Cipher.system₂ (params In u) (2 * ν)) saltSubjects dress (wary _) True A (Proof.whole_beside (Proof.whole_random _)
    (Proof.whole_beside (Proof.whole_table ..) (Proof.whole_table ..))) ((Ideal.Main.thin In).2 _) s (b := 2 * (320 * 1)) (j := 1)
    (isRight_eq ▸ read_calls (a _ 1 fun _ => le_rfl) (a _ 1 fun _ => le_rfl))
    (fun z => by rcases z with z | z; (cases z <;> simp [wary, Cipher.salted]); simp [wary, Cipher.salted]) (fun _ _ => List.length_take_le ..)
    fun s π => Cipher.calls_verify (P := params In u) s π
  exact ⟨((crateDelta In u ν hc hw hν).2 _ q n (fun k => calls_drawn _ (s.proof k)) fun k => calls_drawn _ (s.request k)).trans_eq
    (congrArg₂ (· + ·) (congrArg _ (listed_at _ _ _ _ _ A _).symm) (told_at _ _ _ _ A _ _ _).symm), i.1.trans_eq (by rw [one_mul, ← add_assoc]), i.2⟩
theorem hashedDeltaBridge : HashedDeltaBridge := fun In G c z co t ε H A h v q n g s => by
  have i := ideal_both (leanHiding (lean In G c z co t) ((), fun _ _ => ())) hashedSubjects dress .none False A (Proof.whole_random Pt.law)
    ((Ideal.Main.thin In).1 _ _ _) s (b := 0) (j := 0) (na := 0) (isRight_eq ▸ hash_read In) (fun _ => le_rfl)
    (fun _ _ => List.length_take_le ..) fun _ _ => trivial
  exact ⟨((hashedDelta In G c z co t ε).2 H _ q n (fun k => calls_drawn _ (s.proof k)) fun k => calls_drawn _ (s.request k)).trans_eq
    (congrArg₂ (· + ·) (congrArg _ (listed_at _ _ _ _ _ A _).symm) (told_at _ _ _ _ A _ _ _).symm), i.1.trans_eq (by simp), i.2⟩
end Vrf.Symmetric.AsconVrf
