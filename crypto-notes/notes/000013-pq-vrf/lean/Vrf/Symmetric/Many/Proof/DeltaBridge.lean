import Vrf.Symmetric.Sharp.Statement
import Vrf.Symmetric.Many.Proof.Delta
import Vrf.Qrom.Played
import Vrf.Symmetric.Secret.Proof.DeltaBridge
/-! # The two players of δ meet the bounds for an ideal permutation, for many users -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Vrf.Core Vole Qrom Vrf.Ascon
open AsconVrf hiding Judge
open Common hiding right Block PK
variable {In Z Z' P P' : Type} {V : Z → Type} {V' : Z' → Type} {X : Keys.Expand T V'} {e : (z : Z') → Prog Z V (V' z)} {he h₁ h₂} {m : ℕ}
  {rel rel' : St In → Bits Wit → Prop} {Γ' : Nizk.System rel' V P' (Bits (Fin 128))} (Γ : Nizk.System rel V P (Bits (Fin 128)))
  (J : Subjects V (St In)) (rc : P → P') (W : Watch V (St In) P) (once : Prop) (A : Judge X e he h₁ h₂ m Γ')
def Judge.first (pk : Fin m → PK) := let F := frame X In e he h₁ h₂
  (passing _ (Many.lister F m Γ W once (0 : Block))).run ((passing _ (renamer F m Γ Γ' J rc)).run fun k => Prod.snd <$> A.held k) pk
def Judge.second (pk : Fin m → PK) := (passing _ (teller (frame X In e he h₁ h₂) m Γ' Γ J rc once (0 : Block))).run A.held pk
theorem drawn_first (d pk) : drawn d (A.first Γ J rc W once pk) =
    listed (frame X In e he h₁ h₂) m Γ' Γ J rc once W (0 : Block) (unif Cipher.Dg) (fun k => drawn d (A k)) pk := by
  refine (drawn_passing ..).trans (congrArg (Quantum.Code.run _ · pk) (funext fun k => (drawn_passing ..).trans
    (congrArg (Quantum.Code.run _ · k) (funext fun k => (via_map ..).trans (congrArg _ (drawn_layer ..))))))
theorem drawn_second (d pk) : drawn d (A.second Γ J rc once pk) =
    told (frame X In e he h₁ h₂) m Γ' Γ J rc once (0 : Block) (unif Cipher.Dg) (fun k => drawn d (A k)) pk := by
  simp only [Judge.second, drawn_passing, Judge.held, drawn_layer]; rfl
theorem listed_at (ha : AtAsconAny) (E) : (keyedOn X In e).listingAny m (beside E (.fixed (both Ascon.P))) (A.listed Γ J rc W once) =
    (frame X In e he h₁ h₂).keyed.listingAny m E (listed (frame X In e he h₁ h₂) m Γ' Γ J rc once W (0 : Block) (unif Cipher.Dg) A.real) := by
  refine ((ha _ _ _ _ X In e he h₁ h₂ E m).1 _).trans (Prog.Same.pr (.right _ fun y => .left (.serve ?_ _ _) _) E)
  exact Eq.mp (congrArg (Prog.Same _) (drawn_first Γ J rc W once A (fun a => .pure (both Ascon.P a)) y.1)) (computed_ordered (A.first Γ J rc W once y.1))
theorem told_at (ha : AtAsconAny) (E ω η) : (keyedOn X In e).tellingAny m (beside E (.fixed (both Ascon.P))) ω η (A.told Γ J rc once) =
    (frame X In e he h₁ h₂).keyed.tellingAny m E ω η (told (frame X In e he h₁ h₂) m Γ' Γ J rc once (0 : Block) (unif Cipher.Dg) A.real) := by
  have s (k) := Eq.mp (congrArg (Prog.Same _) (drawn_second Γ J rc once A _ k)) (computed_ordered (A.second Γ J rc once k))
  refine ((ha _ _ _ _ X In e he h₁ h₂ E m).2 _ _ _).trans (congrArg abs (congrArg₂ (· - ·)
    (Prog.Same.pr (.right _ fun y => .left (.serve (s _) _ _) _) E) ?_))
  exact (Qrom.Normal.beside_pr _ E _).symm.trans ((Prog.Same.pr (.right _ fun y => .left (.serve (s _) _ _) _) _).trans (Qrom.Normal.beside_pr _ E _))
theorem ideal_both (hl : ListingAny128) (ht' : SharpTellingAny) {E : Env Z V} (hE : Whole E) (hf : fat X In e E ≤ 1 / 2 ^ 234) {h v q n g b j t na} (s : A.Spends h v q n g)
    (hb : ∀ pk, Law.Calls Sum.isRight ((frame X In e he h₁ h₂).read pk) b) (hj : ∀ z, (W.salted z).length ≤ j)
    (ht : ∀ u z, (Γ.guess u z).length ≤ t) (ha : ∀ s π, Law.Calls (fun _ => true) (W.audit s π) na) :
    (keyedOn X In e).listingAny m (idealWorld X In E) (A.listed Γ J rc W once) ≤
      idealErrAny h (v + q + 3 * n + 3 * m + 1) (2 * n) m (g + j * (q + m * b)) (t * (q + m * b + n * na)) ∧
    (keyedOn X In e).tellingAny m (idealWorld X In E) (unif _) (unif _) (A.told Γ J rc once) ≤ idealErrAny h (v + q + 2 * n + 2 * m + 1) n m 0 0 := by
  have hd (m : Bool × Block) (r : Block) : r ∈ (unif Block).support := PMF.mem_support_uniformOfFintype r
  have c (pk) := drawn_first Γ J rc W once A (fun _ => unif Block) pk ▸ drawn_second Γ J rc once A (fun _ => unif Block) pk ▸
    delta_counts (frame X In e he h₁ h₂) Γ' Γ J rc W once
    (0 : Block) (unif Cipher.Dg) (fun k => drawn (fun _ => unif Block) (A k)) q n g b pk hb (fun k => calls_drawn _ (s.proof k))
    (fun k => calls_drawn _ (s.request k)) fun k => calls_drawn _ (s.outer k)
  have short (pk) : Ends (·.length ≤ t * (q + m * b + n * na)) (A.listed Γ J rc W once pk) := by
    unfold Judge.listed arranged; refine Ends.via ?_ _; exact ends_of_drawn hd ((c pk).2.2.1 t na ht ha)
  have cut : (keyedOn X In e).listingAny m (idealWorld X In E) (fun k => List.take (t * (q + m * b + n * na)) <$> A.listed Γ J rc W once k) = _ :=
    Prog.Same.pr (.right _ fun _ => .left (.serve (Ends.same ((short _).imp fun _ => List.take_of_length_le)) _ _) _) _
  have r (pk) := calls_of_drawn hd (c pk).1
  have r' (pk) := calls_of_drawn hd (c pk).2.2.2.1
  have p (pk) := (c pk).2.2.2.2.2 points v _ _ _ _ _ point_costs fun k => calls_drawn _ (s.points k)
  have held := layer_calls (keeper (frame X In e he h₁ h₂) m Γ' (unif Cipher.Dg)) s.perm
  constructor
  · refine cut.symm.trans_le ((hl _ _ _ _ X In e E he h₁ h₂ hE m _ h (v + 2 * m * 1 + (q + n) * (1 + 0) + 2 * n) (2 * n) (g + j * (q + m * b)) _
      (fun pk => ⟨Law.calls_map.2 ?_, Law.calls_map.2 ?_, Law.calls_map.2 ?_, Law.calls_map.2 ?_, Hop.leaves_map _ fun _ => List.length_take_le ..⟩)
      hf).1.trans_eq (by congr 1; ring))
    · refine Nizk.calls_via_one (fun c => ?_) (passing_calls _ (passing_calls _ fun k => Law.calls_map.2 (held k)) pk)
      rcases c with (c | m | m | m) | a <;> first | exact Hop.calls_call _ le_rfl | exact m.elim
    · refine calls_via_two (fun c => ?_) (calls_of_drawn hd (p pk).1) (r pk)
      rcases c with ((((m | m | m) | m) | m) | m | m | m) | a <;> exact Hop.calls_call _ le_rfl
    · refine Nizk.calls_via_one (fun c => ?_) (r pk)
      rcases c with (c | m | m | m) | a <;> exact Hop.calls_call _ le_rfl
    · refine Nizk.calls_via_one (fun c => ?_) (calls_of_drawn hd ((c pk).2.1 j hj))
      rcases c with (c | m | (m | m) | m) | a <;> first | exact Hop.calls_call _ le_rfl | exact m.elim
  refine (ht' _ _ _ _ X In e E he h₁ h₂ hE m _ (h + 0) (v + m * 1 + (q + n) * (1 + 0) + n) n 0 (fun pk => ⟨?_, ?_, ?_⟩) hf).1.trans_eq
    (by congr 1; ring)
  · refine calls_via_two (fun c => ?_) (passing_calls _ held pk) (calls_of_drawn hd (c pk).2.2.2.2.1)
    rcases c with (c | m | m | m) | a <;> exact Hop.calls_call _ le_rfl
  · refine calls_via_two (fun c => ?_) (calls_of_drawn hd (p pk).2) (r' pk)
    rcases c with ((((m | m | m) | m) | m) | m | m | m) | a <;> exact Hop.calls_call _ le_rfl
  · refine Nizk.calls_via_one (fun c => ?_) (r' pk)
    rcases c with (c | m | m | m) | a <;> exact Hop.calls_call _ le_rfl
variable (hf : Flawed) (ha : AtAsconAny) (hl : ListingAny128) (ht : SharpTellingAny)
include hf ha hl ht
theorem crateDelta : CrateDelta := fun In _ m u _ ν hc hw hν A h v q n g s => by
  have a := stream_calls (params In u)
  have i := ideal_both (Cipher.system₂ (params In u) (2 * ν)) saltSubjects dress (wary _) True A hl ht (Proof.whole_beside (Proof.whole_random _)
    (Proof.whole_beside (Proof.whole_table ..) (Proof.whole_table ..))) ((Ideal.Main.thin In).2 _) s (b := 2 * (320 * 1)) (j := 1)
    (isRight_eq ▸ read_calls (a _ 1 fun _ => le_rfl) (a _ 1 fun _ => le_rfl))
    (fun z => by rcases z with z | z; (cases z <;> simp [wary, Cipher.salted]); simp [wary, Cipher.salted]) (fun _ _ => List.length_take_le ..)
    fun s π => Cipher.calls_verify (P := params In u) s π
  exact ⟨(crate_delta hf In m u ν hc hw hν _ q n (fun k => calls_drawn _ (s.proof k)) fun k => calls_drawn _ (s.request k)).trans_eq
    (congrArg₂ (_ + · + · + _) (listed_at _ _ _ _ _ A ha _).symm (told_at _ _ _ _ A ha _ _ _).symm), i.1.trans_eq (by rw [one_mul, ← add_assoc]), i.2⟩
theorem hashedDelta : HashedDelta := fun In m G c z co t ε H A h v q n g s => by
  have i := ideal_both (leanHiding (lean In G c z co t) ((), fun _ _ => ())) hashedSubjects dress .none False A hl ht (Proof.whole_random Pt.law)
    ((Ideal.Main.thin In).1 _ _ _) s (b := 0) (j := 0) (na := 0) (isRight_eq ▸ hash_read In) (fun _ => le_rfl)
    (fun _ _ => List.length_take_le ..) fun _ _ => trivial
  exact ⟨(hashed_delta hf In m G c z co t ε H _ q n (fun k => calls_drawn _ (s.proof k)) fun k => calls_drawn _ (s.request k)).trans_eq
    (congrArg₂ (_ + · + · + _) (listed_at _ _ _ _ _ A ha _).symm (told_at _ _ _ _ A ha _ _ _).symm), i.1.trans_eq (by simp), i.2⟩
end Vrf.Symmetric.Many
