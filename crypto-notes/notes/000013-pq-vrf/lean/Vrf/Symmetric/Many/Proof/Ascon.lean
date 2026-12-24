import Vrf.Symmetric.Many.Proof.Hidden
import Vrf.Symmetric.Many.Statement.Ascon
import Vrf.Symmetric.Secret.Proof.Bridge
/-! # The Ascon VRF for many users -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Vrf.Core Function Vole Fintype Qrom Vrf.Ascon
open AsconVrf hiding Caller
open Common hiding right Block PK

theorem crateSecret (hf : Flawed) : CrateSecret := fun In _ m u _ ν hc hw hν A q n hA => by
  obtain ⟨ok, ex, -⟩ := sets In u hc hw
  have hW : Whole (Env.random (law expand In)) := Proof.whole_random _
  have a := stream_calls (params In u)
  have : Finite (St In) := Finite.of_injective (fun s => (s.pk, s.x, s.y, s.d, s.h)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  have := hidden _ _ _ _ _ _ _ _ (aesFrame In (params In u)) _ _ (aesSystem (params In u) Stmt.name 0) (Cipher.system₂ (params In u) (2 * ν))
    saltSubjects dress m (aesWorld In u) _ (wary _) (fun _ => True) True (0 : Block) (Cipher.hideErr₂ (params In u) ν)
    (steady_of_tabled (Proof.whole_tabled (Proof.whole_beside hW (Proof.whole_beside (Proof.whole_random _)
      (Proof.whole_beside (Proof.whole_table ..) (Proof.whole_table ..)))) _))
    ((looseWorlds _ _ _ (Proof.whole_tabled hW _)).2.2 _ hW) (fun σ s w => renamings.2 (params In u) Stmt.name _ _ σ s w rfl)
    (keygen_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl))
    (read_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl))
    (honest _ _ _ _ _ _ _ (fun _ _ _ h => holds_witness h) fun _ => rfl)
    ⟨fun z => !(z matches .inr (.inr _)), fun z hz => ?_, keygen_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl),
      read_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl)⟩ (fun _ => rfl)
    (fun s s' h => by rcases h with rfl | ⟨rfl, -⟩ <;> exact ⟨rfl, rfl⟩)
    (fun _ g s w => ⟨_, (Math.fixed_seq ..).trans ((congrArg (PMF.bind · _) (Math.fixed_sample ..)).trans ((PMF.pure_bind ..).trans
      (fixed_eq_val g (Cipher.noDraw_prove _ _))))⟩) (absurd trivial)
    (fun B q n f => ((watchCounts.2 _ _ _ B).symm ▸ Cipher.hides₂ _ ν inferInstance inferInstance inferInstance ok ex
      (constraints In u.G.K).2.1 hν _ _ _ B q n f :)) _ (unif Cipher.Dg) A q n (2 * (320 * 1)) (2 * (320 * 1))
    (isRight_eq ▸ keygen_calls (a _ 1 fun _ => le_rfl) (a _ 1 fun _ => le_rfl))
    (isRight_eq ▸ read_calls (a _ 1 fun _ => le_rfl) (a _ 1 fun _ => le_rfl)) hA.1 hA.2
  · exact this.trans (add_le_add_right ((hf In m).1 u) _)
  · rcases z with z | z | z
    exacts [absurd rfl hz, absurd rfl hz, ⟨rfl, fun u v => (congrArg (List.take _) (List.flatMap_eq_nil_iff.2 fun y _ => by cases y.2 <;> rfl)).trans List.take_nil⟩]
theorem hashedSecret (hf : Flawed) : HashedSecret := fun In m G c s co t ε H A q n hA => by
  have hT := Proof.whole_tabled (Proof.whole_random (law direct In)) fun _ => true
  have hE : Math.Steady (hashWorld In G c s) := fun ι _ p a b h => by
    simp only [hashWorld, (Via.rom _).pr, via_self]; exact steady_of_tabled (Qrom.Normal.tabled_beside hT _) ι p a b h
  have := hidden _ _ _ _ _ _ _ _ (hashFrame In _) _ _ (hashSystem (lean In G c s co 0) ((), fun _ _ => ()) Stmt.name)
    (leanHiding (lean In G c s co t) ((), fun _ _ => ())) hashedSubjects dress m (hashWorld In G c s) _ .none (offset · ≠ 0) False
    (0 : Block) _ hE ((looseWorlds _ _ _ hT).1 _ _ _ _ _ hashedSubjects_law)
    (fun σ s w => renamings.1 (lean In G c _ co t) _ _ _ _ _ _ _ _ σ s w rfl rfl rfl rfl) (isRight_eq ▸ hash_keygen In) (isRight_eq ▸ hash_read In)
    ((framed In _ _ _ _ _ _ _ _ _ G _ _).2.2 _ _ _ _).2 ⟨fun _ => true, fun _ h => absurd rfl h, hash_keygen In, hash_read In⟩ (fun _ => rfl)
    (fun s s' h => by rcases h with rfl | ⟨rfl, -⟩ <;> exact ⟨rfl, rfl⟩) False.elim (fun _ _ => rfl)
    (fun B q n f => ((watchCounts.1 _ _ _ _ _ _ _ B).1.symm ▸ H _ _ _ B q n f :)) _ (unif Cipher.Dg) A q n 0 0
    (isRight_eq ▸ hash_keygen In) (isRight_eq ▸ hash_read In) hA.1 hA.2
  exact this.trans ((add_le_add_right ((hf In m).2 _ _ _) _).trans_eq (by unfold hashedLister; simp only [mul_zero, add_zero]; ring))
theorem twin_le {m : ℕ} (h : m ≤ 2 ^ 64) : twinErr m ≤ m / 2 ^ 130 := by
  have a : (m.choose 2 : ℝ) ≤ m ^ 2 := by exact_mod_cast Nat.choose_le_pow m 2
  have b : (m : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h
  have c : (m : ℝ) * m ≤ m * 2 ^ 64 := by gcongr
  have : (0 : ℝ) ≤ m := by positivity
  have d : (m.choose 2 : ℝ) / 2 ^ 264 ≤ m / 2 ^ 131 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), show (2 : ℝ) ^ 264 = 2 ^ 64 * 2 ^ 69 * 2 ^ 131 by rw [← pow_add, ← pow_add], ← mul_assoc]
    gcongr; nlinarith
  rw [twinErr]; linarith
attribute [local irreducible] Law.Calls Ends Cipher.hideErr₂ Cipher.nvHide in
theorem crateFigure (hf : Flawed) : CrateFigure := fun In _ m u _ ν e hc hw hν A q n hA => by
  obtain ⟨k, v, lo⟩ := crate_sizes In u hc
  obtain ⟨-, -, -, ch, -, hi, -⟩ := sets In u hc hw
  refine ⟨fun h hm => (crateSecret hf In m u ν hc hw (by omega) A q n hA).trans
    ((add_right_comm ..).trans_le (add_le_add_left (add_le_add ?_ (twin_le hm)) _)), fun l h pk hl hh => ?_⟩
  swap
  · have a := stream_calls (params In u)
    have := reductionCounts _ _ _ _ _ _ _ _ (aesFrame In (params In u)) _ _ (aesSystem (params In u) Stmt.name 0) (Cipher.system₂ (params In u) (2 * ν))
      saltSubjects dress m (wary _) True (0 : Block) _ (unif Cipher.Dg) A q n l h (2 * (320 * 1)) pk
      (isRight_eq ▸ read_calls (a _ 1 fun _ => le_rfl) (a _ 1 fun _ => le_rfl)) hA.1 hA.2 hl hh
    refine ⟨this.1, Law.calls_mono (this.2.1 1 fun z => ?_) (le_of_eq (by rw [one_mul, add_assoc])),
      this.2.2.1 (2 * ν) _ (fun _ _ => List.length_take_le ..) fun s π => Cipher.calls_verify (P := params In u) s π⟩
    rcases z with z | z; (cases z <;> simp [wary, Cipher.salted]); simp [wary, Cipher.salted]
  refine (hideErr_le _ k v (ch ▸ Nat.le_self_pow (fun e => ?_) 2) lo hi _ n ν e h hν).trans_eq (by push_cast; rfl)
  rw [show (params In u).thr = 2 ^ (u.b - 64) / 9 from rfl, e] at lo; exact absurd lo (by decide)
theorem hashedFigure (hf : Flawed) : HashedFigure := fun In m G c b s r ex h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ A q n hA => by
  have H := leanHidesAt (lean In G c s (.derived r) 1) _ _ _ _ _ _ r b 9 ((directCases _ _).2 ((), fun _ _ => ())) ex (constraints In G.K).2.1
    rfl rfl (show (2 : ℝ) ^ 256 ≤ card s.Salt by rw [h₁]; norm_num) h₂
    (by simpa [← pow_mul] using Nat.pow_le_pow_right two_pos h₃) h₄ h₅ (by decide) le_rfl h₆ h₇ h₈ h₉
  refine ⟨fun hm => (hashedSecret hf In m G c s _ 1 _ H.1 A q n hA).trans ((add_right_comm ..).trans_le (add_le_add_left ?_ _)),
    fun l h pk hl hh => ?_⟩
  swap
  · have := reductionCounts _ _ _ _ _ _ _ _ (hashFrame In _) _ _ (hashSystem (lean In G c s (.derived r) 0) ((), fun _ _ => ()) Stmt.name)
      (leanHiding (lean In G c s (.derived r) 1) ((), fun _ _ => ())) hashedSubjects dress m .none False (0 : Block) _ (unif Cipher.Dg) A q n l h 0 pk
      (isRight_eq ▸ hash_read In) hA.1 hA.2 hl hh
    exact ⟨this.1, Law.calls_mono (this.2.1 0 fun _ => le_rfl) (by omega), (this.2.2.1 1 0 H.2 fun _ _ => trivial).imp fun _ h => by omega⟩
  have := twin_le hm
  generalize (2 : ℝ) ^ 1044 = y
  linarith
variable {In Z Z' P P' : Type} {V : Z → Type} {V' : Z' → Type} {X : Keys.Expand T V'} {e : (z : Z') → Prog Z V (V' z)} {he h₁ h₂} {m : ℕ}
  {rel rel' : St In → Bits Wit → Prop} {Γ' : Nizk.System rel' V P' (Bits (Fin 128))} (Γ : Nizk.System rel V P (Bits (Fin 128)))
  (J : Subjects V (St In)) (rc : P → P') (W : Watch V (St In) P) (once : Prop) (A : Caller X e he h₁ h₂ m Γ')
/-- The reduction before the calls are put in order. -/
def Caller.inner (pk : Fin m → AsconVrf.PK) := let F := frame X In e he h₁ h₂
  (passing _ (Many.lister F m Γ W once (0 : Block))).run ((passing _ (renamer F m Γ Γ' J rc)).run ((passingLayer _ (spy F m Γ' (unif Cipher.Dg))).run A)) pk
theorem drawn_inner (d pk) : drawn d (A.inner Γ J rc W once pk) =
    reduction (frame X In e he h₁ h₂) m Γ Γ' J rc W once (0 : Block) (unif Cipher.Dg) (fun k => drawn d (A k)) pk := by
  simp only [Caller.inner, drawn_passing, drawn_layer]; rfl
theorem at_ascon (ha : AtAsconAny) (E) : (keyedOn X In e).listingAny m (beside E (.fixed (both Ascon.P))) (A.lister Γ J rc W once) =
    (frame X In e he h₁ h₂).keyed.listingAny m E (reduction (frame X In e he h₁ h₂) m Γ Γ' J rc W once (0 : Block) (unif Cipher.Dg) A.real) := by
  refine ((ha _ _ _ _ X In e he h₁ h₂ E m).1 _).trans (Prog.Same.pr (.right _ fun y => .left (.serve ?_ _ _) _) E)
  have := drawn_inner Γ J rc W once A (fun a => .pure (both Ascon.P a)) y.1
  refine Eq.mp (congrArg (Prog.Same _) this) ?_
  refine Eq.mpr (congrArg (Prog.Same · _) (via_via ..)) (Prog.Same.via_host _ fun c => ?_)
  rcases c with (c | m) | a
  · simp only [left, via_call]; exact .refl _
  · simp only [Core.right, via_call]; exact .refl _
  · simp only [left, Core.right, via_call]; exact (Prog.Same.sample_pure _ pure).symm
theorem ideal_bound (hl : ListingAny128) {E : Env Z V} (hE : Whole E) (hf : fat X In e E ≤ 1 / 2 ^ 234) {h v q n l g b j t na} (s : A.Spends h v q n l g)
    (hb : ∀ pk, Law.Calls Sum.isRight ((frame X In e he h₁ h₂).read pk) b) (hj : ∀ z, (W.salted z).length ≤ j)
    (ht : ∀ u z, (Γ.guess u z).length ≤ t) (ha : ∀ s π, Law.Calls (fun _ => true) (W.audit s π) na) :
    (keyedOn X In e).listingAny m (idealWorld X In E) (A.lister Γ J rc W once) ≤
      idealErrAny h (v + q + 2 * n + l + 3 * m + 1) (n + l) m (g + j * (q + m * b)) (t * (q + m * b + n * na)) := by
  have hd (m : Bool × Block) (r : Block) : r ∈ (unif Block).support := PMF.mem_support_uniformOfFintype r
  have c (pk) := drawn_inner Γ J rc W once A (fun _ => unif Block) pk ▸ reductionCounts _ _ _ _ _ _ _ _ (frame X In e he h₁ h₂) _ _ Γ' Γ J rc m W once
    (0 : Block) _ (unif Cipher.Dg) (fun k => drawn (fun _ => unif Block) (A k)) q n l g b pk hb (fun k => calls_drawn _ (s.proof k))
    (fun k => calls_drawn _ (s.request k)) (fun k => calls_drawn _ (s.challenge k)) fun k => calls_drawn _ (s.outer k)
  have short (pk) : Ends (·.length ≤ t * (q + m * b + n * na)) (A.lister Γ J rc W once pk) := by
    unfold Caller.lister; refine Ends.via ?_ _; exact ends_of_drawn hd ((c pk).2.2.1 t na ht ha)
  have r (pk) := calls_of_drawn hd (c pk).1
  have cut : (keyedOn X In e).listingAny m (idealWorld X In E) (fun k => List.take (t * (q + m * b + n * na)) <$> A.lister Γ J rc W once k) = _ :=
    Prog.Same.pr (.right _ fun _ => .left (.serve (Ends.same ((short _).imp fun _ => List.take_of_length_le)) _ _) _) _
  refine cut.symm.trans_le ((hl _ _ _ _ X In e E he h₁ h₂ hE m _ h (v + 2 * m * 1 + (q + n) * (1 + 0) + (n + l)) (n + l) (g + j * (q + m * b)) _
    (fun pk => ⟨Law.calls_map.2 ?_, Law.calls_map.2 ?_, Law.calls_map.2 ?_, Law.calls_map.2 ?_, Hop.leaves_map _ fun _ => List.length_take_le ..⟩)
    hf).1.trans_eq (by congr 1; ring))
  · refine Nizk.calls_via_one (fun c => ?_) (passing_calls _ (passing_calls _ (layer_calls _ s.perm)) pk)
    rcases c with (c | m | m | m) | a <;> first | exact Hop.calls_call _ le_rfl | exact m.elim
  · refine calls_via_two (fun c => ?_) (calls_of_drawn hd ((c pk).2.2.2.2 points v _ _ _ _ _ point_costs fun k => calls_drawn _ (s.points k))) (r pk)
    rcases c with ((((m | m | m) | m) | m) | m | m | m) | a <;> exact Hop.calls_call _ le_rfl
  · refine Nizk.calls_via_one (fun c => ?_) (r pk)
    rcases c with (c | m | m | m) | a <;> exact Hop.calls_call _ le_rfl
  · refine Nizk.calls_via_one (fun c => ?_) (calls_of_drawn hd ((c pk).2.1 j hj))
    rcases c with (c | m | (m | m) | m) | a <;> first | exact Hop.calls_call _ le_rfl | exact m.elim
theorem crateBridge (hf : Flawed) (ha : AtAsconAny) (hl : ListingAny128) : CrateBridge := fun In _ m u _ ν hc hw hν A h v q n l g s => by
  have a := stream_calls (params In u)
  refine ⟨(crateSecret hf In m u ν hc hw hν _ q n ⟨fun k => calls_drawn _ (s.proof k), fun k => calls_drawn _ (s.request k)⟩).trans_eq
    (congrArg (_ + · + _) (at_ascon _ _ _ _ _ A ha _).symm), (ideal_bound _ _ _ _ _ A hl (Proof.whole_beside (Proof.whole_random _)
      (Proof.whole_beside (Proof.whole_table ..) (Proof.whole_table ..))) ((Ideal.Main.thin In).2 _) s (b := 2 * (320 * 1)) (j := 1)
      (isRight_eq ▸ read_calls (a _ 1 fun _ => le_rfl) (a _ 1 fun _ => le_rfl)) (fun z => ?_) (fun _ _ => List.length_take_le ..)
      fun s π => Cipher.calls_verify (P := params In u) s π).trans_eq (by rw [one_mul, ← add_assoc])⟩
  rcases z with z | z; (cases z <;> simp [wary, Cipher.salted]); simp [wary, Cipher.salted]
theorem hashedBridge (hf : Flawed) (ha : AtAsconAny) (hl : ListingAny128) : HashedBridge := fun In m G c z co t ε H A h v q n l g s =>
  ⟨(hashedSecret hf In m G c z co t ε H _ q n ⟨fun k => calls_drawn _ (s.proof k), fun k => calls_drawn _ (s.request k)⟩).trans_eq
    (congrArg (_ + · + _) (at_ascon _ _ _ _ _ A ha _).symm), (ideal_bound _ _ _ .none _ A hl (Proof.whole_random _) ((Ideal.Main.thin In).1 _ _ _) s
      (b := 0) (j := 0) (na := 0) (isRight_eq ▸ hash_read In) (fun _ => le_rfl) (fun _ _ => List.length_take_le ..) fun _ _ => trivial).trans_eq (by simp)⟩
end Vrf.Symmetric.Many
