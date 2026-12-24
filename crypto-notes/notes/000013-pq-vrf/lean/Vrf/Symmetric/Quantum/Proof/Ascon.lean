import Vrf.Symmetric.Quantum.Proof.Top
import Vrf.Symmetric.Quantum.Proof.Pass
import Vrf.Symmetric.Statement.AsconQuantum
import Vrf.Symmetric.Ascon.Proof.Frame
import Vrf.Symmetric.Ideal.Proof.Relay
/-! # The hashed forms, and the Ascon VRF -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Vole Qrom
open Common hiding right
open Nizk (rom)

theorem hashedForms : Hashed := fun G RG S R X T e C sa co M more F U say back good y₀ u => by
  intro D D'
  have hide (one ε) (h : QHides M more one ε) : D.Hides Pt.law (hideAt one ε) := fun E wit p j q d l n hE hw hp => by
    unfold hideAt
    split_ifs with o
    · have := h G Unit RG E wit (fun _ => ()) p j q d l n hE hw hp o
      refine le_of_eq_of_le (congrArg (|· - _|) (Eq.symm ?_)) this
      convert (Prog.Same.sample_unif_equiv (Equiv.funUnique Unit X.Key) fun κ => p.via (proving wit (rekeyed κ))).pr (rom E Pt.law)
      rfl
    · exact abs_sub_le_iff.2 ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (Env.pr_le_one ..), (sub_le_self _ ENNReal.toReal_nonneg).trans (Env.pr_le_one ..)⟩
  refine ⟨⟨u.back, .refl _, fun _ _ => rfl, fun _ _ _ _ => .refl _, u.apart, u.honest, u.fit, u.secret⟩, fun o =>
    ⟨u.back, ?_, fun _ _ => rfl, fun k κ s w => ?_, u.apart, u.honest, u.fit, u.secret⟩, rfl, fun one ε h => ⟨hide one ε h, hide one ε h⟩⟩
  · conv_lhs => rw [← bind_pure D'.gen]
    exact .right _ fun y => (Prog.Same.sample_const _ _).symm
  · have : rekeyed (T := T) (e := e) (C := C) (sa := sa) (co := co) κ (U.st s, say) w = (hashed T e C sa co).prove (U.st s, say) w := by
      cases co
      exacts [(congrArg (· <$> _) (funext fun _ => Option.map_id')).trans (id_map _), o.elim,
        (congrArg (· <$> _) (funext fun _ => Option.map_id')).trans (id_map _)]
    refine .trans ?_ (.of_eq this.symm)
    simp only [D', Ops.system, u.wit]
    exact Prog.Same.sample_pure _ _
namespace AsconVrf
variable {In Z : Type} {V : Z → Type}
instance (g : Hash In) : Finite (Ans direct In g) := by rcases g with (_ | _ | _) | _ <;> infer_instance
instance (g : Hash In) : Nonempty (Ans direct In g) := by rcases g with (_ | _ | _) | _ <;> infer_instance
theorem run_calls {α : Type} (p) : Law.Calls Sum.isRight (run (X := direct) (In := In) (V := V) (α := α) (·.elim) p) 0 :=
  Nizk.calls_via_zero (fun | .inl _ => ⟨le_rfl, fun _ => trivial⟩ | .inr z => z.elim) p
theorem keyApart : Law.Calls Sum.isRight (hashFrame In V).keygen 0 ∧ ∀ pk, Law.Calls Sum.isRight ((hashFrame In V).read pk) 0 :=
  ⟨fun _ _ _ _ => Law.calls_map.2 (run_calls _), fun _ => run_calls _⟩
theorem bad_le {E : Env _ (Two (Ans direct In) V)} (hE : Quantum.Tabled E all) :
    E.Pr ((¬ offset ·.2 ≠ 0) <$> (hashFrame In V).keygen) ≤ 1 / 2 ^ 128 := by
  refine Normal.pr_le_const hE (by positivity) fun g => le_of_eq (.trans (congrArg _ ?_) (mass_offset 0))
  rw [← mean_ind_true, Math.fixed_map, mean_map, ← mean_ind]
  simp only [Math.fixed_seq, Math.fixed_sample, mean_bind, Math.fixed_map, mean_map, mean_const, not_not]
variable (In) (G : Gadget) (c : ℕ) (z : Sizes) (co : Coins z.Key z.Sent) (sa : Salting (St In) z.Sent z.Salt)
  (C : (form In G c z co sa).X.Chain (rel In G.K)) (dg : C.D → z.D) (n₀ : C.counters = z.counters)
instance (x) : Finite (Hashes In G c z co sa x) := Finite.of_fintype (Pt.Ans (S := (form In G c z co sa).S) x)
instance (x) : Nonempty (Hashes In G c z co sa x) := ⟨(Pt.law (S := (form In G c z co sa).S) x).support_nonempty.some⟩
theorem forms : (withKey In G c z co sa C dg n₀).Ok ∧ (co.Unkeyed → (noKey In G c z co sa C dg n₀).Ok) ∧ ∀ one ε,
    (form In G c z co sa).QHides C dg n₀ one ε → let ε := hideAt one (ε (leanFaker G z C dg n₀ sa co).stuck)
    (withKey In G c z co sa C dg n₀).Hides Pt.law ε ∧ (noKey In G c z co sa C dg n₀).Hides Pt.law ε :=
  have := hashedForms _ _ _ _ _ _ _ _ _ _ (leanFaker G z C dg n₀ sa co) ((form In G c z co sa).tells C _) (hashFrame In _)
    (Vole.Outer.fixed (S := (form In G c z co sa).S) (rel In G.K) ((), fun _ _ => ())).hiding ((), fun _ _ => ()) id (offset · ≠ 0) (0 : Block)
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, keyApart, ((framed In _ _ _ _ direct _ _ _ _ G _ _).2.2 _ _ _ _).2,
      fun _ w h => ⟨h.1, h.2 (w, _) ((PMF.mem_support_pure_iff ..).2 rfl)⟩⟩
  ⟨this.1, this.2.1, fun one _ h => this.2.2.2 one _ h⟩
variable {In} [∀ z, Finite (V z)] [∀ z, Nonempty (V z)] {ν : (z : Z) → PMF (V z)}
theorem tabled_law : Quantum.Tabled (Env.random (law direct In)) all := Quantum.Lifting.tabled_random _ _
theorem reduces {D : Told (Ans direct In) V} (ok : D.Ok) {ω η one ε} (hide : D.Hides ν (hideAt one ε)) (sp : Spread η (1 / 2 ^ 320))
    (bad : D.bad (rom (.random (law direct In)) ν) ≤ 1 / 2 ^ 128) : Reduces ν D ω η ε := fun Y μ A q d h n ⟨c, s⟩ => by
  obtain ⟨a, b⟩ := outputs _ _ _ _ D _ ν ok tabled_law Y μ ω η _ (by positivity) sp
  have := b _ A 1 1 q d h h n hide (fun k => counted_less (by rintro (((_ | _) | _) | _) u <;> first | rfl | cases u) (c k))
    (fun k => counted_less (by rintro ((_ | _) | _) u <;> first | rfl | cases u) (c k)) s
  simp only [hideAt, le_refl, implies_true, if_true, Nat.cast_one, one_mul, mul_one_div] at this
  exact ⟨a, by linarith⟩
theorem spread_block : Spread (unif Block) (1 / 2 ^ 320) := fun a => by
  have : Fintype.card Block = 2 ^ 320 := by
    simp only [Block, Ascon.State, Ascon.Lane, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
  simp only [unif, PMF.uniformOfFintype_apply, this, ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_div, le_refl]
theorem reduction : Reduction := fun In G c z co sa C dg n₀ one ε h =>
  have f := forms In G c z co sa C dg n₀
  ⟨reduces f.1 (f.2.2 one ε h).1 spread_block (bad_le (tabled_rom _ tabled_law)),
    fun o => reduces (f.2.1 o) (f.2.2 one ε h).2 spread_block (bad_le (tabled_rom _ tabled_law))⟩
theorem runs (h : LeanRuns) : Runs := fun In G c z co sa => by
  intro L hG hf hc _ hs e
  have h₁ : Fintype.card L.Head = 128 := Fintype.card_fin _
  have h₂ : (Fintype.card L.Com : ℝ) = 2 ^ c := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl
  have := (reduction In G c z co sa _ _ _ _ _ (h L e ⟨hG, (constraints In G.K).2.1, hf, hc⟩ (by cases sa <;> exact hs))).1
  simp only [h₁, h₂] at this; exact this
theorem digested (h : LeanSalted) : Digests := fun In G c z co sa => by
  intro L hG hf hc _ hz hb B
  have h₁ : Fintype.card L.Head = 128 := Fintype.card_fin _
  have := (reduction In G c z co sa _ _ _ _ _ (h L B ⟨hG, (constraints In G.K).2.1, hf, hc⟩ hz (by
    rw [Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos hb)).2).1
  simp only [h₁] at this; exact this
theorem lands (hA : AtAscon) (hT : Telling) (hF : Telling128) (hN : Thin) {B₀} {B : Calling (hashFrame In V).keyed.tested} {q d h n}
    (e : ∀ pk, B.real pk = B₀ pk) (h₁ : ∀ pk, Law.Calls (onOracle asks) (B pk) n)
    (h₂ : ∀ pk, Counted (Sum.elim (hashFrame In V).keyed.tested.mark all) (Sum.elim tests fun _ => true) 1 q d h (B pk))
    (h₃ : ∀ pk, Counted (Sum.elim (hashFrame In V).keyed.tested.mark all) (Sum.elim (hashes points) fun _ => false) 1 q d
      (1 + (1 + 1) * n + h) (B pk)) : Lands ν B₀ B q d h n := by
  let f : (c : ((Hash In ⊕ Z) ⊕ (hashFrame In V).keyed.tested.Ask) ⊕ Bool × Block) → Prog _ (Two (OnP (V := V) direct In)
      (keyedOn (V := V) direct In (·.elim)).tested.Reply) (Two (Two (Two (Ans direct In) V) (hashFrame In V).keyed.tested.Reply) (fun _ => Block) c) := fun
    | .inl (.inl c) => left (left (call c)) | .inr a => left (right (call a)) | .inl (.inr m) => right (call m)
  have lift {o o' m} (e₁ : ∀ c, o' (.inl (.inl c)) = o (.inl (.inl c))) (e₂ : ∀ c, o' (.inl (.inr c)) = o (.inr c))
      (e₃ : ∀ c, o' (.inr c) = o (.inl (.inr c))) (pk) (c : Counted (Sum.elim (hashFrame In V).keyed.tested.mark all) o 1 q d m (B pk)) :
      Counted (keyedOn (V := V) direct In (·.elim)).tested.mark o' 1 q d m (ordered B pk) := by
    have := (Ideal.counted_serve (β := Unit) (host := fun _ x (u : Unit) => (·, u) <$> f x) c (a' := (keyedOn (V := V) direct In (·.elim)).tested.mark) (o' := o') ?_ ?_
      (pre := pure ()) (n := 0) trivial fun _ => ()).map (·.1.1)
    · simp only [pure_bind, serve_still, Functor.map_map, id_map', zero_add] at this; exact this
    · rintro _ ((x | x | x | x) | x) s hx
      exacts [⟨_, by exact ⟨rfl, (congrArg _ (e₁ x)).le, fun _ => trivial⟩, rfl⟩, (nomatch hx), (nomatch hx),
        ⟨_, by exact ⟨rfl, (congrArg _ (e₃ (.peek x))).le, fun _ => trivial⟩, rfl⟩, ⟨_, by exact ⟨rfl, (congrArg _ (e₂ x)).le, fun _ => trivial⟩, rfl⟩]
    · rintro _ ((x | x) | x) s
      exacts [⟨(congrArg _ (e₁ x)).le, fun _ => trivial⟩, ⟨(congrArg _ (e₃ x)).le, fun _ => trivial⟩, ⟨(congrArg _ (e₂ x)).le, fun _ => trivial⟩]
  have bud : Budget (ordered B) q d h q d (h + 2 * n + 1) n :=
    ⟨fun pk => lift (by rintro (_ | _) <;> rfl) (fun _ => rfl) (by rintro (_ | _ | _) <;> rfl) pk (h₂ pk),
    fun pk => lift (by rintro (((_ | _ | _) | _) | _) <;> rfl) (fun _ => rfl) (by rintro (_ | _ | _) <;> rfl) pk
      ((h₃ pk).mono le_rfl le_rfl le_rfl (by omega)),
    fun pk => Nizk.calls_via_one (by rintro ((_ | _ | _ | _) | _) <;> exact ⟨le_rfl, fun _ => trivial⟩) (h₁ pk)⟩
  have t := (hN In).1 Z V (.random ν)
  refine ⟨.symm (((hA _ _ V _ direct In _ (·.elim) (fun _ => trivial) (fun _ => trivial) _).2 ..).trans ?_), bud,
    (hT _ _ V _ direct In (·.elim) (.random ν) (·.elim) (fun _ => trivial) (fun _ => trivial) (Proof.whole_random ν) _ _ _ _ _ _ _ _ bud).trans
      (add_le_add le_rfl t), fun W a b c w =>
    hF _ _ V _ direct In (·.elim) (.random ν) (·.elim) (fun _ => trivial) (fun _ => trivial) (Proof.whole_random ν) _ _ _ _ _ _ _ _ W bud a b c w t⟩
  have same (pk) : (computed direct In (ordered B pk)).Same (B₀ pk) := by
    refine Eq.mp (congrArg (Prog.Same _) (e pk)) (Eq.mpr (congrArg (Prog.Same · _) (via_via ..)) (Prog.Same.via_host _ fun c => ?_))
    rcases c with (c | m) | a
    · simp only [left, via_call]; exact .refl _
    · simp only [Core.right, via_call]; exact .refl _
    · simp only [left, Core.right, via_call]; exact (Prog.Same.sample_pure _ pure).symm
  exact congrArg₂ (|· - ·|) (Prog.Same.pr (.right _ fun y => .left (.serve (same _) _ _) _) _)
    (Prog.Same.pr ((Prog.Same.serve (.right _ fun y => .left (.serve (same _) _ _) _) _ _).map _) _)
theorem full (m : Bool × Block) (r : Block) : r ∈ (unif Block).support := PMF.mem_support_uniformOfFintype r
theorem Calling.Meets.real {D : Told (Ans direct In) V} {Y : Type} {A : Calling (D.outputs Y)} {q d h n} (u : A.Meets q d h n) :
    AsconVrf.Meets A.real q d h n := ⟨fun k => counted_drawn _ (u.1 k), fun k => calls_drawn _ (sends_iff.1 u.2 k)⟩
/-- The player that holds H′, with the calls of P passed on. -/
theorem held {m : ℕ} {W P K SK : Type} {F : Frame (Ans direct In) V W K} {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K) (gen key)
    (prove : SK → F.St → W → Prog Z V (Option P)) {Y} (μ : PMF Y)
    {A : Calling (((F.owned Γ SK gen key prove).hashed Y).system ((F.owned Γ SK gen key prove).lasting m false true))} {q d h n} (u : A.Meets q d h n) :
    let B := (passingLayer _ (Normal.toValues (S := (F.owned Γ SK gen key prove).system ((F.owned Γ SK gen key prove).lasting m false true))
      id Normal.named μ)).run A
    Sends (Sum.elim Sum.isLeft all) B n ∧ ∀ o b, (∀ c, o (.inr c) = false) → ∀ k, Counted (Sum.elim Sum.isLeft all) (Sum.elim o fun _ => b) 1 q d h (B k) := by
  intro B
  have : ∀ c, Nonempty (Two (Normal.Hash (Two (Ans direct In) V) ((F.PK × F.In) × F.Val) Y)
      (((F.owned Γ SK gen key prove).hashed Y).system ((F.owned Γ SK gen key prove).lasting m false true)).Reply c) := by
    rintro (((c | c) | c) | e | (_ | _) | p)
    exacts [inferInstance, inferInstance, ⟨μ.support_nonempty.some⟩, ⟨none⟩, ⟨(none, ())⟩, ⟨none⟩, ⟨()⟩]
  refine ⟨sends_iff.2 fun k => calls_of_drawn full ((drawn_layer ..).symm ▸
    (holder_counts Γ gen key prove μ _ n fun k => calls_drawn _ (sends_iff.1 u.2 k)).1 k), fun o b ho k => ?_⟩
  have := counted_layer (holder_lift Γ gen key prove μ ho) (by rintro ((c | c) | c) u; exacts [inferInstance, inferInstance, nomatch u]) b
    (fun k => counted_less (by rintro (((_ | _) | _) | _) u <;> first | rfl | cases u) (u.1 k)) u.2 k
  simpa only [zero_mul, zero_add] using this
/-- The teller, with the calls of P passed on. -/
theorem passed_counts {D : Told (Ans direct In) V} (ok : D.Ok) {B : Calling D.values} {q d h n} (s : Sends (Sum.elim Sum.isLeft all) B n)
    (c₁ : ∀ k, Counted (Sum.elim Sum.isLeft all) (Sum.elim onZ fun _ => true) 1 q d h (B k))
    (c₂ : ∀ k, Counted (Sum.elim Sum.isLeft all) (Sum.elim (onG points) fun _ => false) 1 q d h (B k)) : let B' := (passing _ D.teller).run B
    (∀ pk, Law.Calls (onOracle asks) (B' pk) n) ∧ (∀ pk, Counted (Sum.elim D.F.keyed.tested.mark all) (Sum.elim tests fun _ => true) 1 q d h (B' pk)) ∧
    ∀ r w, (∀ pk, Law.Calls (Sum.elim points fun _ => false) (D.F.read pk) r) → (∀ pk c x y, Law.Calls points (D.F.claim pk c x y) w) →
      (∀ s k, Law.Calls points (D.F.witness s k) 0) →
      ∀ pk, Counted (Sum.elim D.F.keyed.tested.mark all) (Sum.elim (hashes points) fun _ => false) 1 q d (r + (1 + w) * n + h) (B' pk) := by
  have : ∀ c, Nonempty (Two (Two (Two (Ans direct In) V) D.values.Reply) (fun _ : Bool × Block => Block) c) :=
    fun | .inl _ => inferInstance | .inr _ => inferInstance
  refine ⟨fun pk => calls_of_drawn full ((drawn_passing ..).symm ▸ (tellerLifts _ _ _ _ D _ (fun z => .pure (Classical.arbitrary _)) ok tabled_law _
    1 q d h n fun k => calls_drawn _ (sends_iff.1 s k)).1 pk), fun pk => by simpa using ((teller_tests D).pass true).counted c₁ s pk,
    fun r w hr hw h0 pk => ((teller_hashes D hr hw h0).pass false).counted c₂ s pk⟩
theorem idealGame (hA : AtAscon) (hT : Telling) (hF : Telling128) (hN : Thin) : IdealGame := fun In G c z co sa C dg n₀ Y μ q d h n => by
  have f := forms In G c z co sa C dg n₀
  have counts {D : Told (Ans direct In) (Hashes In G c z co sa)} (ok : D.Ok) (A : Calling (D.outputs Y)) (u : A.Meets q d h n) :=
    have a := held D.Γ D.gen D.key D.prove μ u
    passed_counts ok a.1 (a.2 onZ true fun _ => rfl) (a.2 (onG points) false fun _ => rfl)
  have r (pk) : Law.Calls (Sum.elim points fun _ => false) ((hashFrame In (Hashes In G c z co sa)).read pk) 1 :=
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  have e {D : Told (Ans direct In) (Hashes In G c z co sa)} (A : Calling (D.outputs Y)) (pk) : (passed D μ A).real pk = D.reduce μ A.real pk := by
    simp only [Calling.real, passed, drawn_passing, drawn_layer]; rfl
  exact ⟨fun A u => have k := counts f.1 A u
      ⟨u.real, lands hA hT hF hN (e A) k.1 k.2.1 (k.2.2 1 1 r (fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩) fun _ _ => trivial)⟩,
    fun o A u => have k := counts (f.2.1 o) A u
      ⟨u.real, lands hA hT hF hN (e A) k.1 k.2.1 (k.2.2 1 1 r (fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩) fun _ _ => trivial)⟩⟩
end AsconVrf
end Vrf.Symmetric
