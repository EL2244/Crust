import Vrf.Symmetric.ManyQuantum.Proof.Named
import Vrf.Symmetric.ManyQuantum.Statement.Ascon
/-! # The Ascon VRF with hashed trees, for many owners -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf.Many
open Classical Vole Qrom
open Vrf.Core hiding Played
open Common hiding right
open Nizk (rom)
variable {In Z : Type} {V : Z → Type} {m : ℕ}
theorem played_less {I Q α : Type} {R : Q → Type} {a o o' : Q → Bool} (hm : ∀ x, o' x → o x) {p : I → Prog Q R α} {j q d h}
    (c : Played a o j q d h p) : Played a o' j q d h p := by
  have r {γ : Type} {f : Prog Q R γ} {j} (u : Reads a o f j) : Reads a o' f j := by
    induction f generalizing j with
    | ret => trivial
    | draw => exact u.elim
    | ask x k ih =>
      have : (o' x).toNat ≤ (o x).toNat := by have := hm x; cases h1 : o' x <;> cases h2 : o x <;> simp_all
      exact ⟨u.1, this.trans u.2.1, fun y => (ih y (u.2.2 y)).mono (by omega)⟩
  obtain ⟨B, b, e⟩ := c
  exact ⟨B, ⟨b.1, fun i => (caps_mark (b.2 i) hm).mono (fun _ => r) le_rfl le_rfl le_rfl⟩, e⟩
theorem at_each {I Q α : Type} {R : Q → Type} {a o : Q → Bool} {p : I → Prog Q R α} {j q d h} (c : Played a o j q d h p) (i) :
    Counted a o j q d h (p i) := ((playing.1 ..).2.2.2.2 _ c).1 i
theorem more {I Q α : Type} {R : Q → Type} {a o : Q → Bool} {p : I → Prog Q R α} {j q d h h'} (c : Played a o j q d h p) (u : h ≤ h') :
    Played a o j q d h' p := ((playing.1 ..).2.2.2.2 _ c).2.2 _ _ _ _ le_rfl le_rfl le_rfl u
/-- Each call is answered by one call. -/
theorem played_via {I Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {a o : Q → Bool} {a' o' : Q' → Bool} {p : I → Prog Q R α} {q d h}
    (c : Played a o 1 q d h p) {f : (x : Q) → Prog Q' R' (R x)} (pw : ∀ x, a x → Reads a' o' (f x) (o x).toNat)
    (u : ∀ x, Law.Calls o' (f x) (o x).toNat) : Played a' o' 1 q d h fun i => (p i).via f := by
  obtain ⟨B, k, e⟩ := c
  let host (x : Q) (s : Unit) := (·, s) <$> f x
  have pw' x s (hx : a x) : ∃ g, Reads a' o' g (if o x then 1 else 0) ∧ host x s = (·, s) <$> g :=
    ⟨f x, by cases ho : o x <;> simpa [ho] using pw x hx, rfl⟩
  have key {t : Quantum.Tree B.S Q R α} {q d h} (ht : t.Caps o (Reads a o · 1) q d h) :
      (t.serve host (fun a _ => .ret a) ()).Caps o' (Reads a' o' · 1) q d h := by
    induction t generalizing q d h with
    | ret a => trivial
    | draw p k ih => exact fun b hb => ih b (ht b hb)
    | ask x k ih =>
      exact Quantum.caps_after.2 (Law.spends_of_calls (Law.calls_map.2 (u x)) ht.1 fun r m hm => (ih r.1 (ht.2 _)).mono (fun _ u => u) le_rfl le_rfl hm)
    | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
    | layer l f k ih => exact ⟨fun x => (Reads.served pw' (ht.1 x)).2 (), ht.2.1, ht.2.2.1, ih ht.2.2.2⟩
  refine ⟨⟨B.S, B.start, fun i => (B.tree i).serve host (fun a _ => .ret a) ()⟩, ⟨k.1, fun i => key (k.2 i)⟩, fun i τ g t => ?_⟩
  refine .trans ?_ ((Quantum.shadow_serve (fun a _ => .ret a) (k.2 i) (fun f v => (Reads.served pw' v).1) B.start ()).lawWith_eq g t)
  rw [serve_still, Law.map_bind, bind_ret, lawWith_via, lawWith_via]
  exact e i ..
theorem spread_pk : Spread (unif PK) (1 / 2 ^ 448) := fun a => by
  have : Fintype.card PK = 2 ^ 448 := by
    simp only [PK, Math.Bits, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add]
  simp only [unif, PMF.uniformOfFintype_apply, this, ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_div, le_refl]
variable [∀ z, Finite (V z)] [∀ z, Nonempty (V z)] {ν : (z : Z) → PMF (V z)}
/-- The claims of ManyIdeal that are used here. -/
structure Ideal : Prop where (at' : AtAsconAny) (telling : TellingAny) (figure : TellingAny128) (thin : Thin) (flawed : Flawed)
abbrev Tested (In : Type) (V : Z → Type) (m : ℕ) := (hashFrame In V).keyed.testedAny m
theorem budget {B : Calling (Tested In V m)} {q d h u n} (h₁ : ∀ pk, Law.Calls (onOracle asks) (B pk) n)
    (h₂ : Played (Sum.elim (Tested In V m).mark all) (Sum.elim tests fun _ => true) 1 q d h B)
    (h₃ : Played (Sum.elim (Tested In V m).mark all) (Sum.elim (hashes points) fun _ => false) 1 q d u B) : BudgetAny (ordered m B) q d h q d u n := by
  let S := (keyedOn (V := V) direct In (·.elim)).testedAny m
  let f : (c : ((Hash In ⊕ Z) ⊕ (Tested In V m).Ask) ⊕ Bool × Block) → Prog _ (Two (OnP (V := V) direct In) S.Reply)
      (Two (Two (Two (Ans direct In) V) (Tested In V m).Reply) (fun _ => Block) c) := fun
    | .inl (.inl c) => left (left (call c)) | .inr a => left (right (call a)) | .inl (.inr c) => right (call c)
  have lift {o o' k} (e₁ : ∀ c, o' (.inl (.inl c)) = o (.inl (.inl c))) (e₂ : ∀ c, o' (.inl (.inr c)) = o (.inr c))
      (e₃ : ∀ c, o' (.inr c) = o (.inl (.inr c))) (c : Played (Sum.elim (Tested In V m).mark all) o 1 q d k B) :
      Played S.mark o' 1 q d k (ordered m B) := by
    refine played_via c ?_ ?_
    · rintro ((x | x | x | x) | x) hx
      exacts [⟨rfl, (congrArg _ (e₁ x)).le, fun _ => trivial⟩, (nomatch hx), (nomatch hx),
        ⟨rfl, (congrArg _ (e₃ (.peek x))).le, fun _ => trivial⟩, ⟨rfl, (congrArg _ (e₂ x)).le, fun _ => trivial⟩]
    · rintro ((x | x) | x)
      exacts [⟨(congrArg _ (e₁ x)).le, fun _ => trivial⟩, ⟨(congrArg _ (e₃ x)).le, fun _ => trivial⟩, ⟨(congrArg _ (e₂ x)).le, fun _ => trivial⟩]
  exact ⟨lift (by rintro (_ | _) <;> rfl) (fun _ => rfl) (by rintro (_ | _ | _) <;> rfl) h₂,
    at_each (lift (by rintro (((_ | _ | _) | _) | _) <;> rfl) (fun _ => rfl) (by rintro (_ | _ | _) <;> rfl) h₃),
    fun pk => Nizk.calls_via_one (by rintro ((_ | _ | _ | _) | _) <;> exact ⟨le_rfl, fun _ => trivial⟩) (h₁ pk)⟩
theorem lands (I : Ideal) {Y : Type} {μ : PMF Y} {S : System _ (Normal.Hash (Two (Ans direct In) V) ((PK × In) × Block) Y)} {M : S.Sim} {law A B₀}
    {B : Calling (Tested In V m)} {ε : (W n W' : ℝ) → ℝ} {q d h u n : ℕ} (still : M.Still law 3)
    (gap : let E := rom (.random (AsconVrf.law direct In)) ν
      M.delta (Normal.world E _ μ) law A ≤ ε (work q d h) n (work q d (h + n + 1)) + (hashFrame In V).keyed.flawed m (offset · ≠ 0) E +
        (hashFrame In V).keyed.tellingAny m E (unif _) (unif _) B₀ + √(work q d h / 2 ^ 320) + m.choose 2 * (1 / 2 ^ 448))
    (e : ∀ pk, B.real pk = B₀ pk) (bud : BudgetAny (ordered m B) q d h q d u n) : Lands ν m μ M law A B₀ B ε q d h u n := by
  have t := (I.thin In).1 Z V (.random ν)
  have f := (I.flawed In m).2 Z V ν
  refine ⟨still, by simp only [keyErr] at gap ⊢; rw [mul_one_div] at gap; linarith,
    .symm (((I.at' _ _ V _ direct In _ (·.elim) (fun _ => trivial) (fun _ => trivial) _ m).2 ..).trans ?_), bud,
    (I.telling _ _ V _ direct In (·.elim) (.random ν) (·.elim) (fun _ => trivial) (fun _ => trivial) (Proof.whole_random ν) _ _ _ _ _ _ _ _ _ bud).trans
      (add_le_add le_rfl ((mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _)).trans (mul_one_div ..).le)), fun W a b c w =>
    I.figure _ _ V _ direct In (·.elim) (.random ν) (·.elim) (fun _ => trivial) (fun _ => trivial) (Proof.whole_random ν) _ _ _ _ _ _ _ _ _ W bud a b c w t⟩
  have same (pk) : (computed direct In (ordered m B pk)).Same (B₀ pk) := by
    refine Eq.mp (congrArg (Prog.Same _) (e pk)) (Eq.mpr (congrArg (Prog.Same · _) (via_via ..)) (Prog.Same.via_host _ fun c => ?_))
    rcases c with (c | k) | a
    · simp only [left, via_call]; exact .refl _
    · simp only [Core.right, via_call]; exact .refl _
    · simp only [left, Core.right, via_call]; exact (Prog.Same.sample_pure _ pure).symm
  exact congrArg₂ (|· - ·|) (Prog.Same.pr (.right _ fun y => .left (.serve (same _) _ _) _) _)
    (Prog.Same.pr ((Prog.Same.serve (.right _ fun y => .left (.serve (same _) _ _) _) _ _).map _) _)
section
variable {W P K SK : Type} {F : Frame (Ans direct In) V W K} {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K) (gen key)
  (prove : SK → F.St → W → Prog Z V (Option P)) {Y : Type} (μ : PMF Y)
  {A : Calling (((F.owned Γ SK gen key prove).hashed Y).system ((F.owned Γ SK gen key prove).lasting m false true))} {q d h n} (u : Meets A q d h n)
include u
theorem Meets.old : A.Meets q d h n := ⟨at_each u.1, u.2⟩
theorem Meets.real : (∀ k, Counted Sum.isLeft (belowOuter onZ) 1 q d h (A.real k)) ∧ (∀ k, Counted Sum.isLeft Normal.onHash 1 q d h (A.real k)) ∧
    Sends Sum.isLeft A.real n :=
  have c k := counted_drawn (both Ascon.P) (at_each u.1 k)
  ⟨fun k => counted_less (by rintro (((_ | _) | _) | _) u <;> first | rfl | cases u) (c k),
    fun k => counted_less (by rintro ((_ | _) | _) u <;> first | rfl | cases u) (c k), fun k => calls_drawn _ (sends_iff.1 u.2 k)⟩
/-- The player that holds H′, with the calls of P passed on. -/
theorem Meets.held (o b) (ho : ∀ c, o (.inr c) = false) : Played (Sum.elim Sum.isLeft all) (Sum.elim o fun _ => b) 1 q d h
    ((passingLayer _ (Normal.toValues (S := F.several m Γ gen key prove) id Normal.named μ)).run A) := by
  have : ∀ c, Nonempty (Two (Normal.Hash (Two (Ans direct In) V) ((F.PK × F.In) × F.Val) Y)
      (((F.owned Γ SK gen key prove).hashed Y).system ((F.owned Γ SK gen key prove).lasting m false true)).Reply c) := by
    rintro (((c | c) | c) | e | (_ | _) | p)
    exacts [inferInstance, inferInstance, ⟨μ.support_nonempty.some⟩, ⟨none⟩, ⟨(none, ())⟩, ⟨none⟩, ⟨()⟩]
  have : ∀ c, Nonempty (Two (Two (Normal.Hash (Two (Ans direct In) V) ((F.PK × F.In) × F.Val) Y)
      (((F.owned Γ SK gen key prove).hashed Y).system ((F.owned Γ SK gen key prove).lasting m false true)).Reply) (fun _ : Bool × Block => Block) c) :=
    fun | .inl c => this c | .inr _ => inferInstance
  simpa using played_layer ((holder_lift Γ gen key prove μ ho).layer b)
    (by rintro (((c | c) | c) | c) u; exacts [inferInstance, inferInstance, (nomatch u), inferInstance])
    (played_less (by rintro (((_ | _) | _) | _) u <;> first | rfl | cases u) u.1) u.2
end
theorem read_points (pk) : Law.Calls (Sum.elim points fun _ => false) ((hashFrame In V).read pk) 1 :=
  ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
/-- The teller, with the calls of P passed on. -/
theorem told {D : Told (Ans direct In) V} {X : D.Mimic} (x : X.Ok) {B : Calling (D.crowd m)} {q d h h' n} (s : Sends (Sum.elim Sum.isLeft all) B n)
    (c₁ : Played (Sum.elim Sum.isLeft all) (Sum.elim onZ fun _ => true) 1 q d h B)
    (c₂ : Played (Sum.elim Sum.isLeft all) (Sum.elim (onG points) fun _ => false) 1 q d h' B) : let B' := (passing _ (X.teller m)).run B
    (∀ pk, Law.Calls (onOracle asks) (B' pk) n) ∧ Played (Sum.elim (D.F.keyed.testedAny m).mark all) (Sum.elim tests fun _ => true) 1 q d h B' ∧
    ((∀ pk, Law.Calls (Sum.elim points fun _ => false) (D.F.read pk) 1) → (∀ pk c x y, Law.Calls points (D.F.claim pk c x y) 1) →
      (∀ s k, Law.Calls points (D.F.witness s k) 0) →
      Played (Sum.elim (D.F.keyed.testedAny m).mark all) (Sum.elim (hashes points) fun _ => false) 1 q d (h' + 2 * n + m) B') :=
  have : ∀ c, Nonempty (Two (Two (Two (Ans direct In) V) (D.crowd m).Reply) (fun _ : Bool × Block => Block) c) :=
    fun | .inl c => Told.crowdReplies c | .inr _ => ⟨(0 : Block)⟩
  ⟨fun pk => calls_of_drawn full ((drawn_passing ..).symm ▸ x.asks (fun k => calls_drawn _ (sends_iff.1 s k)) pk),
    by simpa using (x.tests.pass true).played c₁ s, fun hr hw h0 => more (((x.hashes hr hw h0).pass false).played c₂ s) (by omega)⟩
theorem reduction (I : Ideal) : Reduction := fun In G c z co sa C dg n₀ one ε hq m Y μ q d h n => by
  intro D D'
  have f := forms In G c z co sa C dg n₀
  have k := Symmetric.Many.hashed _ _ _ _ _ _ _ _ _ _ (leanFaker G z C dg n₀ sa co) ((form In G c z co sa).tells C _) (hashFrame In _)
    (Vole.Outer.fixed (S := (form In G c z co sa).S) (rel In G.K) ((), fun _ _ => ())).hiding ((), fun _ _ => ()) id (offset · ≠ 0) (0 : Block)
  have counts {D : Told (Ans direct In) (Hashes In G c z co sa)} (A : Calling (D.outputsAny m Y)) (u : Meets A q d h n) :=
    told D.tells_ok (held D.Γ D.gen D.key D.prove μ (u.old ..)).1 (u.held _ _ _ _ μ onZ true fun _ => rfl) (u.held _ _ _ _ μ (onG points) false fun _ => rfl)
  have e {D : Told (Ans direct In) (Hashes In G c z co sa)} (A : Calling (D.outputsAny m Y)) (pk) :
      (passed m D.tells μ A).real pk = D.tells.reduce m μ A.real pk := by
    simp only [Calling.real, passed, drawn_passing, drawn_layer]; rfl
  refine ⟨fun A u => ?_, fun o A u => ?_⟩
  · obtain ⟨a, b⟩ := Symmetric.Many.outputs _ _ _ _ D _ Pt.law f.1 tabled_law _ m k.1 Y μ _ _ _ _ (by positivity) spread_block spread_pk
    have := b _ A.real 1 1 q d h h n (k.2.2 one _ hq).1 (u.real ..).1 (u.real ..).2.1 (u.real ..).2.2
    simp only [hideAt, le_refl, implies_true, if_true, Nat.cast_one, one_mul, mul_one_div (work ..)] at this
    have k := counts A u
    exact lands I a this (e A) (budget k.1 k.2.1 (k.2.2 read_points (fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩) fun _ _ => trivial))
  · obtain ⟨a, b⟩ := Symmetric.Many.outputs _ _ _ _ D' _ Pt.law (f.2.1 o) tabled_law _ m k.2.1 Y μ _ _ _ _ (by positivity) spread_block spread_pk
    have := b _ A.real 1 1 q d h h n (k.2.2 one _ hq).2 (u.real ..).1 (u.real ..).2.1 (u.real ..).2.2
    simp only [hideAt, le_refl, implies_true, if_true, Nat.cast_one, one_mul, mul_one_div (work ..)] at this
    have k := counts A u
    exact lands I a this (e A) (budget k.1 k.2.1 (k.2.2 read_points (fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩) fun _ _ => trivial))
theorem runs (I : Ideal) (h : LeanRuns) : Runs := fun In G c z co sa => by
  intro L hG hf hc _ hs e
  have h₁ : Fintype.card L.Head = 128 := Fintype.card_fin _
  have h₂ : (Fintype.card L.Com : ℝ) = 2 ^ c := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl
  have := reduction I In G c z co sa _ _ _ _ _ (h L e ⟨hG, (constraints In G.K).2.1, hf, hc⟩ (by cases sa <;> exact hs))
  simp only [h₁, h₂] at this; exact this
theorem digested (I : Ideal) (h : LeanSalted) : Digests := fun In G c z co sa => by
  intro L hG hf hc _ hz hb B
  have h₁ : Fintype.card L.Head = 128 := Fintype.card_fin _
  have := reduction I In G c z co sa _ _ _ _ _ (h L B ⟨hG, (constraints In G.K).2.1, hf, hc⟩ hz (by
    rw [Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos hb)).2
  simp only [h₁] at this; exact this
theorem namedAny (I : Ideal) (hS : LeanSalted) : Named := fun In G c z co hc => by
  intro L
  have red (one ε) (hq : L.QHides (digests (S := L.S) _ _) id rfl one ε) : NamedHolds In G c z co (ε L.faker.stuck) := fun m μ A q d h n w => by
    let N := AsconVrf.named In G c z co; let D := whole In G c z co
    have ok : D.Ok := (forms In G c z co .hashed (digests (S := L.S) _ _) id rfl).2.1 hc
    have u := named_ok In G c z co
    have k := Symmetric.Many.hashed _ _ _ _ _ _ _ _ _ _ (leanFaker G z (digests (S := L.S) _ _) id rfl .hashed co) (L.tells _ _) (hashFrame In _)
      (Vole.Outer.fixed (S := L.S) (rel In G.K) ((), fun _ _ => ())).hiding ((), fun _ _ => ()) id (offset · ≠ 0) (0 : Block)
    obtain ⟨a, b⟩ := Symmetric.Many.namedOutputs _ _ _ _ D _ Pt.law ok tabled_law _ m k.2.1 N 2 _ μ _ _ _ _ u (by positivity) spread_block spread_pk
    have := b _ A.real 1 1 q d h h n (k.2.2 one _ hq).2 (w.real ..).1 (w.real ..).2.1 (w.real ..).2.2
    simp only [hideAt, le_refl, implies_true, if_true, Nat.cast_one, one_mul, mul_one_div (work ..)] at this
    have ne : ∀ x, Nonempty (Two (Two (Two (Ans direct In) (Hashes In G c z co .hashed)) (N.crowd m).Reply) (fun _ : Bool × Block => Block) x) := by
      rintro (c | _); exacts [N.namedReplies c, ⟨(0 : Block)⟩]
    have s := (held N.Γ _ _ N.prove μ (w.old ..)).1
    have k := told (h := h) (h' := h + m) D.tells_ok (sends_iff.2 fun k => calls_of_drawn full ((drawn_passing ..).symm ▸
        N.sends_any _ (fun k => calls_drawn _ (sends_iff.1 s k)) k))
      (more (((N.any_onZ ok u).pass true).played (w.held _ _ _ _ μ onZ true fun _ => rfl) s) (by omega))
      (more (((N.any_onG u read_points fun _ _ => ⟨le_rfl, fun _ => trivial⟩).pass false).played (w.held _ _ _ _ μ Sum.isLeft false fun _ => rfl) s)
        (by omega))
    refine lands I a this (fun pk => ?_) (budget k.1 k.2.1 (more (k.2.2 read_points (fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩) fun _ _ => trivial) (by omega)))
    simp only [Calling.real, drawn_passing, drawn_layer]; rfl
  refine ⟨red, fun e hG hf hz hb B => ?_⟩
  subst e
  have h₁ : Fintype.card L.Head = 128 := Fintype.card_fin _
  have := red _ _ (hS L B ⟨hG, (constraints In G.K).2.1, hf, trivial⟩ hz (by
    rw [Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos hb)).2
  simp only [h₁] at this; exact this
end Vrf.Symmetric.AsconVrf.Many
