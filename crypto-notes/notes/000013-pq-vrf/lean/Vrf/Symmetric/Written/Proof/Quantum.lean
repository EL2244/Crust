import Vrf.Symmetric.Written.Proof.Holding
/-! # The quantum bound on bytes -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Vole Qrom Quantum Function
open Common hiding right
variable {I J Q G M α β : Type} {R : Q → Type} {RG : G → Type} {RM : M → Type} {S : Regs}
/-- What keeps_of asks of a layer. -/
structure Light (L : Layer I R α J RG β) (o m : Q → Bool) (o' m' : G → Bool) : Prop where
  (first : ∀ j, ∃ y, L.first j = pure y) (last : ∀ a s, ∃ b, L.last a s = pure b) (pw : Law.Pointwise o (Sum.elim o' all) 1 L.host)
  (ho : ∀ x s, Law.Calls (Sum.elim o' fun _ => false) (L.host x s) (o x).toNat)
  (hm : ∀ x s, Law.Calls (Sum.elim m' fun _ => false) (L.host x s) (m x).toNat)
theorem Light.keeps {L : Layer I R α J RG β} {o m o' m'} (h : Light L o m o' m') : Keeps L o m o' m' := keeps_of h.1 h.2 h.3 h.4 h.5
theorem plain_to {a : Q → Bool} {a' : G → Bool} {u : (x : Q) → Prog G RG (R x)} (hu : ∀ x, a x → ∃ (y : G) (f : RG y → R x), a' y ∧ u x = .ask y fun r => .ret (f r))
    {p : Prog Q R β} {j} (h : Law.Plain a p j) : Law.Plain a' (p.via u) j := by
  induction p generalizing j with
  | ret => trivial
  | draw => exact h.elim
  | ask x k ih =>
    obtain ⟨y, f, c, e⟩ := hu x h.1
    simp only [Prog.via, e]
    exact ⟨c, h.2.1, fun r => ih _ (h.2.2 _)⟩
/-- How passingLayer lifts the layer's code. -/
def rise {Z : Type} {V : Z → Type} : (x : G ⊕ Z) → Prog ((G ⊕ M) ⊕ Z) (Two (Two RG RM) V) (Two RG V x)
  | .inl x => left (left (call x)) | .inr z => right (call z)
theorem passing_rise (L : Layer I R α J RG β) : (∀ j, (passingLayer RM L).first j = (L.first j).via rise) ∧
    (∀ a s, (passingLayer RM L).last a s = (L.last a s).via rise) ∧ ∀ x s, (passingLayer RM L).host (.inl x) s = (L.host x s).via rise :=
  ⟨fun _ => congrArg (Prog.via · _) (funext fun | .inl _ | .inr _ => rfl), fun _ _ => congrArg (Prog.via · _) (funext fun | .inl _ | .inr _ => rfl),
    fun _ _ => congrArg (Prog.via · _) (funext fun | .inl _ | .inr _ => rfl)⟩
theorem Light.passing {L : Layer I R α J RG β} {o m o' m'} (h : Light L o m o' m') :
    Light (passingLayer RM L) (Sum.elim o all) (Sum.elim m fun _ => false) (Sum.elim o' all) (Sum.elim m' fun _ => false) := by
  have up {c' : G → Bool} {e : M → Bool} {γ} {p : Prog _ (Two RG L.V) γ} {k} (v : Law.Calls (Sum.elim c' fun _ => false) p k) :
      Law.Calls (Sum.elim (Sum.elim c' e) fun _ => false) (p.via (rise (RM := RM))) k :=
    Nizk.calls_via_one (fun | .inl _ => Hop.calls_call _ le_rfl | .inr _ => Hop.calls_call _ le_rfl) v
  obtain ⟨r₁, r₂, r₃⟩ := passing_rise (RM := RM) L
  refine ⟨fun j => let ⟨y, e⟩ := h.first j; ⟨y, (r₁ j).trans (congrArg (Prog.via _) e)⟩,
    fun a s => let ⟨y, e⟩ := h.last a s; ⟨y, (r₂ a s).trans (congrArg (Prog.via _) e)⟩,
    ?_, fun | .inl x, s => (r₃ x s).symm ▸ up (h.ho x s) | .inr _, _ => ⟨le_rfl, fun _ => trivial⟩,
    fun | .inl x, s => (r₃ x s).symm ▸ up (h.hm x s) | .inr _, _ => ⟨le_rfl, fun _ => trivial⟩⟩
  rintro (x | x) s c
  · obtain ⟨f, p, e⟩ := h.pw x s c
    refine ⟨_, plain_to ?_ p, (r₃ x s).trans ((congrArg (Prog.via _) e).trans (via_map ..))⟩
    rintro (y | y) c; exacts [⟨.inl (.inl y), id, c, rfl⟩, ⟨.inr y, id, rfl, rfl⟩]
  · exact ⟨left (right (call x)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
/-- The answer to a string: one call, of a typed oracle or of a private one. -/
theorem light_back {Z N : Type} {V : Z → Type} {RN : N → Type} {p : Prog (Q ⊕ Z) (Two R V) α} (h : Law.Plain (fun _ => true) p 1) :
    let f := p.via (R' := Two (Two R RN) V) fun | .inl c => left (call (R := Two R RN) (.inl c)) | .inr z => right (call z)
    Law.Plain (Sum.elim Sum.isLeft all) f 1 ∧ Law.Calls (Sum.elim Sum.isLeft fun _ => false) f 1 ∧
      Law.Calls (Sum.elim Sum.isRight fun _ => false) f 0 :=
  ⟨plain_to (by rintro (y | y) -; exacts [⟨.inl (.inl y), id, rfl, rfl⟩, ⟨.inr y, id, rfl, rfl⟩]) h, (Writing.reads_back h).calls,
    Nizk.calls_via_zero (fun | .inl _ | .inr _ => Hop.calls_call _ le_rfl) _⟩
theorem writtenAttackers : WrittenAttackers := fun _ _ _ _ _ _ _ C back _ _ ρ U H => by
  beta_reduce; intro L L'
  have a : Light L Sum.isLeft Sum.isRight Sum.isLeft Sum.isRight := ⟨fun _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩,
    fun | .inl y, _, _ => ⟨_, (light_back (H.one y)).1, rfl⟩,
    fun | .inl y, _ => lawCalls_map _ (light_back (H.one y)).2.1 | .inr _, _ => ⟨le_rfl, fun _ => trivial⟩,
    fun | .inl y, _ => lawCalls_map _ (light_back (H.one y)).2.2 | .inr _, _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have b : Light L' Sum.isLeft Sum.isRight Sum.isLeft Sum.isRight := ⟨fun _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩,
    fun | .inl y, _, _ => ⟨_, (light_back (H.one y)).1, rfl⟩,
    fun | .inl y, _ => lawCalls_map _ (light_back (H.one y)).2.1 | .inr (.inl _), _ | .inr (.inr _), _ => ⟨le_rfl, fun _ => trivial⟩,
    fun | .inl y, _ => lawCalls_map _ (light_back (H.one y)).2.2 | .inr (.inl _), _ | .inr (.inr _), _ => ⟨le_rfl, fun _ => trivial⟩⟩
  exact ⟨a.keeps, b.keeps, fun _ _ => ⟨a.passing.keeps, b.passing.keeps⟩⟩
variable (π : (m : M) → RM m)
theorem shadow_solve (t : Tree S (Q ⊕ M) (Two R RM) α) (ψ) : (solve π t).shadow ψ = (t.shadow ψ).via (solving π) := by
  induction t generalizing ψ with
  | ret => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b ψ)
  | ask x k ih => cases x; exacts [congrArg (Prog.ask _) (funext fun b => ih b ψ), ih _ ψ]
  | act m op k ih => exact congrArg (Prog.draw _) (funext fun b => ih b _)
  | layer l f k ih => simp only [solve, Tree.shadow, via_bind, via_every, ih]
theorem solving_layer (L : Layer I R α J RG β) (p j) :
    ((passingLayer RM L).run p j).via (solving π) = L.run (fun i => (p i).via (solving π)) j := by
  obtain ⟨r₁, r₂, r₃⟩ := passing_rise (RM := RM) L
  have l {γ} (p : Prog _ (Two RG L.V) γ) : (p.via rise).via (Proof.onLeft (solving π)) = p := by
    rw [via_via]; refine .trans (congrArg (p.via ·) (funext fun x => ?_)) (via_self p)
    cases x <;> simp only [left, Core.right, via_call, Proof.onLeft, solving, rise]
  refine (AsconVrf.aside_via ..).trans (congrArg (aside L.ν) ((via_bind ..).trans ((congrArg (· >>= _) ((congrArg _ (r₁ j)).trans (l _))).trans (bind_congr fun y =>
    (via_bind ..).trans ((congrArg (_ >>= ·) (funext fun r => (congrArg _ (r₂ ..)).trans (l _))).trans (congrArg (· >>= _) ?_))))))
  refine (via_serve ..).trans (.trans (congrArg (Prog.serve · _ _) (funext₂ fun x s => ?_)) (serve_via ..).symm)
  cases x
  · exact (congrArg _ (r₃ ..)).trans ((l _).trans (serve_call ..).symm)
  · rfl
theorem same_solved {L : Layer I R α J RG β} {A B} (e : ∀ j, Same ((passingLayer RM L).run (Attacker.shadow A) j) (Attacker.shadow B j)) (j) :
    Same (L.run (solved π A).shadow j) ((solved π B).shadow j) := by
  have this (i) : (solved π A).shadow i = (A.shadow i).via (solving π) := shadow_solve ..
  rw [funext this, ← solving_layer]
  exact Same.trans (Prog.Same.via (e j) _) (.of_eq (shadow_solve ..).symm)
theorem tested_same {T : System Q R} (μ) (E : Env Q R) {p p' : T.Tester} (e : ∀ k, Same (p k) (p' k)) :
    T.pseudorandom E μ p = T.pseudorandom E μ p' := by
  have P := (Core.plays _ Unit _ _ _ Prop _ R Sum.isLeft).2.2.2.2 _ _ e
  rw [System.pseudorandom, System.pseudorandom, Prog.Same.pr (P.1 _ ()), Prog.Same.pr (P.1 (T.test μ false) ())]
namespace Coded
open AsconVrf
theorem carries : Carries := fun s In bytes m q d h n hb => by
  intro T E μ L L'
  have f := faithful s hb
  have K := writtenAttackers _ _ _ _ _ _ _ _ _ _ _ _ (crowd s m) f
  have δ (M : T.Sim) := writtenDelta _ _ _ _ _ _ _ _ _ _ _ _ _ f _ _ _ _ M μ (owned s)
  have t (A) := ((written _ _ _ _ _ _ _ _ _ _ _ _ f (tabled_typed s) (tabled_world s)).2.2 (crowd s m) μ A).1
  refine ⟨fun M => (δ M).2, fun A u => ⟨(K.1 A _ _ _ _ u).1, fun M => ((δ M).1 _).trans (delta_same μ M E (K.1 A _ _ _ _ u).2)⟩,
    fun A u => ⟨(K.2.1 A _ _ _ _ u).1, (t _).trans (tested_same μ E (K.2.1 A _ _ _ _ u).2)⟩, fun π => ⟨fun A u => ?_, fun A u => ?_⟩⟩
  · have c := (K.2.2 _ Perm).1 A _ _ _ _ u
    exact ⟨c.1, fun M => ((δ M).1 _).trans (delta_same μ M E (same_solved π c.2))⟩
  · have c := (K.2.2 _ Perm).2 A _ _ _ _ u
    exact ⟨c.1, (t _).trans (tested_same μ E (same_solved π c.2))⟩
theorem quantum : Quantum := fun s In _ _ _ bytes q d h n hb ν hν => by
  intro u root
  obtain ⟨a, b, c, -⟩ := carries s In bytes 1 q d h n hb
  refine ⟨a _ 3 (by decide) (honestly_still In u), fun A v => ?_, fun A v => ?_⟩
  · exact ((b A v).2 _).trans_le (crateQuantum In u ν _ q d h n (setting_crate s) (setting_wired s) hν (b A v).1.1 (b A v).1.2).2
  · have := crateTester In u ν _ q d h n (setting_crate s) (setting_wired s) hν (c A v).1.1 (c A v).1.2
    exact ⟨this.1, (congrArg abs (c A v).2).trans_le this.2⟩
theorem joined : Joined := fun s In _ _ _ bytes q d h n hb hI => by
  intro u W r hr hn hW root
  obtain ⟨b, c⟩ := (carries s In bytes 1 q d h n hb).2.2.2 (both Ascon.P)
  refine ⟨fun A v => ?_, fun A v => ?_⟩
  · intro γ δ
    have := crateJoined In u 2 _ q d h n (setting_crate s) (setting_wired s) two_pos (b A v).1.1 (b A v).1.2 hI r hr hn hW
    have e : δ = _ := (b A v).2 (honestly In u)
    exact ⟨e.trans_le this.1, fun x y => e.trans_le (this.2 x y)⟩
  · intro B γ adv
    have := testerJoined In u _ q d h n (setting_crate s) (setting_wired s) (c A v).1.1 (c A v).1.2 hI
    have e : adv = _ := congrArg abs (c A v).2
    exact ⟨this.1, e.trans_le (this.2 r hr hn hW).1, fun x y => e.trans_le ((this.2 r hr hn hW).2 x y)⟩
end Coded
end Vrf.Symmetric
