import Vrf.Transparency.Quantum.Proof.Primitive.Signed
import Vrf.Transparency.Quantum.Proof.Modes.Use
import Vrf.Transparency.Quantum.Proof.Modes.Top
import Vrf.Transparency.Quantum.Proof.Cipher
import Vrf.Transparency.Quantum.Proof.Audit
import Vrf.Transparency.Main.Trees
/-! # Theorem 2 and the audit for ideal primitives -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Fintype Labelling
variable {Ω C Q G X U Y Key Pub Z P K S α β : Type} {CA : C → Type} {A : Q → Type} {R : G → Type} {V : Z → Type} {N : ℕ}

theorem ideal_privacy [Fintype Ω] [Nonempty Ω] [∀ c, Nonempty (CA c)] [∀ g, Nonempty (R g)] [Nonempty U] [Countable U] [∀ z, Nonempty (V z)]
    [Nonempty Y] [Nonempty Pub] [NeZero N] {L : Ω → Labelling R U Y Key Pub} {tab : Ω → (c : C) → CA c} {k} (O : Calling CA L tab k)
    (Γ : (ω : Ω) → System (L ω).rel V P K) (T keep cut) {E : Env G R} (νX : X → PMF U) {E₀ : Env Z V} {ε q d h l D m n}
    {A : Attacker R X U Y Key Pub (Two CA V) P N} (hE : Whole E) (h₀ : Whole E₀) (hid : ∀ ω, Hides (Γ ω) T E₀ keep ε)
    (hcut : ∀ l, ∀ s ∈ cut l, s ⊆ l) (sp : Spends cut A q d h l D m n) {δ μ : ℝ}
    (hδ : ∀ j, avg (fun ω => lonely (L ω) (world E νX E₀) j) ≤ δ)
    (hμ : ∀ t (B : Calls CA R X U Y Key Pub V Prop), Counted (Sum.elim all Prober.oracle) (Sum.elim all isTest) 1 q d (h + k * N + (k + 1) * m) B →
      Counted (Sum.elim all Prober.oracle) (Sum.elim (fun _ => false) fun c => isInput c || isLabel c) 1 q d (h + D * l + m) B →
      Law.Calls (Sum.elim (fun _ => false) isLabel) B m → |avg fun ω => fresh (L ω) (world E νX E₀) t (fix (tab ω) B)| ≤ μ) :
    |avg fun ω => advantage _ (Γ ω) (world E νX E₀) keep cut (fixAttacker (tab ω) A)| ≤ 2 * ε q d h n + 2 * N * δ + 4 * N * μ := by
  let F b (two : Bool) (t : Fin N) := (fun r => r.1 ∧ (two → r.2 = some t)) <$> stored keep (run cut b A)
  let B b two (t : Fin N) := O.teller (Classical.arbitrary Ω) T two t (F b two t)
  have ct b two (t : Fin N) := callingTeller Ω C G X U Y Key Pub Z P _ CA R V N L tab k O (Classical.arbitrary Ω) T two t (F b two t)
  have few (o) : Queries o q d h A := Counted.fewer sp.queries (fun x => by cases x <;> simp) fun x => by cases x <;> simp
  have f₁ b two t : Fronts Sum.isRight q d h N m n (F b two t) := by
    simpa using ((runLifts G X U Y Key Pub _ P R _ N cut b A Sum.isRight q d h 0 l D m n (few _) (fun _ => le_rfl) nofun
      (sp.labels b) (sp.proofs b)).stored keep).map _
  have f₂ b two t : Fronts (· matches .inl (.inr _)) q d (h + D * l) N m n (F b two t) := by
    simpa using ((runLifts G X U Y Key Pub _ P R _ N cut b A (· matches .inl (.inr _)) q d h 1 l D m n (few _) (fun _ => le_rfl)
      (fun _ => ⟨sp.lookups, sp.short⟩) (sp.labels b) (sp.proofs b)).stored keep).map _
  have val b two (t : Fin N) := hμ t (B b two t) (((ct b two t).2 ..).1 (f₁ b two t)).1 (((ct b two t).2 ..).2 (f₂ b two t))
    (((ct b two t).2 ..).1 (f₁ b two t)).2
  have := avg_near fun ω => privacy_signed (L ω) (Γ ω) T keep cut νX (fixAttacker (tab ω) A) hcut (hid ω) hE h₀ (sp.queries.fix _)
    fun b => fixFront_run (tab ω) cut b A ▸ calls_fixFront _ (sp.proofs b)
  simp only [← fixFront_run, ← fixFront_stored, ← fixFront_map] at this
  refine this.trans (add_le_add ?_ ?_)
  · rw [avg_add, avg_const, avg_mul, avg_sum, mul_assoc]
    gcongr
    simpa using Finset.sum_le_card_nsmul Finset.univ _ δ fun (j : Fin N) _ => hδ j
  · simp only [avg_sum, avg_sub, ← Fintype.sum_prod_type']
    refine (abs_diff_le (μ := μ) (fun i => ?_) fun i => ?_).trans_eq (by rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; push_cast; ring)
    · simpa only [B, (ct _ _ _).1] using val false i.1 i.2
    · simpa only [B, (ct _ _ _).1] using val true i.1 i.2

theorem modeFigure_mono (r : ℕ) {W W' : ℝ} (h0 : 0 ≤ W) (h : W ≤ W') : modeFigure r W ≤ modeFigure r W' := by
  unfold modeFigure; gcongr
theorem work_mono {q d d' h h' : ℝ} (hq : 0 ≤ q) (hd : d ≤ d') (hh : h ≤ h') : work q d h ≤ work q d' h' := by
  unfold work; gcongr
theorem fixing_eq {F : Type} (π : Equiv.Perm F) (D : Prog ((Bool × F) ⊕ Q) (Two (fun _ => F) A) α) : Ideal.fixing π D = fix (both π) D := by
  unfold Ideal.fixing fix; congr 1; funext c; cases c <;> rfl
theorem block_eq {B : Type} (E : K → Equiv.Perm B) (D : Prog ((K × Bool × B) ⊕ Q) (Two (fun _ => B) A) α) :
    Block.fixing E D = fix (fun z => both (E z.1) z.2) D := by
  unfold Block.fixing fix; congr 1; funext c; cases c <;> rfl
theorem valued_le {F : Type} [AddCommGroup K] [AddCommGroup F] [Fintype K] [Fintype F] {inn out f g : K →+ F} {κ r q d h h' n H : ℕ} {x : ℝ}
    (v : Valued inn out f g r q d h q d h' n x) (hκ : κ = 128 ∨ κ = 136) (z : Ideal.Sized κ inn out) (hn : r * n ≤ 2 ^ 56) {n' : ℕ} (e : n ≤ n')
    (a : h ≤ H) (b : h' + 1 ≤ H) : |x| ≤ modeFigure r (work q (max d (n' + 1 : ℕ)) H) := by
  refine (v.2 (by rcases hκ with rfl | rfl; exacts [.inl z, .inr z]) hn).trans (modeFigure_mono _ (le_max_of_le_left (work_nonneg ..)) (max_le ?_ ?_))
  · exact work_mono (Nat.cast_nonneg _) (max_le_max le_rfl (by exact_mod_cast Nat.succ_le_succ e)) (by exact_mod_cast a)
  · exact work_mono (Nat.cast_nonneg _) (le_max_left ..) (by exact_mod_cast b)

/-- The alternating VRF by calls to the permutation. -/
def alternatingCalls {F : Type} [Field F] [AddCommGroup K] [Fintype F] [Fintype K] [Fintype S] [Nonempty S] (inn out : K →+ F) :
    Calling (fun _ : Bool × F => F) (fun π => Alternating.labelling (S := S) (Ideal.keyed inn out π)) both 1 where
  keygen j := .draw (unif K) fun k => .draw (unif S) fun s => .ask (.inr (.inl (j.bodd, s))) fun h : F => .ask (.inl (true, h + inn k)) fun y =>
    .ask (.inr (.inr ((j.bodd, s), y + out k))) fun a : Fˣ × F => .ret (k, ⟨j.bodd, s, y + out k, h, a.1, a.2⟩)
  label k p u := if p.odd then .ask (.inl (false, p.α * u + p.β - out k)) fun y => .ret (y - inn k)
    else .ask (.inl (true, p.α * u + p.β + inn k)) fun y => .ret (y + out k)
  keygen_eq _ _ := rfl
  label_eq π k p u := by
    cases e : p.odd <;> simp only [Alternating.labelling, Transparency.label, e] <;> simp [fix, Prog.via, both, Ideal.keyed, sub_eq_add_neg]
  same _ _ := ⟨rfl, rfl⟩
  keygen_calls _ := by simp [Law.Calls]
  label_calls k p u := by split <;> simp [Law.Calls]
theorem idealAlternating : IdealAlternating := by
  intro X K S F Z Pf K' V _ _ _ _ _ _ inn out κ N _ Γ T keep cut E₀ ε A q d h l D m n hκ z h₀ hid hcut sp hm
  have : ∀ x, Nonempty (V x) := fun x => let ⟨s, _⟩ := E₀.start.support_nonempty; let ⟨r, _⟩ := (E₀.answer x s).support_nonempty; ⟨r.1⟩
  have : ∀ g, Nonempty (Alternating.KeyHash S F g) := by rintro (_ | _) <;> infer_instance
  have : Nonempty (Alternating.Pub S F) := ⟨⟨true, Classical.arbitrary _, 0, 0, 1, 0⟩⟩
  refine ideal_privacy (alternatingCalls inn out) Γ T keep cut _ (Core.Proof.whole_random _) h₀ hid hcut sp (fun j => ?_) fun t B a b c => ?_
  · exact (lonelyIdeal.1 X K S F Unit Unit Unit Z V inn out κ j z (by omega)).1 _ (Core.Proof.whole_tabled
      (Core.Proof.whole_beside (Core.Proof.whole_beside (Core.Proof.whole_random _) (Core.Proof.whole_random _)) h₀) _)
  · simp only [← fixing_eq]
    exact valued_le (modeAlternating X K S F Z V inn out E₀ t q d _ q d _ m B h₀ ⟨a, b, c⟩) hκ z (by omega) le_rfl (by omega) (by omega)

/-- The AES form by calls to the cipher. -/
def blockCalls {B : Type} [AddCommGroup B] [Fintype B] [Fintype K] [Nonempty K] [Fintype S] [Nonempty S] (p : Block.Padding X B) :
    Calling (fun _ : K × Bool × B => B) (fun E : K → Equiv.Perm B => Block.labelling (S := S) E p) (fun E z => both (E z.1) z.2) 2 where
  keygen _ := .draw (unif K) fun k => .draw (unif S) fun s => .ask (.inr s) fun β : B => .ask (.inl (k, true, p.r₀ + β)) fun a =>
    .ask (.inl (k, true, p.r₁ + β)) fun b => .ret (k, ⟨s, a, b, β⟩)
  label k a u := .ask (.inl (k, true, u + a.β)) .ret
  keygen_eq _ _ := rfl
  label_eq _ _ _ _ := rfl
  same _ _ := ⟨rfl, rfl⟩
  keygen_calls _ := by simp [Law.Calls]
  label_calls k p u := by simp [Law.Calls]
/-- A host under an attacker that also calls the primitive. -/
def beyond {Q' σ : Type} {A' : Q' → Type} (h : (x : Q) → σ → Prog Q' A' (A x × σ)) :
    (x : C ⊕ Q) → σ → Prog (C ⊕ Q') (Two CA A') (Two CA A x × σ)
  | .inl c, s => (·, s) <$> call (Sum.inl c) | .inr x, s => Core.right (h x s)
theorem fix_beyond {Q' σ : Type} {A' : Q' → Type} (g : (c : C) → CA c) (h : (x : Q) → σ → Prog Q' A' (A x × σ))
    (D : Prog (C ⊕ Q) (Two CA A) α) (s) : fix g (D.serve (beyond h) s) = (fix g D).serve h s := by
  rw [fix_serve, fix, serve_via]; congr 1; funext x s
  cases x <;> simp only [beyond, fix_right, fix_map, serve_call]; rfl
theorem idealBlock : IdealBlock := by
  intro X K S B Z Pf K' V _ _ _ _ _ _ p H N _ Γ T keep cut E₀ ε A q d h l D m n hK hH h₀ hid hcut sp
  have : ∀ x, Nonempty (V x) := fun x => let ⟨s, _⟩ := E₀.start.support_nonempty; let ⟨r, _⟩ := (E₀.answer x s).support_nonempty; ⟨r.1⟩
  have : Nonempty B := ⟨0⟩
  have : Nonempty (Block.Pub S B) := ⟨⟨Classical.arbitrary _, 0, 0, 0⟩⟩
  have tab := Core.Proof.whole_tabled (Core.Proof.whole_beside (Core.Proof.whole_beside hH
    (Core.Proof.whole_random fun x => PMF.pure (p.pad x))) h₀) all
  refine ideal_privacy (blockCalls p) Γ T keep cut _ hH h₀ hid hcut sp (fun j => lonelyIdeal.2 X K S B Z V p j _ hK tab) fun t B' a _ _ => ?_
  have : ∀ c : (K × Bool × B) ⊕ Tell ((S ⊕ X) ⊕ Z) X ⊕ K,
      Nonempty (Two (fun _ => B) (Two (Tell.Reply (Hashes (fun _ : S => B) X B V) B (Block.Pub S B)) fun _ => Bool) c) := by
    rintro (_ | (_ | _ | _) | _) <;> infer_instance
  have c := modeBlock K B _ _ _ 1 q d _ (Prod.fst <$> B'.serve (beyond (thost p)) none) tab (Counted.map (counted_serve (n := 0) a ?_ _
    (own_zero ?_)) _)
  · simp only [block_eq, fix_map, fix_beyond, ← ciphered_eq, Nat.cast_one, one_mul,
      add_zero] at c
    exact (congrArg (|avg ·|) (funext fun E => ((blockLink X Z K S B V E p H E₀ t).2 _).1)).trans_le c
  · rintro (c | (c | _ | x) | k) s hx <;> try cases hx
    · exact ⟨_, reads_call rfl fun _ => rfl, rfl⟩
    · exact ⟨call (Sum.inr (Sum.inl c)), reads_call rfl nofun, by simp [beyond, thost, Block.host, into, Core.right]⟩
    · cases s; exacts [⟨pure false, trivial, rfl⟩, ⟨call (Sum.inr (Sum.inr (Sum.inr k))), reads_call rfl fun _ => rfl, rfl⟩]
  · rintro (c | c | k) s hx
    exacts [(hx rfl).elim, by
      simp only [beyond, thost, Core.right, via_via]; exact calls_via_zero (fun c => by cases c <;> exact z_call rfl) _, (hx rfl).elim]

theorem ideal_audit [Fintype Ω] [Nonempty Ω] [∀ c, Nonempty (CA c)] [Nonempty Pub] {G₀ : Type} {R₀ : G₀ → Type} {L : Ω → Labelling R₀ U Y Key Pub}
    {tab : Ω → (c : C) → CA c} {δ} (inj : ∀ ω k p, ((L ω).label k p).Injective)
    (hδ : ∀ (Q : Type) (A : Q → Type) (W : Env Q A) q d h m (D : Prog (C ⊕ Q) (Two CA A) (List Pub)), Quantum.Tabled W all →
      Counted all Sum.isLeft 1 q d h D → Leaves (·.length ≤ m) D → avg (fun ω => doubles (L ω).opens W (fix (tab ω) D)) ≤ δ q d h m) :
    IdealAudit CA avg L tab δ := by
  intro G Pk D N Z P K R V pub T Γ E E₀ ε q d h m ne hE h₀ hΓ W
  have (x : G ⊕ Z) : Nonempty (Two R V x) := let ⟨s, _⟩ := W.start.support_nonempty; let ⟨r, _⟩ := (W.answer x s).support_nonempty; ⟨r.1⟩
  have au ω := (audit _ G _ _ _ _ Pk D N Z P K _ R V (L ω) pub T (Γ ω) (.direct (Classical.arbitrary _) [], ne.some) (hΓ ω).2).2 E E₀ ε q d h hE h₀ (hΓ ω).1
  have tb := Core.Proof.whole_tabled (Core.Proof.whole_beside hE h₀) all
  have fx {α} {B : Prog (C ⊕ G ⊕ Z) (Two CA (Two R V)) α} (c : Counted all all 1 q d h B) ω : Counted all Sum.isRight 1 q d h (fix (tab ω) B) :=
    counted_via c (fun x _ => by cases x; exacts [trivial, reads_call rfl fun _ => rfl]) fun _ hx => (hx rfl).elim
  have lf {α} {B : Prog (C ⊕ G ⊕ Z) (Two CA (Two R V)) α} (c : Counted all all 1 q d h B) : Counted all Sum.isLeft 1 q d h B :=
    Counted.fewer c (fun _ _ => rfl) fun _ _ => rfl
  refine ⟨fun B c => (avg_mono fun ω => (au ω).1 _ (fx c ω)).trans ?_, fun B ap c lv => (avg_mono fun ω => (au ω).2 (inj ω) ap _ (fx c ω)).trans ?_⟩ <;>
    rw [avg_add, avg_add, avg_const, add_assoc] <;> gcongr
  · have := hδ _ _ W q d h 1 ((fun o => [pub o.a.1]) <$> B) tb ((lf c).map _) (Hop.leaves_map _ fun _ => le_rfl)
    simp only [fix_map] at this; exact this
  · have := hδ _ _ W q d h m ((fun o => (List.range (o.e' + 1)).map (pub ∘ o.pk)) <$> B) tb ((lf c).map _)
      (leaves_map_iff.2 (leaves_mono lv fun o e => by simpa using e))
    simp only [fix_map] at this; exact this
theorem idealAudits : IdealAudits := by
  refine ⟨fun K S F _ _ _ _ _ _ inn out κ z hκ => ?_, fun X K S B _ _ _ _ _ _ p hK => ?_⟩
  · have : Nonempty (Alternating.Pub S F) := ⟨⟨true, Classical.arbitrary _, 0, 0, 1, 0⟩⟩
    refine ideal_audit (fun _ => Agreement.one_to_one.1 _ _ _ _) fun Q A W q d h m D t c l => ?_
    have := (doublesPub K S F Unit Unit Unit Q A inn out W 1 q d h m κ D z hκ t c l).1
    simp only [fixing_eq, Nat.cast_one, one_mul] at this; exact this
  · have : Nonempty B := ⟨0⟩
    have : Nonempty (Block.Pub S B) := ⟨⟨Classical.arbitrary _, 0, 0, 0⟩⟩
    refine ideal_audit (fun _ => Agreement.one_to_one.2 _ _ _ _ _ _) fun Q A W q d h m D t c l => ?_
    have := doublesBlock X K S B Q A p W 1 q d h m D hK t c l
    simp only [block_eq, Nat.cast_one, one_mul] at this; exact this
end Vrf.Transparency.Post
