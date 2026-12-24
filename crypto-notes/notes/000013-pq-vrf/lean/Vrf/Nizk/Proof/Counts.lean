import Vrf.Nizk.Proof.Games
/-! # Counts of calls, and the bounds on all adversaries -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
variable {G S W Z P K α β σ : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} {o : G → Bool} {q n m q' n' m' k : ℕ}

theorem calls_serve_le {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Law.Calls o' (h x s) (o x).toNat) {p : Prog Q R α}
    (hp : Law.Calls o p n) (s : σ) : Law.Calls o' (p.serve h s) n := by
  simpa using calls_serve_one (k := 1) (by simpa using hh) hp s
namespace Asker.Fits
variable {B : Asker RG V S W P α}
theorem mono (h : B.Fits q n) (a : q ≤ q') (b : n ≤ n') : B.Fits q' n' := ⟨Law.calls_mono h.1 a, Law.calls_mono h.2 b⟩
theorem map (h : B.Fits q n) (f : α → β) : Asker.Fits (f <$> B) q n := ⟨Law.calls_map.2 h.1, Law.calls_map.2 h.2⟩
theorem bind {f : α → Asker RG V S W P β} (h : B.Fits q n) (h' : ∀ a, (f a).Fits q' n') : Asker.Fits (B >>= f) (q + q') (n + n') :=
  ⟨Hop.calls_add h.1 fun a => (h' a).1, Hop.calls_add h.2 fun a => (h' a).2⟩
theorem pure (a : α) : Asker.Fits (pure a : Asker RG V S W P α) q n := ⟨trivial, trivial⟩
theorem sample (l : PMF α) : Asker.Fits (sample l : Asker RG V S W P α) q n := ⟨Hop.calls_sample l, Hop.calls_sample l⟩
theorem other (g : G) : Asker.Fits (call (Ask.other g) : Asker RG V S W P _) 0 0 := ⟨Hop.calls_call _ le_rfl, Hop.calls_call _ le_rfl⟩
theorem hash (z : Z) : Asker.Fits (call (Ask.hash z) : Asker RG V S W P _) 1 0 := ⟨Hop.calls_call _ le_rfl, Hop.calls_call _ le_rfl⟩
theorem prove (s : S) (w : W) : Asker.Fits (call (Ask.prove s w) : Asker RG V S W P _) 0 1 :=
  ⟨Hop.calls_call _ le_rfl, Hop.calls_call _ le_rfl⟩
theorem serve {G' Z' S' W' P' : Type} {RG' : G' → Type} {V' : Z' → Type}
    {h : (c : Ask G Z S W) → σ → Asker RG' V' S' W' P' (c.Reply RG V P × σ)} (hB : B.Fits q n)
    (hh : ∀ c s, (h c s).Fits (c matches .hash _).toNat (c matches .prove ..).toNat) (s : σ) : Asker.Fits (B.serve h s) q n :=
  ⟨calls_serve_le (fun c s => (hh c s).1) hB.1 s, calls_serve_le (fun c s => (hh c s).2) hB.2 s⟩
theorem via {G' Z' S' W' P' : Type} {RG' : G' → Type} {V' : Z' → Type}
    {h : (c : Ask G Z S W) → Asker RG' V' S' W' P' (c.Reply RG V P)} (hB : B.Fits q n)
    (hh : ∀ c, (h c).Fits (c matches .hash _).toNat (c matches .prove ..).toNat) : Asker.Fits (B.via h) q n :=
  ⟨calls_via_one (fun c => (hh c).1) hB.1, calls_via_one (fun c => (hh c).2) hB.2⟩
end Asker.Fits
namespace Trier.Fits
variable {X : Trier RG V S W P K α}
theorem mono (h : X.Fits q n m) (a : q ≤ q') (b : n ≤ n') (c : m ≤ m') : X.Fits q' n' m' :=
  ⟨Law.calls_mono h.1 a, Law.calls_mono h.2.1 b, Law.calls_mono h.2.2 c⟩
theorem map (h : X.Fits q n m) (f : α → β) : Trier.Fits (f <$> X) q n m :=
  ⟨Law.calls_map.2 h.1, Law.calls_map.2 h.2.1, Law.calls_map.2 h.2.2⟩
theorem bind {f : α → Trier RG V S W P K β} (h : X.Fits q n m) (h' : ∀ a, (f a).Fits q' n' m') :
    Trier.Fits (X >>= f) (q + q') (n + n') (m + m') :=
  ⟨Hop.calls_add h.1 fun a => (h' a).1, Hop.calls_add h.2.1 fun a => (h' a).2.1, Hop.calls_add h.2.2 fun a => (h' a).2.2⟩
theorem pure (a : α) : Trier.Fits (pure a : Trier RG V S W P K α) q n m := ⟨trivial, trivial, trivial⟩
theorem sample (l : PMF α) : Trier.Fits (sample l : Trier RG V S W P K α) q n m :=
  ⟨Hop.calls_sample l, Hop.calls_sample l, Hop.calls_sample l⟩
theorem call (c : Try G Z S P) : Trier.Fits (call c : Trier RG V S W P K _) (c matches .hash _).toNat
    (c matches .simulate _).toNat (c matches .check ..).toNat :=
  ⟨Hop.calls_call _ le_rfl, Hop.calls_call _ le_rfl, Hop.calls_call _ le_rfl⟩
theorem other (g : G) : Trier.Fits (Common.call (Try.other g) : Trier RG V S W P K _) 0 0 0 := call _
theorem hash (z : Z) : Trier.Fits (Common.call (Try.hash z) : Trier RG V S W P K _) 1 0 0 := call _
theorem simulate (s : S) : Trier.Fits (Common.call (Try.simulate s) : Trier RG V S W P K _) 0 1 0 := call _
theorem check (s : S) (π : P) : Trier.Fits (Common.call (Try.check s π) : Trier RG V S W P K _) 0 0 1 := call _
theorem guesses : Trier.Fits (Common.call Try.guesses : Trier RG V S W P K _) 0 0 0 := call _
/-- A host that answers each call by a program with no more calls of its kind. -/
theorem serve {G' Z' S' W' P' K' : Type} {RG' : G' → Type} {V' : Z' → Type}
    {h : (c : Try G Z S P) → σ → Trier RG' V' S' W' P' K' (c.Reply RG V W K × σ)} (hX : X.Fits q n m)
    (hh : ∀ c s, (h c s).Fits (c matches .hash _).toNat (c matches .simulate _).toNat (c matches .check ..).toNat) (s : σ) :
    Trier.Fits (X.serve h s) q n m := ⟨calls_serve_le (fun c s => (hh c s).1) hX.1 s,
  calls_serve_le (fun c s => (hh c s).2.1) hX.2.1 s, calls_serve_le (fun c s => (hh c s).2.2) hX.2.2 s⟩
theorem via {G' Z' S' W' P' K' : Type} {RG' : G' → Type} {V' : Z' → Type}
    {h : (c : Try G Z S P) → Trier RG' V' S' W' P' K' (c.Reply RG V W K)} (hX : X.Fits q n m)
    (hh : ∀ c, (h c).Fits (c matches .hash _).toNat (c matches .simulate _).toNat (c matches .check ..).toNat) :
    Trier.Fits (X.via h) q n m :=
  ⟨calls_via_one (fun c => (hh c).1) hX.1, calls_via_one (fun c => (hh c).2.1) hX.2.1, calls_via_one (fun c => (hh c).2.2) hX.2.2⟩
theorem blind (h : X.Fits q n m) : (blind X).Fits q n m := h.via fun c => by
  cases c with
  | check s π => exact (call (.check s π)).map _
  | guesses => exact pure _
  | _ => exact call _
theorem noted (h : X.Fits q n m) : (noted X).Fits q n m := h.serve (fun c _ => by cases c <;> exact (call _).map _) _
theorem strict (Γ : System rel V P K) (h : X.Fits q n m) : (Γ.strict X).Fits q n m := (h.serve (fun c _ => by cases c <;> exact (call _).map _) _).map _
theorem checks (l : List (S × P)) : (checks l : Trier RG V S W P K _).Fits 0 0 l.length := by
  induction l with
  | nil => exact pure _
  | cons x l ih => rw [checks_cons]; exact ((call (.check x.1 x.2)).bind fun _ => ih.map _).mono le_rfl le_rfl (by simp [add_comm])
theorem plain {B : World RG V α} (h : Law.Calls Sum.isRight B q) : (System.plain B : Trier RG V S W P K α).Fits q 0 0 :=
  ⟨calls_via_one (fun c => by cases c <;> exact Hop.calls_call _ le_rfl) h,
    calls_via_zero (fun c => by cases c <;> exact Hop.calls_call _ le_rfl) B,
    calls_via_zero (fun c => by cases c <;> exact Hop.calls_call _ le_rfl) B⟩
end Trier.Fits
theorem plain_others {B : World RG V α} (h : Law.Calls (Sum.elim o fun _ => false) B k) :
    Law.Calls (Try.others o) (System.plain B : Trier RG V S W P K α) k :=
  calls_via_one (fun c => by cases c <;> exact Hop.calls_call _ le_rfl) h
theorem blind_others {X : Trier RG V S W P K α} (h : Law.Calls (Try.others o) X k) : Law.Calls (Try.others o) (blind X) k :=
  calls_via_one (fun c => by
    cases c with
    | check s π => exact Law.calls_map.2 (Hop.calls_call _ le_rfl)
    | guesses => trivial
    | _ => exact Hop.calls_call _ le_rfl) h
theorem checks_others (l : List (S × P)) : Law.Calls (Try.others o) (checks l : Trier RG V S W P K _) 0 := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [checks_cons]; exact Hop.calls_add (n := 0) (m := 0) (Hop.calls_call _ le_rfl) fun _ => Law.calls_map.2 ih

namespace System
variable (Γ : System rel V P K) {t np nv ns : ℕ}
theorem forget_step (c : Ask G Z S W) (L : List (S × W)) : (Γ.forgetHost (RG := RG) c L).Fits (c matches .hash _).toNat
    (c matches .prove ..).toNat 0 ∧ Law.Calls (Try.others o) (Γ.forgetHost (RG := RG) c L) (c.others o).toNat := by
  cases c with
  | prove s w =>
    simp only [forgetHost]; split
    · exact ⟨(Trier.Fits.call _).map _, Law.calls_map.2 (Hop.calls_call _ le_rfl)⟩
    · exact ⟨.pure _, trivial⟩
  | _ => exact ⟨(Trier.Fits.call _).map _, Law.calls_map.2 (Hop.calls_call _ le_rfl)⟩
theorem forget_fits {B : Asker RG V S W P α} (h : B.Fits q n) : (Γ.forget B).Fits q n 0 :=
  ⟨calls_serve_le (fun c L => (Γ.forget_step (o := fun _ => false) c L).1.1) h.1 [],
    calls_serve_le (fun c L => (Γ.forget_step (o := fun _ => false) c L).1.2.1) h.2 [],
    calls_serve_zero (fun c L => (Γ.forget_step (o := fun _ => false) c L).1.2.2) B _⟩
theorem forget_others {B : Asker RG V S W P α} (h : Law.Calls (Ask.others o) B k) : Law.Calls (Try.others o) (Γ.forget B) k :=
  calls_serve_le (fun c L => (Γ.forget_step c L).2) h []
theorem orGuessed_fits {B : Asker RG V S W P Prop} (h : B.Fits q n) : (Γ.orGuessed B).Fits q n 0 :=
  (Γ.forget_fits h).bind fun _ => (Trier.Fits.call .guesses).bind (q' := 0) (n' := 0) (m' := 0) fun _ => .pure _
theorem guessed_fits {B : Asker RG V S W P α} (h : B.Fits q n) : (Γ.guessed B).Fits q n 0 :=
  (Γ.forget_fits h).bind fun _ => (Trier.Fits.call .guesses).bind (q' := 0) (n' := 0) (m' := 0) fun _ => .pure _
theorem calls_query (watch : Bool) (z : Z) (u : Γ.State) : Law.Calls (fun _ => true) (Γ.query watch z u) 1 := by
  unfold query; cases Γ.set u.sim z
  · exact Law.calls_map.2 (Hop.calls_one _)
  · trivial
theorem real_others {B : Asker RG V S W P α} (h : Law.Calls (Ask.others o) B k) :
    Law.Calls (Sum.elim o fun _ => false) (Γ.real B) k := by
  refine Law.calls_map.2 ?_
  simpa using calls_serve_one (k := 1) (h := Γ.realHost) (o' := Sum.elim o fun _ => false) (fun c L => by
    cases c with
    | prove s w =>
      simp only [realHost]; split
      · exact Law.calls_map.2 (calls_own_left _)
      · trivial
    | _ => exact Law.calls_map.2 (Hop.calls_call _ (by simp [Ask.others]))) h []
theorem ideal_others (watch : Bool) {X : Trier RG V S W P K α} (h : Law.Calls (Try.others o) X k) :
    Law.Calls (Sum.elim o fun _ => false) (Γ.ideal watch X) k := by
  simpa [ideal] using calls_serve_one (k := 1) (h := Γ.idealHost watch) (o' := Sum.elim o fun _ => false) (fun c u => by
    cases c with
    | other g => exact Law.calls_map.2 (Hop.calls_call _ (by simp [Try.others]))
    | hash z => exact calls_own_left _
    | guesses => trivial
    | _ => exact Law.calls_map.2 (calls_own_left _)) h _
variable {Γ}
theorem Lawful.real_calls (l : Γ.Lawful t np nv ns) {B : Asker RG V S W P α} (h : B.Fits q n) :
    Law.Calls Sum.isRight (Γ.real B) (q + np * n) := by
  refine Law.calls_map.2 ?_
  simpa using calls_serve (Finset.univ : Finset (Fin 2)) ![(· matches .hash _), (· matches .prove ..)] ![1, np]
    (h := Γ.realHost) (o' := Sum.isRight) (m := ![q, n]) (fun c L => by
      cases c with
      | prove s w =>
        simp only [realHost]; split
        · exact Law.calls_map.2 (by simpa using calls_own (l.prove s w))
        · trivial
      | _ => exact Law.calls_map.2 (Hop.calls_call _ (by simp))) (p := B) (fun i _ => by fin_cases i; exacts [h.1, h.2]) []
theorem Lawful.ideal_step (l : Γ.Lawful t np nv ns) (watch : Bool) (c : Try G Z S P) (u : Γ.State) :
    Law.Calls Sum.isRight (Γ.idealHost (RG := RG) watch c u)
      ((c matches .hash _).toNat + ns * (c matches .simulate _).toNat + nv * (c matches .check ..).toNat) := by
  cases c with
  | other g => exact Law.calls_map.2 (Hop.calls_call _ (by simp))
  | hash z => exact calls_own (Γ.calls_query watch z u)
  | simulate s => exact Law.calls_map.2 (calls_own (by simpa using calls_record (l.simulate s _) _))
  | check s π =>
    exact Law.calls_map.2 (calls_own (by
      simpa using calls_serve_one (k := 1) (fun z u => Γ.calls_query watch z u) (l.verify s π) u))
  | guesses => trivial
theorem Lawful.ideal_calls (l : Γ.Lawful t np nv ns) (watch : Bool) {X : Trier RG V S W P K α} (h : X.Fits q n m) :
    Law.Calls Sum.isRight (Γ.ideal watch X) (q + ns * n + nv * m) := by
  simpa [ideal, Fin.sum_univ_three] using calls_serve (Finset.univ : Finset (Fin 3))
    ![(· matches .hash _), (· matches .simulate _), (· matches .check ..)] ![1, ns, nv] (h := Γ.idealHost watch) (o' := Sum.isRight)
    (m := ![q, n, m]) (fun c u => by simpa [Fin.sum_univ_three] using l.ideal_step watch c u) (p := X)
    (fun i _ => by fin_cases i; exacts [h.1, h.2.1, h.2.2]) _
/-- The list of watched queries holds at most `q + nv m` entries, so at most `t (q + nv m)` guesses. -/
theorem Lawful.asked_le (l : Γ.Lawful t np nv ns) (watch : Bool) {X : Trier RG V S W P K α} (h : X.Fits q n m)
    {τ : Type} (H : (c : G ⊕ Z) → τ → PMF (Two RG V c × τ)) (s : τ) (u : Γ.State) :
    ∀ r ∈ (lawWith H (X.serve (Γ.idealHost watch) u) s).support, r.1.2.asked.length ≤ u.asked.length + q + nv * m := by
  have one (z : Z) (u : Γ.State) : Leaves (fun r => r.2.asked.length ≤ u.asked.length + 1) (Γ.query watch z u) := by
    unfold query; cases Γ.set u.sim z
    · exact fun _ => by cases watch <;> simp [Leaves, Prog.bind]
    · cases watch <;> simp [leaves_pure]
  have many {β : Type} (p : Prog Z V β) (hp : NoDraw p) (j : ℕ) (c : Law.Calls (fun _ => true) p j) (u : Γ.State) :
      Leaves (fun r => r.2.asked.length ≤ u.asked.length + j) (p.serve (Γ.query watch) u) := by
    induction p generalizing j u with
    | ret a => exact Nat.le_add_right ..
    | draw => exact hp.elim
    | ask z f ih =>
      refine Hop.leaves_bind (one z u) fun r a => leaves_mono (ih r.1 (hp _) _ (c.2 _) r.2) fun _ b => ?_
      have := c.1; simp at this b ⊢; omega
  induction X generalizing q n m s u with
  | ret a => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; simp only; omega
  | draw d f ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b ⟨h.1 b hb, h.2.1 b hb, h.2.2 b hb⟩ s u r hr
  | ask c f ih =>
    intro r hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    have a := ih x.1.1 ⟨h.1.2 _, h.2.1.2 _, h.2.2.2 _⟩ _ _ r hr
    have k := lawWith_leaves (Γ.step watch c u) s x hx
    cases c with
    | other g => rw [k] at a; simpa using a
    | hash z =>
      have := lawWith_leaves (leaves_own (RG := RG) (one z u)) s x hx
      have := h.1.1; simp at a this; omega
    | simulate y => rw [k.2.1] at a; simpa using a
    | check y π =>
      have b : x.1.2.asked.length ≤ u.asked.length + nv := lawWith_leaves (P := fun r => r.2.asked.length ≤ u.asked.length + nv)
        (leaves_map_iff.2 (leaves_own (RG := RG) (many _ (l.plain y π) _ (l.verify y π) u))) s x hx
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h.2.2.1
      simp [mul_add] at a ⊢; omega
    | guesses => rw [k] at a; simpa using a
theorem Lawful.guesses_le (l : Γ.Lawful t np nv ns) (watch : Bool) {X : Trier RG V S W P K α} (h : X.Fits q n m)
    (E : Env (G ⊕ Z) (Two RG V)) :
    ∀ r ∈ (E.law (Γ.ideal watch X)).support, (r.2.asked.flatMap (Γ.guess r.2.sim)).length ≤ t * (q + nv * m) := by
  intro r hr
  simp only [Env.law, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hr
  obtain ⟨s, _, x, hx, rfl⟩ := hr
  have := l.asked_le watch h E.answer s Γ.first x hx
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ t fun a m => ?_).trans ?_
  · obtain ⟨z, _, rfl⟩ := List.mem_map.1 m; exact l.guesses _ _
  · rw [List.length_map, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ (by simpa [first] using this)

/-! ## The bounds on all adversaries -/
variable {ν : (z : Z) → PMF (V z)}
theorem Extracts.simSound {ε} (h : Γ.Extracts ν ε) : Γ.SimSound ν ε :=
  fun G α RG E X q n m f => (Γ.simSound_le _ X).trans (h G α RG E _ q n m f.blind)
theorem SimSound.sound {ε} (h : Γ.SimSound ν ε) (h0 : ∀ z, Γ.set Γ.start z = none) : Γ.Sound ν (ε · 0 1) :=
  fun G RG E B q c => (sound_eq _ h0 B).trans_le (h G _ RG E _ q 0 1 ((Trier.Fits.plain c).bind fun x => .check x.1 x.2))
theorem Extracts.ext {ε} (h : Γ.Extracts ν ε) (E : Env G RG) {B : World RG V (S × P)} (c : Law.Calls Sum.isRight B q) :
    Γ.ext (rom E ν) B ≤ ε q 0 1 := h G _ RG E _ q 0 1 ((Trier.Fits.plain c).bind fun x => .check x.1 x.2)
theorem Hides.zk {ε} (h : Γ.Hides ν ε) (E : Env G RG) {B : Asker RG V S W P Prop} (f : B.Fits q n) :
    Γ.zk (rom E ν) B ≤ ε q n + Γ.hit (rom E ν) B :=
  (Γ.zk_le _ B).trans (add_le_add (max_le (h G RG E B q n f) (h G RG E _ q n (f.map _))) le_rfl)
end System
end Vrf.Nizk
