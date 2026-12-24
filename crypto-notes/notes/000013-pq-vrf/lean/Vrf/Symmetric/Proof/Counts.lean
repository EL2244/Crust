import Vrf.Symmetric.Proof.Ends
/-! # The counts of the spy, the asker, the checks and the lister -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core
open Nizk (World Asker Ask own calls_serve_le calls_serve_zero calls_via_one calls_via_zero)
open Law (calls_mono)
open Hop (calls_call calls_add calls_le)
variable {G Z W P K Y α : Type} {RG : G → Type} {V : Z → Type}

theorem cut : Cut := fun _ _ _ _ _ _ h =>
  ⟨fun E => Prog.Same.pr (.right _ fun _ => .left (.serve (Ends.same ((h _).imp fun _ => List.take_of_length_le)) _ _) _) E,
    fun _ => Hop.leaves_map _ fun _ => List.length_take_le .., fun _ _ _ => Law.calls_map.2⟩

/-! ## The spy -/
section
variable (F : Frame RG V W K) {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K)
theorem spy_calls (μ : PMF Y) (A : (F.user Γ Y).Tester) (pk) {o o' n}
    (step : ∀ x s, Law.Calls (Sum.elim o' fun _ => false) ((F.spy Γ μ).host x s) (o x).toNat) (h : ∀ k, Law.Calls o (A k) n) :
    Law.Calls o' ((F.spy Γ μ).run A pk) n :=
  calls_aside _ (calls_le (n := 0) trivial (fun _ => calls_add (m := 0) (calls_serve_le step (h _) _) fun _ => trivial) (by omega))
theorem spy_step (μ : PMF Y) (o : _ → Bool) (o' : _ → Bool) (h₁ : ∀ c, o' (.inl c) → o (.inl (.inl c)))
    (h₂ : ∀ g z, o' (.inr (.act (.inr g))) → o (.inl (.inr z))) (h₃ : ∀ x c, o' (.inr (.act (.inl x))) → o (.inr (.inl c))) (x s) :
    Law.Calls (Sum.elim o' fun _ => false) ((F.spy Γ μ).host x s) (o x).toNat := by
  have le : ∀ {a b : Bool}, (a → b) → a.toNat ≤ b.toNat := by decide
  rcases x with (c | z) | (e | (⟨i, x, a⟩ | i) | p) | e
  · exact Law.calls_map.2 (calls_call _ (le (h₁ c)))
  · simp only [Frame.spy]; split
    · exact calls_add (m := 0) (calls_call _ (le (h₂ _ z))) fun _ => Law.calls_map.2 (calls_call _ le_rfl)
    · exact calls_mono (Law.calls_map.2 (calls_call _ le_rfl)) (Nat.zero_le _)
  · exact calls_add (m := 0) (calls_call _ (le (h₃ _ _))) fun _ => Law.calls_map.2 (calls_call _ le_rfl)
  · exact Law.calls_map.2 (calls_call _ (le (h₃ _ _)))
  · trivial
  · exact p.elim
  · refine Law.calls_map.2 ?_; cases s.2.2 e.2; exacts [Hop.calls_sample _, trivial]
end
theorem spyCounts : SpyCounts := fun _ _ _ _ _ _ _ F _ Γ _ μ A pk => by
  refine ⟨fun m _ => spy_calls F Γ μ A pk (spy_step F Γ μ _ _ (fun _ h => h) nofun nofun),
    fun _ => spy_calls F Γ μ A pk (spy_step F Γ μ _ _ nofun (fun _ _ _ => rfl) nofun),
    fun _ => spy_calls F Γ μ A pk (spy_step F Γ μ _ _ nofun nofun fun _ _ _ => rfl), fun l h => Ends.aside _ ?_,
    spy_calls F Γ μ A pk (spy_step F Γ μ (fun _ => false) _ nofun nofun nofun) fun _ => calls_none _ fun _ => rfl⟩
  refine (ends_size (o₂ := onChallenge) (k₁ := 1) (k₂ := 0) (·.2.1.length) (fun x s => ?_) (h _) (h _) _).bind fun r hr =>
    hr.trans_eq (by simp)
  rcases x with (c | z) | (e | (⟨i, x, a⟩ | i) | p) | e
  · exact (Ends.all _ fun _ => by simp).map
  · simp only [Frame.spy]; split
    · exact Ends.then _ fun _ => (Ends.all _ fun _ => by simp).map
    · exact (Ends.all _ fun _ => by simp).map
  · exact Ends.then _ fun _ => (Ends.all _ fun _ => by simp).map
  · exact (Ends.all _ fun _ => by simp).map
  · exact Nat.le_add_right ..
  · exact p.elim
  · exact (Ends.all _ fun _ => by simp [onChallenge]).map

/-! ## The asker -/
def onProve {S : Type} : Ask G Z S W → Bool | .prove .. => true | _ => false
theorem fits_iff {S : Type} {B : Asker RG V S W P α} {q n} :
    B.Fits q n ↔ Law.Calls (onAsk Sum.isRight) B q ∧ Law.Calls onProve B n := by
  unfold Asker.Fits; congr! <;> rename_i c <;> cases c <;> rfl
section
variable (F : Frame RG V W K) {m : G ⊕ Z → Bool} {a b c d e n : ℕ}
theorem up_calls {p : World RG V α} (h : Law.Calls m p n) : Law.Calls (onAsk m) (F.up (P := P) p) n :=
  calls_via_one (fun | .inl _ => calls_call _ le_rfl | .inr _ => calls_call _ le_rfl) h
theorem up_proofs (p : World RG V α) : Law.Calls onProve (F.up (P := P) p) 0 :=
  calls_via_zero (fun | .inl _ => calls_call _ le_rfl | .inr _ => calls_call _ le_rfl) p
theorem value_calls (h : F.Costs m a b c d e) (pk k x) : Law.Calls m (F.keyed.value pk k x) c := calls_left (Law.calls_map.2 (h.point _ _))
theorem claim_calls (h : F.Costs m a b c d e) (pk D x y) : Law.Calls (m ∘ .inl) (F.claim pk D x y) (c + d) :=
  calls_add (h.point _ _) fun _ => Law.calls_map.2 (h.extra ..)
theorem costs_right (h : Law.Calls Sum.isRight F.keygen a) (h' : ∀ pk, Law.Calls Sum.isRight (F.read pk) b) :
    F.Costs Sum.isRight a b 0 0 0 :=
  ⟨h, h', fun _ _ => calls_none _ fun _ => rfl, fun _ _ _ => calls_none _ fun _ => rfl, fun _ _ => calls_none _ fun _ => rfl⟩
variable {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K)
theorem asker_step (h : F.Costs m a b c d e) (good once x s) : Law.Calls (onAsk m) ((F.asker Γ good once).host x s)
    (1 * (onOracle m x).toNat + (2 * c + d + e) * (onAct x).toNat) := by
  rcases x with x | x | (x | g) | p
  · exact Law.calls_map.2 (up_calls F (Law.calls_map.2 (calls_call _ (by simp [onOracle]))))
  · trivial
  · refine calls_le (m := 0) (n := 2 * c + d + e) ?_ (fun _ => trivial) (by simp [onAct])
    cases (s.1.2 x).filter fun _ => once
    · exact calls_le (up_calls F (value_calls F h ..)) (fun _ => calls_add (up_calls F (calls_left (claim_calls F h ..))) fun _ =>
        calls_add (m := 0) (up_calls F (calls_left (h.witness ..))) fun _ => Law.calls_map.2 (calls_call _ le_rfl)) (by omega)
    · trivial
  · trivial
  · exact p.elim
theorem asker_proofs (good once x s) :
    Law.Calls onProve ((F.asker Γ good once).host x s) (onAct x).toNat := by
  rcases x with x | x | (x | g) | p
  · exact Law.calls_map.2 (up_proofs F _)
  · trivial
  · refine calls_add (m := 0) (n := 1) ?_ fun _ => trivial
    cases (s.1.2 x).filter fun _ => once
    · exact calls_add (n := 0) (up_proofs F _) fun _ => calls_add (n := 0) (up_proofs F _) fun _ =>
        calls_add (n := 0) (m := 1) (up_proofs F _) fun _ => Law.calls_map.2 (Hop.calls_one _)
    · trivial
  · trivial
  · exact p.elim
theorem shown_calls (h : F.Costs m a b c d e) (w s) : Law.Calls m (F.shown Γ w s) (w.length * c) :=
  Law.calls_map.2 (calls_mapM (fun _ => Law.calls_map.2 (value_calls F h ..)) w)
end
theorem askerCounts : AskerCounts := fun _ _ _ _ _ _ _ F _ Γ good once B n hn => by
  refine ⟨fun m u l a b c d e h hu hl => ?_, fun u a b ha hb hu => fits_iff.2 ⟨?_, ?_⟩⟩
  · refine calls_le (calls_add (up_calls F h.keygen) fun _ => Law.calls_map.2 (up_calls F (h.read _))) (fun y =>
      ((hl _).served _ _).calls (b := l * c) (calls_two (asker_step F Γ h good once) (hu _) (hn _) _) fun r hr =>
        Law.calls_map.2 (calls_mono (up_calls F (shown_calls F Γ h ..)) (Nat.mul_le_mul_right _ hr))) (by ring_nf; omega)
  · have h := costs_right F ha hb
    exact calls_le (calls_add (up_calls F h.keygen) fun _ => Law.calls_map.2 (up_calls F (h.read _))) (fun y =>
      calls_add (m := 0) (calls_two (asker_step F Γ h good once) (hu _) (hn _) _) fun r =>
        Law.calls_map.2 (up_calls F (shown_calls F Γ h ..))) (by omega)
  · exact calls_le (calls_add (up_proofs F _) fun _ => Law.calls_map.2 (up_proofs F _)) (fun y =>
      calls_add (m := 0) (calls_serve_le (asker_proofs F Γ good once) (hn _) _) fun r => Law.calls_map.2 (up_proofs F _)) (by omega)
theorem stmt_calls (F : Frame RG V W K) {m a b c d e} (h : F.Costs m a b c d e) (pk x y) : Law.Calls m (F.stmt pk x y) (b + c + d) :=
  calls_le (h.read _) (fun _ => calls_add (calls_left (h.point ..)) fun _ => Law.calls_map.2 (calls_left (h.extra ..))) (by omega)
theorem liarCounts : LiarCounts := fun _ _ _ _ _ _ _ F _ Γ c₀ A m u l a b c d e nv h hv hu hl => by
  refine calls_mono (hl.calls (b := l * (b + c + d + nv) + (b + c + d)) hu fun w hw =>
    calls_add (calls_mono (n := w.length * (b + c + d + nv)) ?_ (Nat.mul_le_mul_right _ hw)) fun _ =>
      Law.calls_map.2 (stmt_calls F h ..)) (by ring_nf; omega)
  clear hw
  induction w with
  | nil => trivial
  | cons x w ih =>
    refine calls_le (stmt_calls F h ..) (fun _ => calls_add (calls_via_one (fun _ => calls_call _ le_rfl) (hv ..)) fun _ =>
      Hop.calls_ite trivial ih) ?_
    simp only [List.length_cons]; ring_nf; omega

/-! ## The checks -/
theorem watch_step {S : Type} (T : Watch V S P) (o : Ask G Z S W → Bool) {k : ℕ}
    (h : ∀ s π, Law.Calls (fun z => o (.hash z)) (T.audit s π) k) (c u) :
    Law.Calls o (T.host (RG := RG) c u) (1 * (o c).toNat + k * (onProve c).toNat) := by
  cases c with
  | other g => exact Law.calls_map.2 (calls_call _ (by simp))
  | hash z => exact Law.calls_map.2 (calls_call _ (by simp))
  | prove s w =>
    refine calls_le (m := k) (calls_call _ le_rfl) (fun | none => trivial | some π => ?_) (by simp [onProve])
    exact calls_add (m := 0) (calls_via_one (fun _ => calls_call _ le_rfl) (h s π)) fun _ => trivial
theorem watchCounts : WatchCounts := by
  refine ⟨fun G Z S W P RG V B => ⟨?_, fun T => ⟨fun q n na h f => fits_iff.2 ⟨?_, ?_⟩, fun o r h => ?_⟩⟩, fun P G RG B => ?_⟩
  · have keep : ∀ c u, (u.1 = [] ∧ ¬ u.2.2) → Leaves (fun r => r.2.1 = [] ∧ ¬ r.2.2.2) ((Watch.none (V := V) (P := P)).host (RG := RG) (W := W) (S := S) c u) :=
      fun c u hu => by
        cases c with
        | other g => exact fun _ => hu
        | hash z => exact fun _ => hu
        | prove s w => exact fun | none => hu | some _ => ⟨hu.1, by simp [hu.1, hu.2]⟩
    rw [Watch.run, Nizk.map_congr_leaves (Nizk.leaves_serve keep B ⟨rfl, id⟩) (g := Prod.fst) fun r hr => by simp [hr.2],
      Nizk.serve_fst (g := call) keep (fun c u _ => ?_) B ⟨rfl, id⟩, via_self]
    cases c with
    | other g => rfl
    | hash z => rfl
    | prove s w => exact congrArg (Prog.ask _) (funext fun | none => rfl | some _ => rfl)
  · exact Law.calls_map.2 (calls_mono (calls_two (watch_step T _ h) (fits_iff.1 f).1 (fits_iff.1 f).2 _) (by ring_nf; omega))
  · exact Law.calls_map.2 (calls_mono (calls_two (watch_step T _ fun _ _ => calls_none _ fun _ => rfl) (fits_iff.1 f).2 (fits_iff.1 f).2 _) (by omega))
  · refine Law.calls_map.2 (calls_serve_le (fun c u => ?_) h _)
    simpa using watch_step T (Ask.others o) (k := 0) (fun _ _ => calls_none _ fun _ => rfl) c u
  · rw [Vole.Cipher.wary, Watch.run]; congr 2; funext c u; cases c with
    | prove s w => exact congrArg (Prog.ask _) (funext fun | none => rfl | some _ => rfl)
    | _ => rfl

/-! ## The lister -/
section
variable (F : Frame RG V W K) {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K) (T : Watch V F.St P)
theorem query_calls (m : G ⊕ Z → Bool) (z u) : Law.Calls m (F.query Γ z u) (m (.inr z)).toNat := by
  refine Law.calls_map.2 ?_
  unfold Nizk.System.patched; cases Γ.set u.1 z
  exacts [calls_call _ le_rfl, trivial]
theorem query_ends (z u) : Ends (fun r => r.2.2.length ≤ u.2.length + (1 * true.toNat + 0 * true.toNat)) (F.query Γ z u) :=
  Ends.map (Ends.all _ fun _ => le_rfl)
/-- One step, for a mark o on the lister's calls: what it costs at oracles, for values and for guesses. -/
theorem lister_step (once y₀) (o : _ → Bool) {a b c d e ns na v j g : ℕ} (h : F.Costs (o ∘ .inl) a b c d e)
    (hs : ∀ s u, Law.Calls ((o ∘ .inl) ∘ .inr) (Γ.simulate s u) ns) (ha : ∀ s π, Law.Calls ((o ∘ .inl) ∘ .inr) (T.audit s π) na)
    (hv : ∀ x, (o (.inr (.output x))).toNat ≤ v) (hg : ∀ x, (o (.inr (.act (.inr x)))).toNat ≤ g)
    (hj : ∀ z, (T.salted z).length * g ≤ j) (x s) : Law.Calls o ((F.lister Γ T once y₀).host x s)
      ((onOracle (o ∘ .inl) x).toNat + j * (onOracle Sum.isRight x).toNat + g * (onGuess x).toNat +
        (v + (c + d) + ns + na) * (onAct x).toNat) := by
  rcases x with (x | z) | x | (x | x) | p
  · exact Law.calls_map.2 (calls_call _ (by simp [onOracle, add_assoc]))
  · refine calls_le (n := (T.salted z).length * g) (calls_foldr (fun t => ?_) _)
      (fun _ => Law.calls_map.2 (calls_left (query_calls F Γ _ z _))) ?_
    · exact calls_call _ (hg (t.x, t.y))
    have := hj z; simp [onOracle]; omega
  · trivial
  · refine calls_mono (n := v + (c + d + (ns + na))) ?_ (by simp [onAct]; omega)
    simp only [Frame.lister]
    cases (s.2.2.1 x).filter fun _ => once
    · refine calls_add ?_ fun _ => calls_add (calls_left (calls_left (claim_calls F h ..))) fun _ =>
        calls_add (calls_left (calls_via_one (fun _ => calls_call _ le_rfl) (hs ..))) fun r => calls_add (m := 0) ?_ fun _ => trivial
      · cases s.2.2.1 x; exacts [calls_call _ (hv _), trivial]
      · cases r.1
        exacts [trivial, Law.calls_map.2 (calls_left (calls_serve_le (fun z u => query_calls F Γ _ z u) (ha ..) _))]
    · trivial
  · exact Law.calls_map.2 (calls_call _ ((hg _).trans (by simp [onGuess, onOracle])))
  · exact p.elim
theorem lister_size (once y₀) {na : ℕ} (ha : ∀ s π, Law.Calls (fun _ => true) (T.audit s π) na) (x s) :
    Ends (fun r => r.2.2.2.2.2.length ≤ s.2.2.2.2.length + (1 * (onOracle Sum.isRight x).toNat + na * (onAct x).toNat))
      ((F.lister Γ T once y₀).host x s) := by
  rcases x with (x | z) | x | (x | x) | p
  · exact Ends.map (Ends.all _ fun _ => Nat.le_add_right ..)
  · exact Ends.then _ fun _ => Ends.map (((query_ends F Γ z _).imp fun _ h => h.trans (by simp [onOracle])).via _)
  · exact Nat.le_add_right ..
  · simp only [Frame.lister]
    cases (s.2.2.1 x).filter fun _ => once
    · refine Ends.then _ fun _ => Ends.then _ fun _ => Ends.then _ fun r =>
        Ends.bind (T := fun u => u.2.length ≤ s.2.2.2.2.length + na) ?_ fun _ h => h.trans (by simp [onAct])
      cases r.1
      · exact Nat.le_add_right ..
      · refine Ends.map (Ends.via ?_ _)
        exact (ends_size (fun u : Γ.σ × Nizk.Log V => u.2.length) (query_ends F Γ) (ha ..) (ha ..) _).imp fun _ h => h.trans (by simp)
    · exact Nat.le_add_right ..
  · exact Ends.map (Ends.all _ fun _ => Nat.le_add_right ..)
  · exact p.elim
theorem lister_last (once y₀) (o : _ → Bool) {v : ℕ} (hv : ∀ x, (o (.inr (.output x))).toNat ≤ v) (w s) :
    Law.Calls o ((F.lister Γ T once y₀).last w s) (w.length * v) := by
  refine calls_add (m := 0) (calls_foldr (fun x => ?_) _) fun _ => trivial
  exact calls_call _ (hv x)
theorem costs_none (m : G ⊕ Z → Bool) (h : ∀ x, m x = false) : F.Costs m 0 0 0 0 0 :=
  ⟨calls_none _ h, fun _ => calls_none _ h, fun _ _ => calls_none _ fun _ => h _, fun _ _ _ => calls_none _ fun _ => h _,
    fun _ _ => calls_none _ fun _ => h _⟩
end
theorem length_flatMap_le {β : Type} {f : α → List β} {t : ℕ} (h : ∀ a, (f a).length ≤ t) (l : List α) :
    (l.flatMap f).length ≤ t * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => have := h a; simp only [List.flatMap_cons, List.length_append, List.length_cons, mul_add]; omega
theorem listerCounts : ListerCounts := fun _ _ _ _ _ _ V F _ Γ T once y₀ B n pk hn => by
  have z := fun {α} (p : Prog _ V α) => calls_none (o := fun _ => false) p fun _ => rfl
  refine ⟨fun l hl => ?_, fun m r a b c d e ns na h hs ha hr => ?_, fun u hu => ⟨fun g j hj hg => ?_, fun t na ht ha => ?_⟩⟩
  · refine calls_le (n := 0) (Law.calls_map.2 (calls_left (calls_none _ fun _ => rfl))) (fun y =>
      ((hl _).served _ _).calls (b := l) (calls_serve_le (fun x s => calls_mono (lister_step F Γ T once y₀ onValue
        (costs_none F _ fun _ => rfl) (fun _ _ => z _) (fun _ _ => z _) (v := 1) (g := 0) (j := 0) (fun _ => le_rfl) (fun _ => le_rfl)
        (by simp) x s) (by cases x <;> simp [onOracle, onValue])) (hn _) _) fun r hr =>
          calls_mono (lister_last F Γ T once y₀ onValue (v := 1) (fun _ => le_rfl) _ _) (by simpa using hr)) (by omega)
  · refine calls_le (Law.calls_map.2 (calls_left (h.read _))) (fun y => calls_add (m := 0)
      (calls_two (k₁ := 1) (k₂ := c + d + ns + na) (fun x s => calls_mono (lister_step F Γ T once y₀ (onOracle m) h hs ha
        (v := 0) (g := 0) (j := 0) (fun _ => le_rfl) (fun _ => le_rfl) (by simp) x s) (by cases x <;> simp [onOracle])) (hr _) (hn _) _)
      fun r => lister_last F Γ T once y₀ _ (v := 0) (fun _ => le_rfl) _ _)
      (by ring_nf; omega)
  · refine calls_le (n := 0) (Law.calls_map.2 (calls_left (calls_none _ fun _ => rfl))) (fun y => calls_add (m := 0)
      (calls_two (k₁ := 1) (k₂ := j) (fun x s => calls_mono (lister_step F Γ T once y₀ onGuess (costs_none F _ fun _ => rfl)
        (fun _ _ => z _) (fun _ _ => z _) (v := 0) (g := 1) (j := j) (fun _ => le_rfl) (fun _ => le_rfl) (by simpa using hj) x s)
        (by cases x <;> simp [onOracle, onGuess, add_comm])) (hg _) (hu _) _)
      fun r => lister_last F Γ T once y₀ _ (v := 0) (fun _ => le_rfl) _ _)
      (by omega)
  · refine Ends.bind (T := fun y : F.PK × (F.lister Γ T once y₀).σ => y.2.2.2.2.2.length = 0) (Ends.then _ fun _ => rfl) fun y hy =>
      (ends_size (·.2.2.2.2.length) (lister_size F Γ T once y₀ ha) (hu _) (hn _) _).bind fun r hr => Ends.then _ fun _ => ?_
    show List.length _ ≤ _
    rw [List.length_map]
    refine (length_flatMap_le (ht _) _).trans (Nat.mul_le_mul_left _ (hr.trans ?_))
    simp [hy, mul_comm]
end Vrf.Symmetric
