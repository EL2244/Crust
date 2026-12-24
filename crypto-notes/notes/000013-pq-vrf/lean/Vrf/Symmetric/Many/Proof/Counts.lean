import Vrf.Symmetric.Proof.Counts
import Vrf.Symmetric.Many.Statement.Secrecy
/-! # The counts of the reductions for many owners -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Vrf.Core Function Vrf.Math
open Common hiding right
open Nizk (World own Asker Ask)
open scoped ENNReal
open Nizk (calls_serve_le calls_via_one)
open Law (calls_mono)
open Hop (calls_call calls_add calls_le)
variable {G Z W P P' K Y α : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {N : ℕ} {rel rel' : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (T : Watch V F.St P) {m : G ⊕ Z → Bool} {a b c d e n : ℕ}
theorem tip_calls {Q PK In Val : Type} {R : Q → Type} {o : Q → Bool} {pk : Fin N → PK} {ask : (Fin N × In) × Val → Prog Q R Unit}
    (h : ∀ u, Law.Calls o (ask u) n) {p x y} : Law.Calls o (tip pk ask p x y) n := by
  unfold tip; cases holder pk p; exacts [trivial, h _]
theorem reads_calls (h : ∀ p, Law.Calls m (F.read p) b) (pk) : Law.Calls m (reads F N pk) (N * b) := Hop.calls_each fun _ => h _
theorem spy_calls (μ : PMF Y) (A : (users F N Γ Y).Tester) (pk) {o o' n}
    (step : ∀ x s, Law.Calls (Sum.elim o' fun _ => false) ((spy F N Γ μ).host x s) (o x).toNat) (h : ∀ k, Law.Calls o (A k) n) :
    Law.Calls o' ((spy F N Γ μ).run A pk) n :=
  calls_aside _ (calls_le (n := 0) trivial (fun _ => calls_add (m := 0) (calls_serve_le step (h _) _) fun _ => trivial) (by omega))
theorem spy_step (μ : PMF Y) (o : _ → Bool) (o' : _ → Bool) (h₁ : ∀ c, o' (.inl c) → o (.inl (.inl c)))
    (h₂ : ∀ g z, o' (.inr (.act (.inr g))) → o (.inl (.inr z))) (h₃ : ∀ x c, o' (.inr (.act (.inl x))) → o (.inr (.inl c))) (x s) :
    Law.Calls (Sum.elim o' fun _ => false) ((spy F N Γ μ).host x s) (o x).toNat := by
  have le : ∀ {a b : Bool}, (a → b) → a.toNat ≤ b.toNat := by decide
  rcases x with (c | z) | (e | (⟨i, x, a⟩ | i) | p) | e
  · exact Law.calls_map.2 (calls_call _ (le (h₁ c)))
  · exact calls_add (m := 0) (tip_calls fun u => by exact calls_call _ (le (h₂ u z))) fun _ => Law.calls_map.2 (calls_call _ le_rfl)
  · exact calls_add (m := 0) (calls_call _ (le (h₃ _ _))) fun _ => Law.calls_map.2 (calls_call _ le_rfl)
  · exact Law.calls_map.2 (calls_call _ (le (h₃ _ _)))
  · trivial
  · exact p.elim
  · refine Law.calls_map.2 ?_; cases s.2.2 e; exacts [Hop.calls_sample _, trivial]
theorem asker_step (h : F.Costs m a b c d e) (good once x s) : Law.Calls (onAsk m) ((asker F N Γ good once).host x s)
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
    Law.Calls onProve ((asker F N Γ good once).host x s) (onAct x).toNat := by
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
/-- One step, for a mark o on the lister's calls: what it costs at oracles, for values and for guesses. -/
theorem lister_step (once y₀) (o : _ → Bool) {a b c d e ns na v j g : ℕ} (h : F.Costs (o ∘ .inl) a b c d e)
    (hs : ∀ s u, Law.Calls ((o ∘ .inl) ∘ .inr) (Γ.simulate s u) ns) (ha : ∀ s π, Law.Calls ((o ∘ .inl) ∘ .inr) (T.audit s π) na)
    (hv : ∀ x, (o (.inr (.output x))).toNat ≤ v) (hg : ∀ x, (o (.inr (.act (.inr x)))).toNat ≤ g)
    (hj : ∀ z, (T.salted z).length * g ≤ j) (x s) : Law.Calls o ((lister F N Γ T once y₀).host x s)
      ((onOracle (o ∘ .inl) x).toNat + j * (onOracle Sum.isRight x).toNat + g * (onGuess x).toNat +
        (v + (c + d) + ns + na) * (onAct x).toNat) := by
  rcases x with (x | z) | x | (x | x) | p
  · exact Law.calls_map.2 (calls_call _ (by simp [onOracle, add_assoc]))
  · refine calls_le (n := (T.salted z).length * g) (calls_foldr (fun t => ?_) _)
      (fun _ => Law.calls_map.2 (calls_left (query_calls F Γ _ z _))) ?_
    · exact tip_calls fun u => calls_call _ (hg u)
    have := hj z; simp [onOracle]; omega
  · trivial
  · refine calls_mono (n := v + (c + d + (ns + na))) ?_ (by simp [onAct]; omega)
    simp only [lister]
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
      ((lister F N Γ T once y₀).host x s) := by
  rcases x with (x | z) | x | (x | x) | p
  · exact Ends.map (Ends.all _ fun _ => Nat.le_add_right ..)
  · exact Ends.then _ fun _ => Ends.map (((query_ends F Γ z _).imp fun _ h => h.trans (by simp [onOracle])).via _)
  · exact Nat.le_add_right ..
  · simp only [lister]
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
    Law.Calls o ((lister F N Γ T once y₀).last w s) (w.length * v) := by
  refine calls_add (m := 0) (calls_foldr (fun x => ?_) _) fun _ => trivial
  exact calls_call _ (hv x)
theorem spy_counts (μ : PMF Y) (A : (users F N Γ Y).Tester) (pk) : let B := (spy F N Γ μ).run A pk
    (∀ m u, (∀ k, Law.Calls (below m) (A k) u) → Law.Calls (onOracle m) B u) ∧
    (∀ h, (∀ k, Law.Calls onOuter (A k) h) → Law.Calls onGuess B h) ∧ (∀ n, (∀ k, Law.Calls onRequest (A k) n) → Law.Calls onAct B n) ∧
    ∀ l, (∀ k, Law.Calls onChallenge (A k) l) → Ends (·.length ≤ l) B := by
  refine ⟨fun m _ => spy_calls F Γ μ A pk (spy_step F Γ μ _ _ (fun _ h => h) nofun nofun),
    fun _ => spy_calls F Γ μ A pk (spy_step F Γ μ _ _ nofun (fun _ _ _ => rfl) nofun),
    fun _ => spy_calls F Γ μ A pk (spy_step F Γ μ _ _ nofun nofun fun _ _ _ => rfl), fun l h => Ends.aside _ ?_⟩
  refine (ends_size (o₂ := onChallenge) (k₁ := 1) (k₂ := 0) (·.2.1.length) (fun x s => ?_) (h _) (h _) _).bind fun r hr =>
    hr.trans_eq (by simp)
  rcases x with (c | z) | (e | (⟨i, x, a⟩ | i) | p) | e
  · exact (Ends.all _ fun _ => by simp).map
  · exact Ends.then _ fun _ => (Ends.all _ fun _ => by simp).map
  · exact Ends.then _ fun _ => (Ends.all _ fun _ => by simp).map
  · exact (Ends.all _ fun _ => by simp).map
  · exact Nat.le_add_right ..
  · exact p.elim
  · exact (Ends.all _ fun _ => by simp [onChallenge]).map
variable (B : (proving F N Γ).guessing.Player (List (Seat F N)))
theorem asker_fits (good once) {u} (hn : ∀ k, Law.Calls onAct (B k) n) (ha : Law.Calls Sum.isRight F.keygen a)
    (hb : ∀ pk, Law.Calls Sum.isRight (F.read pk) b) (hu : ∀ k, Law.Calls (onOracle Sum.isRight) (B k) u) :
    Asker.Fits ((asker F N Γ good once).run B ()) (u + N * (a + b)) n := by
  have h := costs_right F ha hb
  refine fits_iff.2 ⟨?_, ?_⟩
  · exact calls_le (calls_add (up_calls F (Law.calls_map.2 (Hop.calls_each fun _ => ha))) fun _ => Law.calls_map.2 (up_calls F (reads_calls F hb _)))
      (fun y => calls_add (m := 0) (calls_two (asker_step F Γ h good once) (hu _) (hn _) _) fun r => Law.calls_map.2 (up_calls F
        (Law.calls_map.2 (calls_mapM (k := 0) (fun _ => Law.calls_map.2 (value_calls F h ..)) _)))) (by ring_nf; omega)
  · exact calls_le (calls_add (up_proofs F _) fun _ => Law.calls_map.2 (up_proofs F _)) (fun y =>
      calls_add (m := 0) (calls_serve_le (asker_proofs F Γ good once) (hn _) _) fun r => Law.calls_map.2 (up_proofs F _)) (by omega)
theorem lister_counts (once y₀ pk) (hn : ∀ k, Law.Calls onAct (B k) n) : let X := (lister F N Γ T once y₀).run B pk
    (∀ l, (∀ k, Ends (·.length ≤ l) (B k)) → Law.Calls onValue X (n + l)) ∧
    (∀ m r a b c d e ns na, F.Costs m a b c d e → (∀ s u, Law.Calls (m ∘ .inr) (Γ.simulate s u) ns) →
      (∀ s π, Law.Calls (m ∘ .inr) (T.audit s π) na) → (∀ k, Law.Calls (onOracle m) (B k) r) →
      Law.Calls (onOracle m) X (r + N * b + n * (c + d + ns + na))) ∧
    ∀ u, (∀ k, Law.Calls (onOracle Sum.isRight) (B k) u) →
      (∀ g j, (∀ z, (T.salted z).length ≤ j) → (∀ k, Law.Calls onGuess (B k) g) → Law.Calls onGuess X (g + j * u)) ∧
      ∀ t na, (∀ v z, (Γ.guess v z).length ≤ t) → (∀ s π, Law.Calls (fun _ => true) (T.audit s π) na) →
        Ends (·.length ≤ t * (u + n * na)) X := by
  have z := fun {α} (p : Prog _ V α) => calls_none (o := fun _ => false) p fun _ => rfl
  refine ⟨fun l hl => ?_, fun m r a b c d e ns na h hs ha hr => ?_, fun u hu => ⟨fun g j hj hg => ?_, fun t na ht ha => ?_⟩⟩
  · refine calls_le (n := 0) (Law.calls_map.2 (calls_left (calls_none _ fun _ => rfl))) (fun y =>
      ((hl _).served _ _).calls (b := l) (calls_serve_le (fun x s => calls_mono (lister_step F Γ T once y₀ onValue
        (costs_none F _ fun _ => rfl) (fun _ _ => z _) (fun _ _ => z _) (v := 1) (g := 0) (j := 0) (fun _ => le_rfl) (fun _ => le_rfl)
        (by simp) x s) (by cases x <;> simp [onOracle, onValue])) (hn _) _) fun r hr =>
          calls_mono (lister_last F Γ T once y₀ onValue (v := 1) (fun _ => le_rfl) _ _) (by simpa using hr)) (by omega)
  · refine calls_le (Law.calls_map.2 (calls_left (reads_calls F h.read _))) (fun y => calls_add (m := 0)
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
  · refine Ends.bind (T := fun y : (Fin N → F.PK) × (lister F N Γ T once y₀).σ => y.2.2.2.2.2.length = 0) (Ends.then _ fun _ => rfl) fun y hy =>
      (ends_size (·.2.2.2.2.length) (lister_size F Γ T once y₀ ha) (hu _) (hn _) _).bind fun r hr => Ends.then _ fun _ => ?_
    show List.length _ ≤ _
    refine (List.length_filterMap_le ..).trans ((length_flatMap_le (ht _) _).trans (Nat.mul_le_mul_left _ (hr.trans ?_)))
    simp [hy, mul_comm]

variable [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] (Γ' : Nizk.System rel' V P' K) (J : Subjects V F.St) (rc : P → P')
  (B' : (proving F N Γ').guessing.Player (List (Seat F N)))
theorem renamer_step (o' : (G ⊕ Z) ⊕ (proving F N Γ).guessing.Ask → Bool) (n : (G ⊕ Z) ⊕ (proving F N Γ').guessing.Ask → ℕ) (s)
    (h₁ : ∀ pk d c, Law.Calls (o' ∘ .inl) (J.world (swaps F (m := N) pk d) c) (n (.inl c)))
    (h₂ : ∀ x, (o' (.inr (.act (.inl x)))).toNat ≤ n (.inr (.act (.inl x)))) (h₃ : ∀ y, (o' (.inr (.act (.inr y)))).toNat ≤ n (.inr (.act (.inr y)))) (c) :
    Law.Calls o' ((renamer F N Γ Γ' J rc).host c s) (n c) := by
  rcases c with c | x | (x | y) | p
  exacts [Law.calls_map.2 (calls_left (h₁ _ _ c)), trivial, Law.calls_map.2 (calls_call _ (h₂ x)), Law.calls_map.2 (calls_call _ (h₃ y)), p.elim]
theorem renamer_counts : let X := (renamer F N Γ Γ' J rc).run B'
    (∀ n, (∀ k, Law.Calls onAct (B' k) n) → ∀ k, Law.Calls onAct (X k) n) ∧ (∀ n, (∀ k, Law.Calls onGuess (B' k) n) → ∀ k, Law.Calls onGuess (X k) n) ∧
    (∀ l, (∀ k, Ends (·.length ≤ l) (B' k)) → ∀ k, Ends (·.length ≤ l) (X k)) ∧
    (∀ u b, (∀ pk, Law.Calls Sum.isRight (F.read pk) b) → (∀ k, Law.Calls (onOracle Sum.isRight) (B' k) u) →
      ∀ k, Law.Calls (onOracle Sum.isRight) (X k) (u + N * b)) ∧
    ∀ o r u a b c d e, F.Costs (Sum.elim o fun _ => false) a b c d e → (∀ k, Law.Calls (onOracle (Sum.elim o fun _ => false)) (B' k) r) →
      (∀ k, Law.Calls (onOracle J.holds) (B' k) u) → ∀ k, Law.Calls (onOracle (Sum.elim o fun _ => false)) (X k) (r + N * b + u * (c + d)) := by
  have run {o o' n b k} (h : ∀ k, Law.Calls o (B' k) n) (hb : Law.Calls (o' ∘ .inl) (reads F N k) b)
      (step : ∀ c d, Law.Calls o' ((renamer F N Γ Γ' J rc).host c d) (o c).toNat) : Law.Calls o' ((renamer F N Γ Γ' J rc).run B' k) (n + b) :=
    calls_le (Law.calls_map.2 (calls_left hb)) (fun _ => calls_add (m := 0) (calls_serve_le step (h _) _) fun _ => trivial) (by omega)
  refine ⟨fun n h k => run (b := 0) h (calls_none _ fun _ => rfl) fun c d => renamer_step F Γ Γ' J rc _ (fun c => (onAct c).toNat) d
      (fun _ _ _ => calls_none _ fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) c,
    fun n h k => run (b := 0) h (calls_none _ fun _ => rfl) fun c d => renamer_step F Γ Γ' J rc _ (fun c => (onGuess c).toNat) d
      (fun _ _ _ => calls_none _ fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) c,
    fun l h k => Ends.then _ fun y => ((h _).served _ _).bind fun _ h => h,
    fun u b hb h k => run h (reads_calls F hb k) fun c d => renamer_step F Γ Γ' J rc _ (fun c => (onOracle Sum.isRight c).toNat) d (fun _ _ c => ?_)
      (fun _ => le_rfl) (fun _ => le_rfl) c,
    fun o r u a b c d e hc h h' k => ?b⟩
  · rcases c with c | z
    · exact calls_call _ le_rfl
    simp only [Subjects.world, Subjects.relay]
    cases J.get z
    · exact calls_call _ le_rfl
    · exact calls_le (n := 0) (calls_left (calls_none _ fun _ => rfl)) (fun _ => Law.calls_map.2 (calls_call _ le_rfl)) le_rfl
  refine calls_le (Law.calls_map.2 (calls_left (reads_calls F hc.read k))) (fun y => calls_add (m := 0)
    (calls_two (k₁ := 1) (k₂ := c + d) (fun x s => renamer_step F Γ Γ' J rc _
      (fun x => 1 * (onOracle (Sum.elim o fun _ => false) x).toNat + (c + d) * (onOracle J.holds x).toNat) s (fun _ _ x => ?_)
      (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) x) (h _) (h' _) _) fun _ => trivial) (by ring_nf; omega)
  rcases x with x | z
  · exact calls_call _ (by simp [onOracle])
  simp only [Subjects.world, Subjects.relay, onOracle, Subjects.holds, Sum.elim_inr]
  cases J.get z
  · exact calls_call _ (Nat.zero_le _)
  · refine calls_le (m := 0) (calls_left (Law.calls_map.2 (calls_add (n := 0) trivial fun _ => claim_calls F hc ..)))
      (fun _ => Law.calls_map.2 (calls_call _ le_rfl)) (by simp)
end Vrf.Symmetric.Many
