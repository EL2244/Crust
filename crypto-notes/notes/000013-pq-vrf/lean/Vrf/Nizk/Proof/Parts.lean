import Vrf.Nizk.Proof.SumHides
import Vrf.Nizk.Proof.Comap
/-! # Systems side by side: the calls of the adversary against each part -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function Vrf.Nizk.System
section
variable {G S W Z P K α : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} {o : G → Bool} {q k : ℕ}
theorem System.Lawful.mono {Γ : System rel V P K} {t np nv ns t' np' nv' ns'} (l : Γ.Lawful t np nv ns) (a : t ≤ t') (b : np ≤ np') (c : nv ≤ nv')
    (d : ns ≤ ns') : Γ.Lawful t' np' nv' ns' := ⟨l.refl, l.start, l.plain, fun u z => (l.guesses u z).trans a,
  fun s w => Law.calls_mono (l.prove s w) b, fun s π => Law.calls_mono (l.verify s π) c, fun s u => Law.calls_mono (l.simulate s u) d⟩
section
variable {Q σ : Type} {R : Q → Type} {a : Q → Bool} {n m x y : ℕ}
theorem Trier.Fits.cost {X : Trier RG V S W P K α} (f : X.Fits q n m) {h : (c : Try G Z S P) → σ → Prog Q R (c.Reply RG V W K × σ)}
    (hh : ∀ c s, Law.Calls a (h c s) ((c matches .hash _).toNat + x * (c matches .simulate _).toNat + y * (c matches .check ..).toNat)) (s) :
    Law.Calls a (X.serve h s) (q + x * n + y * m) := by
  simpa [Fin.sum_univ_three] using calls_serve (Finset.univ : Finset (Fin 3))
    ![(· matches .hash _), (· matches .simulate _), (· matches .check ..)] ![1, x, y] (h := h) (o' := a)
    (m := ![q, n, m]) (fun c u => by simpa [Fin.sum_univ_three] using hh c u) (p := X)
    (fun i _ => by fin_cases i; exacts [f.1, f.2.1, f.2.2]) s
theorem Asker.Fits.cost {B : Asker RG V S W P α} (f : B.Fits q n) {h : (c : Ask G Z S W) → σ → Prog Q R (c.Reply RG V P × σ)}
    (hh : ∀ c s, Law.Calls a (h c s) ((c matches .hash _).toNat + x * (c matches .prove ..).toNat)) (s) :
    Law.Calls a (B.serve h s) (q + x * n) := by
  simpa using calls_serve (Finset.univ : Finset (Fin 2)) ![(· matches .hash _), (· matches .prove ..)] ![1, x] (h := h) (o' := a)
    (m := ![q, n]) (fun c u => by simpa using hh c u) (p := B) (fun i _ => by fin_cases i; exacts [f.1, f.2]) s
end
variable {Z' : Type} {V' : Z' → Type} (ι : Into V V') {B : World RG V' α}
theorem Into.world_all (c : Law.Calls Sum.isRight B q) : Law.Calls (Sum.elim Sum.isRight fun _ => true) (ι.world B) q :=
  calls_via_one (fun x => by
    cases x
    · exact Hop.calls_call _ le_rfl
    · refine ι.calls_hash (fun _ => ?_) (fun _ => ?_) _ <;> exact Hop.calls_one _) c
theorem Into.world_others (c : Law.Calls (Sum.elim o fun _ => false) B k) :
    Law.Calls (Sum.elim (Sum.elim o fun _ => false) fun _ => false) (ι.world B) k :=
  calls_via_one (fun x => by
    cases x
    · exact Hop.calls_call _ le_rfl
    · refine ι.calls_hash (fun _ => ?_) (fun _ => ?_) _ <;> exact Hop.calls_call _ le_rfl) c
variable {S' W' K' : Type} {rel' : S' → W' → Prop} (φ : Hom rel' rel)
theorem Hom.asker_others (Γ : System rel V P K) {B : Asker RG V S' W' P α} (h : Law.Calls (Ask.others o) B k) :
    Law.Calls (Ask.others o) (φ.asker Γ B) k := Law.calls_map.2 (calls_serve_le (fun c L => by
  cases c with
  | prove s w =>
    simp only [askHost]; split
    · exact Law.calls_map.2 (Hop.calls_call _ le_rfl)
    · trivial
  | _ => exact Law.calls_map.2 (Hop.calls_call _ le_rfl)) h _)
theorem Hom.trier_others (cut : S' → K → K') {X : Trier RG V S' W' P K' α} (h : Law.Calls (Try.others o) X k) :
    Law.Calls (Try.others o) (φ.trier cut X) k := calls_via_one (fun c => by
  cases c <;> exact Hop.calls_call _ le_rfl) h
end
namespace Parts
variable {I G α : Type} {RG : G → Type} {S W Z P K : I → Type} {V : (i : I) → Z i → Type} {rel : (i : I) → S i → W i → Prop}
  (Γ : (i : I) → System (rel i) (V i) (P i) (K i)) {o : G → Bool} {t np nv ns q n m k : ℕ} {i j : I}
section Away
variable {Q : Type} {R : Q → Type} {a : Q → Bool} {g : (x : G ⊕ (part V i).Rest) → Prog Q R (Out RG V i x)} (h : j ≠ i) {p : Prog (Z j) (V j) α}
theorem away_calls (hg : ∀ x, Law.Calls a (g x) 1) (c : Law.Calls (fun _ => true) p n) : Law.Calls a ((away h p).via g) n :=
  away_via h p g ▸ calls_via_one (g := fun z => g (.inr (other h z))) (fun _ => hg _) c
theorem away_none (hg : ∀ y, Law.Calls a (g (.inr y)) 0) : Law.Calls a ((away h p).via g) 0 :=
  away_via h p g ▸ calls_via_zero (g := fun z => g (.inr (other h z))) (fun _ => hg _) p
end Away
variable (watch : Bool)
theorem relay_rest (l : ∀ i, (Γ i).Lawful t np nv ns) (i : I) {X : Trier RG (All V) (Σ i, S i) (Σ i, W i) (Σ i, P i) (Σ i, K i) α}
    (h : X.Fits q n m) : Law.Calls (Try.others Sum.isRight) (trier Γ watch i X) (q + ns * n + nv * m) :=
  h.cost (fun c τ => by
      rcases c with g | ⟨j, z⟩ | ⟨j, s⟩ | ⟨⟨j, s⟩, π⟩ | _ <;> simp only [relay]
      · exact Law.calls_map.2 (Hop.calls_call _ zero_le)
      · by_cases e : j = i
        · subst e; rw [step_self]; exact Law.calls_map.2 (Hop.calls_call _ zero_le)
        · rw [step_hash Γ watch e]
          exact Law.calls_map.2 (away_calls e (fun _ => Hop.calls_one _) (by simpa using (Γ j).calls_query watch z _))
      · by_cases e : j = i
        · subst e; rw [step_self]; exact Law.calls_map.2 (Law.calls_map.2 (Hop.calls_call _ zero_le))
        · rw [step_simulate Γ watch e]
          exact Law.calls_map.2 (Law.calls_map.2 (away_calls e (fun _ => Hop.calls_one _) (Law.calls_map.2
            (by simpa using calls_record ((l j).simulate s _) _))))
      · cases pick j π
        · trivial
        · simp only [Option.elim]; by_cases e : j = i
          · subst e; rw [step_self]; exact Law.calls_map.2 (Law.calls_map.2 (Hop.calls_call _ zero_le))
          · rw [step_check Γ watch e]
            exact Law.calls_map.2 (Law.calls_map.2 (away_calls e (fun _ => Hop.calls_one _) (Law.calls_map.2
              (by simpa using calls_serve_one (k := 1) (fun z u => (Γ j).calls_query watch z u) ((l j).verify s _) _))))
      · trivial) _
theorem relay_others (i : I) {X : Trier RG (All V) (Σ i, S i) (Σ i, W i) (Σ i, P i) (Σ i, K i) α}
    (h : Law.Calls (Try.others o) X k) : Law.Calls (Try.others (old o i)) (trier Γ watch i X) k := calls_serve_le (fun c τ => by
  rcases c with g | ⟨j, z⟩ | ⟨j, s⟩ | ⟨⟨j, s⟩, π⟩ | _ <;> simp only [relay]
  · exact Law.calls_map.2 (Hop.calls_call _ le_rfl)
  · by_cases e : j = i
    · subst e; rw [step_self]; exact Law.calls_map.2 (Hop.calls_call _ le_rfl)
    · rw [step_hash Γ watch e]; exact Law.calls_map.2 (away_none e fun _ => Hop.calls_call _ le_rfl)
  · by_cases e : j = i
    · subst e; rw [step_self]; exact Law.calls_map.2 (Law.calls_map.2 (Hop.calls_call _ le_rfl))
    · rw [step_simulate Γ watch e]; exact Law.calls_map.2 (Law.calls_map.2 (away_none e fun _ => Hop.calls_call _ le_rfl))
  · cases pick j π
    · trivial
    · simp only [Option.elim]; by_cases e : j = i
      · subst e; rw [step_self]; exact Law.calls_map.2 (Law.calls_map.2 (Hop.calls_call _ le_rfl))
      · rw [step_check Γ watch e]; exact Law.calls_map.2 (Law.calls_map.2 (away_none e fun _ => Hop.calls_call _ le_rfl))
  · trivial) h _
variable (J : Finset I) {B : Asker RG (All V) (Σ i, S i) (Σ i, W i) (Σ i, P i) α}
theorem asks_rest (l : ∀ i, (Γ i).Lawful t np nv ns) (i : I) (h : B.Fits q n) (u) :
    Law.Calls (Ask.others Sum.isRight) (B.serve (asks Γ J i) u) (q + max np ns * n) :=
  h.cost (fun c u => by
      rcases c with g | ⟨j, z⟩ | ⟨⟨j, s⟩, w⟩ <;> simp only [asks]
      · exact Law.calls_map.2 (Hop.calls_call _ zero_le)
      · refine Law.calls_map.2 ?_; split
        · subst_vars; exact Hop.calls_call _ zero_le
        · refine away_calls _ (fun _ => Hop.calls_one _) ?_
          unfold patched; cases (Γ j).set (u.2.1 j) z
          · exact Hop.calls_call _ (by simp)
          · trivial
      · split
        · cases pick j w
          · trivial
          · simp only [Option.elim]; split
            · subst_vars; exact Law.calls_map.2 (Hop.calls_call _ zero_le)
            · split <;> refine Law.calls_map.2 (away_calls _ (fun _ => Hop.calls_one _) ?_)
              · exact Law.calls_mono ((l j).simulate _ _) (by simp)
              · exact Law.calls_mono ((l j).prove _ _) (by simp)
        · trivial) u
theorem asks_others (i : I) (h : Law.Calls (Ask.others o) B k) (u) : Law.Calls (Ask.others (old o i)) (B.serve (asks Γ J i) u) k :=
  calls_serve_le (fun c u => by
    rcases c with g | ⟨j, z⟩ | ⟨⟨j, s⟩, w⟩ <;> simp only [asks]
    · exact Law.calls_map.2 (Hop.calls_call _ le_rfl)
    · refine Law.calls_map.2 ?_; split
      · subst_vars; exact Hop.calls_call _ le_rfl
      · exact away_none _ fun _ => Hop.calls_call _ le_rfl
    · split
      · cases pick j w
        · trivial
        · simp only [Option.elim]; split
          · subst_vars; exact Law.calls_map.2 (Hop.calls_call _ le_rfl)
          · split <;> exact Law.calls_map.2 (away_none _ fun _ => Hop.calls_call _ le_rfl)
      · trivial) h u
end Parts
open Parts in
theorem adds_holds : Laws.Adds := fun _ _ _ _ _ _ _ _ _ _ _ _ _ Γ _ E _ _ _ _ _ _ _ _ _ l =>
  ⟨fun B d => ⟨pi_sound Γ E B (fun i x => (pair i x).getD (d i)) fun _ _ _ => by simp [pair], fun i =>
    ⟨fun c => (part _ i).world_all (Law.calls_map.2 c), fun c => (part _ i).world_others (Law.calls_map.2 c)⟩⟩,
  fun X => ⟨pi_simSound Γ E X, pi_simExt Γ E, fun w i => ⟨fun f => ⟨relay_fits Γ w i f _, relay_rest Γ w l i f⟩, relay_others Γ w i⟩⟩,
  fun B => ⟨pi_slack Γ (fun i => (l i).start) E B, fun i => ⟨fun f => ⟨(asks_fits Γ _ i f _).map _, Law.calls_map.2 (asks_rest Γ _ l i f _)⟩,
    fun c => Law.calls_map.2 (asks_others Γ _ i c _)⟩⟩⟩
end Vrf.Nizk
