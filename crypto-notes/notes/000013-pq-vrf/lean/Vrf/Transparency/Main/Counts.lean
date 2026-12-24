import Vrf.Transparency.Proof.Teller
import Vrf.Transparency.Proof.Costs
import Vrf.Transparency.Statement.Counts
/-! # The calls of the distinguisher -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Core Function Labelling
variable {G X U Y Key Pub Z P K S α : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
  (L : Labelling R U Y Key Pub) {rel : S → Key × Key → Prop} (Γ : System rel V P K) {g np nv ns q n : ℕ}

def tryWeight {H : Type} (o : H → ℕ) (a b c : ℕ) : Try H Z S P → ℕ
  | .other x => o x | .hash _ => a | .simulate _ => b | .check .. => c | .guesses => 0
def tellWeight (o : Tell (G ⊕ X) X → ℕ) (a : ℕ) : Tell ((G ⊕ X) ⊕ Z) X → ℕ
  | .pass (.inl c) => o (.pass c) | .pass (.inr _) => a | .pub => o .pub | .label x => o (.label x)
def backWeight (o : Tell (G ⊕ X) X → ℕ) (a b κ κ' : ℕ) : Back ((G ⊕ X) ⊕ Z) X S N → ℕ
  | .pass (.inl c) => o (.pass c) | .pass (.inr _) => a | .pub .. => max κ (o .pub)
  | .label _ _ x => κ' + max (o (.label x)) (o (.pass (.inr x))) | .key _ => 0 | .prove .. => b
variable {Γ} (law : Γ.Lawful g np nv ns)
include law
theorem ideal_costs {H : Type} {A : H → Type} {o : H → ℕ} {a : ℕ} {B : Trier A V S (Key × Key) P K α} (watch : Bool)
    (h : Costs (tryWeight o a (a * ns) (a * nv)) B n) : Costs (Sum.elim o fun _ => a) (Γ.ideal watch B) n := by
  have own {β} {p : Prog Z V β} {m} (h : Law.Calls (fun _ => true) p m) : Costs (Sum.elim o fun _ => a) (own p : World A V β) (a * m) :=
    (Costs.of_calls a h).via fun _ => .call le_rfl
  refine h.serve (fun c u => ?_) _
  cases c with
  | other x => exact .map _ (.call le_rfl)
  | hash z => exact (own (Γ.calls_query watch z u)).le (by simp [tryWeight])
  | simulate s => exact .map _ (own (calls_record (law.simulate s _) _))
  | check s p => exact .map _ (own (by simpa using calls_serve_one (k := 1) (fun z u => Γ.calls_query watch z u) (law.verify s p) u))
  | guesses => trivial
variable {o : Tell (G ⊕ X) X → ℕ} {a b : ℕ} (two : Bool) (t : ℕ)
theorem inner_costs {B : Trier (Inner R X U Y Pub P S) V S (Key × Key) P K α} (c : ℕ)
    (h : Costs (tryWeight (Sum.elim o fun _ => b) a (a * ns) (a * nv)) B n) :
    Costs (tryWeight o a b c) (((Prod.fst <$> Γ.ideal false B).via up : Trier _ V S (Key × Key) P K α)) n :=
  ((ideal_costs law false h).map _).via fun c => by rcases c with (c | s) | z <;> exact .call le_rfl
theorem trial_costs {F : Front R X U Y Key Pub V P S N Prop}
    (h : Costs (tryWeight (Sum.elim o fun _ => a * ns) a (a * ns) (a * nv)) (F.serve (L.back Γ two t) Held.empty) n) :
    Costs (tellWeight o a) (L.trial Γ two t F) n := by
  rw [trial_eq]
  refine ((ideal_costs law true ((inner_costs law _ h).bind (m := 0) fun _ => .map _ (.call le_rfl))).map _).via fun c => ?_
  rcases c with (c | _ | x) | z <;> exact .call le_rfl
theorem back_costs {κ κ' c' : ℕ} (c : Back ((G ⊕ X) ⊕ Z) X S N) (s : Held X Y Key Pub N)
    (h : ∀ j l, c = .pub j l → Costs (fun g => o (.pass (.inl g))) (L.key j (s.keys j)) κ ∧
      Costs (fun g => o (.pass (.inl g))) (L.keyless j (s.fakes j)) κ)
    (h' : ∀ j l x, c = .label j l x → (source two t j l = .real → Costs (fun g => o (.pass (.inl g))) (L.key j (s.keys j)) κ') ∧
      (source two t j l = .ideal → Costs (fun g => o (.pass (.inl g))) (L.keyless j (s.fakes j)) κ')) :
    Costs (tryWeight (Sum.elim o fun _ => b) a (a * ns) c') (L.back Γ two t c s)
      (backWeight o a (max (a * max np ns) b) κ κ' c) := by
  have und {β m} {p : Prog G R β} (h : Costs (fun g => o (.pass (.inl g))) p m) : Costs (tryWeight (Sum.elim o fun _ => b) a (a * ns) c')
      (under p : Trier (Inner R X U Y Pub P S) V S (Key × Key) P K β) m := h.via fun _ => .call le_rfl
  rcases c with ((c | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp only [back, backWeight]
  · exact .map _ (.call le_rfl)
  · exact .map _ (.call le_rfl)
  · split <;> refine (Costs.bind (n := max κ (o .pub)) (m := 0) ?_ fun _ => .pure _).le le_rfl
    · exact .map _ ((und (h j l rfl).1).le (le_max_left ..))
    · exact .map _ ((und (h j l rfl).2).le (le_max_left ..))
    · exact .map _ (.call (le_max_right ..))
  · split
    · exact (und ((h' j l x rfl).1 ‹_›)).bind fun _ => Costs.bind (m := 0) (.call (le_max_right ..)) fun _ => trivial
    · refine (und ((h' j l x rfl).2 ‹_›)).bind fun _ => .map _ ?_
      unfold Labelling.draw; split
      · trivial
      · exact fun _ _ => trivial
    · exact .map _ (.call ((le_max_left ..).trans (Nat.le_add_left ..)))
  · trivial
  · refine .map _ ?_
    split
    · exact .call (le_max_of_le_left (Nat.mul_le_mul_left _ (le_max_right ..)))
    split
    · exact .call (le_max_right ..)
    split
    · refine Costs.le (Costs.via (Costs.of_calls a (law.prove _ _)) fun _ => ?_) (le_max_of_le_left (Nat.mul_le_mul_left _ (le_max_left ..)))
      exact .call le_rfl
    · trivial
/-- Weights that pass over key generation. -/
theorem serve_costs {c' : ℕ} (ho : ∀ g, o (.pass (.inl g)) = 0) {F : Front R X U Y Key Pub V P S N α}
    (h : Costs (backWeight o a (max (a * max np ns) b) 0 0) F n) (s : Held X Y Key Pub N) :
    Costs (tryWeight (Sum.elim o fun _ => b) a (a * ns) c') (F.serve (L.back Γ two t) s) n :=
  h.serve (fun c s => back_costs L law two t c s (fun _ _ _ => ⟨.zero _ ho _, .zero _ ho _⟩)
    fun _ _ _ _ => ⟨fun _ => .zero _ ho _, fun _ => .zero _ ho _⟩) s
omit law in
theorem fits_costs {F : Front R X U Y Key Pub V P S N α} (fit : F.Fits q n) (a b : ℕ) :
    Costs (backWeight (fun _ => 0) a b 0 0) F (a * q + b * n) :=
  (((Costs.iff.2 fit.1).mul a).add ((Costs.iff.2 fit.2).mul b)).mono
    (fun c => by rcases c with ((c | z) | _ | _ | _ | _) <;> simp [backWeight]) le_rfl
theorem trial_hashes {F : Front R X U Y Key Pub V P S N Prop} (fit : F.Fits q n) :
    Costs (tellWeight (fun _ => 0) 1) (L.trial Γ two t F) (q + n * max np ns) :=
  trial_costs L law two t (serve_costs L law two t (fun _ => rfl) ((fits_costs fit _ _).le (by simp [mul_comm])) _)
theorem trial_inputs {F : Front R X U Y Key Pub V P S N Prop} {m : ℕ} {o' : _ → Bool}
    (h : Law.Calls o' F m) (ho : ∀ x, o' (.pass (.inl (.inr x))) = true ∧ ∀ j l, o' (.label j l x) = true) :
    Costs (tellWeight (fun | .pass (.inr _) | .label _ => 1 | _ => 0) 0) (L.trial Γ two t F) m :=
  trial_costs L law two t (serve_costs L law two t (fun _ => rfl) ((Costs.iff.2 h).mono
    (fun c => by rcases c with (((c | c) | z) | _ | _ | _ | _) <;> simp [backWeight, ho]) le_rfl) _)
omit law

theorem counts : Counts := by
  intro G X U Y Key Pub Z P K S R V N L rel Γ read pubs two test t g np nv ns q n F law fit
  refine ⟨Costs.iff.1 (.map _ ((trial_hashes L law two t fit).mono ?_ le_rfl)), fun m h => Costs.iff.1 (.map _ ?_),
    fun m h => Costs.iff.1 (.map _ ((trial_inputs L law two t h fun _ => ⟨rfl, fun _ _ => rfl⟩).mono ?_ le_rfl)), fun σ h s r hr => ?_⟩
  · rintro ((c | z) | _ | _) <;> simp [tellWeight]
  · refine (trial_costs L law two t (o := fun | .label _ => 1 | _ => 0) (a := 0) (serve_costs L law two t (fun _ => rfl)
      ((Costs.iff.2 h).mono ?_ le_rfl) _)).mono ?_ le_rfl
    · rintro ((c | z) | _ | _ | _ | _) <;> simp [backWeight]
    · rintro ((c | z) | _ | _) <;> simp [tellWeight]
  · rintro (((c | c) | z) | _ | _) <;> simp [tellWeight]
  have part (a b c) := inner_costs law (o := fun _ => 0) c (serve_costs (a := a) (b := b) L law two t (fun _ => rfl)
    (fits_costs fit a _) Held.empty)
  have fits : Trier.Fits ((Prod.fst <$> Γ.ideal false (F.serve (L.back Γ two t) Held.empty)).via up : Trier _ V S (Key × Key) P K _)
      (q + n * max np ns) n 0 :=
    ⟨Costs.iff.1 ((part 1 0 0).mono (fun c => by cases c <;> simp [tryWeight]) (by simp [mul_comm])),
      Costs.iff.1 ((part 0 1 0).mono (fun c => by cases c <;> simp [tryWeight]) (by simp)),
      Costs.iff.1 ((part 0 0 1).mono (fun c => by cases c <;> simp [tryWeight]) (by simp))⟩
  rw [trial_eq, System.ideal_guesses, lawWith_via, Functor.map_map] at hr
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
  have := law.asked_le true fits _ s Γ.first x hx
  simp only [System.first, List.length_nil, zero_add, mul_zero, add_zero] at this
  refine le_trans ?_ (Nat.mul_le_mul_left g this)
  show (x.1.2.asked.flatMap _).length ≤ _
  induction x.1.2.asked with
  | nil => simp
  | cons z l ih => rw [List.flatMap_cons, List.length_append, List.length_cons, mul_add, mul_one, add_comm]
                   exact add_le_add ih (law.guesses _ _)

theorem passes : Passes := by
  intro G X U Y Key Pub Z P K R V N _ L Γ read cut b two test t g np nv ns q n k m m' A f law hcut fit hk hm hm'
  have keys : Costs (tellWeight (fun | .pass (.inl _) => 1 | _ => 0) 0) (L.trial Γ two t (f <$> run cut b A)) (m + N * k) := by
    refine trial_costs L law two t ?_
    rw [serve_map]
    have := Costs.serve_keeps (h := L.back Γ two t) (w' := tryWeight (Sum.elim (fun | .pass (.inl _) => 1 | _ => 0) fun _ => 0 * ns) 0 (0 * ns) (0 * nv))
      (Inv := fun (m : Rec X U Y Pub N) s => ∀ j l p, m.gens j = some (l, p) →
        (source two t j l = .real → (s.keys j).isSome) ∧ (source two t j l = .ideal → (s.fakes j).isSome))
      (μ := fun m => (Finset.univ.filter fun j => m.gens j = none).card * k) (fun c m s ok i => ?_) (Costs.iff.2 hm)
      (run_orderly L cut hcut b A) (s := Held.empty) nofun
    · exact .map _ (this.le (by simp [Rec.empty]))
    constructor
    · rcases c with (((c | c) | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp only [back]
      case key => exact i
      case label =>
        split
        · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ _ => i
        · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_map _ fun _ => i
        · exact Hop.leaves_map _ fun _ => i
      case pub =>
        split <;> rename_i e <;> refine Hop.leaves_bind (P := fun r : Pub × Held X Y Key Pub N => ∀ j' l' p, update m.gens j (some (l, r.1)) j' = some (l', p) →
          (source two t j' l' = .real → (r.2.keys j').isSome) ∧ (source two t j' l' = .ideal → (r.2.fakes j').isSome)) 
          (Hop.leaves_map _ fun _ j' l' p e' => ?_) (fun r h => leaves_pure.2 (by split <;> split <;> exact h)) <;> rcases gens_update e' with ⟨rfl, e₂⟩ | ⟨ne, e₂⟩ <;>
          first | (obtain ⟨rfl, -⟩ := Prod.mk.inj e₂; simp [e]) | simpa [ne] using i _ _ _ e₂
      all_goals exact Hop.leaves_map _ fun _ => i
    have cost := back_costs L law two t (o := fun | .pass (.inl _) => 1 | _ => 0) (a := 0) (b := 0 * ns) (κ := k) (κ' := 0)
      (c' := 0 * nv) c s (fun j l e => ?_) fun j l x e => ?_
    · rcases c with (((c | c) | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩)
      case pub =>
        refine ⟨_, ((Finset.univ.filter fun j => m.gens j = none).erase j).card * k, cost, fun r => Nat.mul_le_mul_right _
          (Finset.card_le_card fun i hi => by simpa using gens_none (Finset.mem_filter.1 hi).2), ?_⟩
        rw [← Finset.card_erase_add_one (a := j) (s := Finset.univ.filter fun j => m.gens j = none)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, ok⟩)]
        simp [backWeight, add_mul, add_comm]
      all_goals exact ⟨_, (Finset.univ.filter fun j => m.gens j = none).card * k, cost, fun _ => le_rfl, by simp [backWeight]⟩
    · constructor
      · cases s.keys j; exacts [Costs.iff.2 (hk j).1, trivial]
      · cases s.fakes j; exacts [Costs.iff.2 (hk j).2, trivial]
    · subst e
      obtain ⟨p, e⟩ := ok
      refine (i _ _ _ e).imp (fun h e => ?_) fun h e => ?_ <;> obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 (h e) <;> rw [h] <;> trivial
  have fit' : Front.Fits (f <$> run cut b A) q n := ⟨Law.calls_map.2 fit.1, Law.calls_map.2 fit.2⟩
  refine ⟨Costs.iff.1 (.map _ (keys.mono ?_ le_rfl)), Costs.iff.1 (.map _ (((keys.add
    (trial_inputs L law two t (Law.calls_map.2 hm') fun _ => ⟨rfl, fun _ _ => rfl⟩)).add (trial_hashes L law two t fit')).mono ?_ le_rfl))⟩ <;>
    rintro (((c | c) | z) | _ | _) <;> simp [tellWeight]
end Vrf.Transparency
