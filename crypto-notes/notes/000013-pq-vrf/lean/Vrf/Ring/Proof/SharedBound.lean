import Vrf.Ring.Proof.SharedEnds
/-! # Part 3 in the shared game -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
theorem find?_congr' {α : Type} {p q : α → Bool} {l : List α} (h : ∀ a ∈ l, p a = q a) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
namespace Scheme
variable {W : Ideal.World} {K X M V Y B : Type} {S : Scheme W K X M V} (L : S.Listed) {U : ℕ} [Fintype K] [Nonempty K]
  (ω : W.Ω) (pk : Fin U → V)
/-- The entry that a request names. -/
def Listed.entry : L.Call Y U → Option (Fin U × X)
  | .inr (.output e) => some e | .inr (.act (.prove i _ x ..)) => some (i, x) | _ => none
def Listed.asked : L.Call Y U → S.Mid U → List (Fin U × X) | .inr (.output e), s => e :: s.1 | _, s => s.1
def Listed.shown : L.Call Y U → S.Mid U → List (Fin U × X)
  | .inr (.act (.prove i l x ..)), s => if pk i ∈ l ∧ (L.ring l).isSome then (i, x) :: s.2.1 else s.2.1
  | _, s => s.2.1
variable {val val' : Fin U × X → V} {y y' : Fin U × X → Y} {hash hash' : List (Fin U × X) → X × V → Y}
theorem Listed.model_next (c : L.Call Y U) (s : S.Mid U) : ∀ r ∈ (L.model ω pk val y hash c s).support,
    r.2.1 = L.asked c s ∧ r.2.2.1 = L.shown pk c s := by
  intro r hr
  rcases c with ((z | z) | a) | e | ⟨i, l, x, m, a⟩ | i | p <;> simp only [model] at hr
  case inr.act.prove =>
    simp only [asked, shown]
    split at hr <;> rename_i h
    · rcases e : L.ring l with _ | g <;> rw [e] at hr
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; simp
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; simp [h]
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; simp [h]
  case inl.inl.inr => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨rfl, rfl⟩
  all_goals obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, rfl⟩
theorem Listed.model_congr (c : L.Call Y U) (s : S.Mid U) (h : ∀ a, c = .inl (.inr a) → hash s.2.1 a = hash' s.2.1 a)
    (h' : ∀ e ∈ L.asked c s, y e = y' e) (h'' : ∀ e ∈ L.shown pk c s, val e = val' e) :
    L.model ω pk val y hash c s = L.model ω pk val' y' hash' c s := by
  rcases c with ((z | z) | a) | e | ⟨i, l, x, m, a⟩ | i | p <;> simp only [model]
  · rw [h a rfl]
  · rw [h' e List.mem_cons_self]
  · split <;> rename_i e
    · rcases e' : L.ring l with _ | g
      · rfl
      · rw [h'' (i, x) (by simp [shown, e, e'])]
    · rfl
theorem Listed.mem_next {c : L.Call Y U} {s : S.Mid U} {e} (h : e ∈ L.asked c s ∨ e ∈ L.shown pk c s) :
    (e ∈ s.1 ∨ e ∈ s.2.1) ∨ L.entry c = some e := by
  rcases c with ((z | z) | a) | e | ⟨i, l, x, m, a⟩ | i | p <;> simp only [asked, shown, entry] at h ⊢ <;> try exact .inl h
  · rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h <;> simp [*]
    · simp [h]
  · split at h
    · rcases h with h | h
      · simp [h]
      · rcases List.mem_cons.1 h with rfl | h <;> simp [*]
    · exact .inl h
theorem Listed.sub_asked (c : L.Call Y U) (s : S.Mid U) : s.1 ⊆ L.asked c s := by
  unfold asked; split <;> simp
theorem Listed.sub_shown (c : L.Call Y U) (s : S.Mid U) : s.2.1 ⊆ L.shown pk c s := by
  unfold shown; split
  · split <;> simp
  · simp
/-- Another member has the same entry on the same input. -/
def Twin (g : Fin U × X → B) (e : Fin U × X) : Prop := g e ∈ {v | ∃ j, j ≠ e.1 ∧ g (j, e.2) = v}
def Listed.Clashes (g : Fin U × X → B) (c : L.Call Y U) (s : S.Mid U) : Prop :=
  ∃ e, L.entry c = some e ∧ ¬ (e ∈ s.1 ∨ e ∈ s.2.1) ∧ Twin g e
def Listed.Guesses (g : Fin U × X → V) (c : L.Call Y U) (s : S.Mid U) : Prop :=
  ∃ a, c = .inl (.inr a) ∧ ∃ i, (i, a.1) ∉ s.2.1 ∧ g (i, a.1) = a.2
def Apart (g : Fin U × X → B) (s : S.Mid U) : Prop := ∀ e, e ∈ s.1 ∨ e ∈ s.2.1 → ¬ Twin g e
theorem Listed.apart_next {g : Fin U × X → B} {c : L.Call Y U} {s : S.Mid U} (i : Apart g s) (n : ¬ L.Clashes g c s) {e}
    (h : e ∈ L.asked c s ∨ e ∈ L.shown pk c s) : ¬ Twin g e := by
  by_cases o : e ∈ s.1 ∨ e ∈ s.2.1
  · exact i e o
  · exact fun t => n ⟨e, (L.mem_next pk h).resolve_left o, o, t⟩
theorem patch_apart {C : Type} {g : Fin U × X → B} {e} (h : ¬ Twin g e) (a : Fin U × X → C) (b : X × B → C) :
    patch (fun e => (e.2, g e)) a b (e.2, g e) = a e :=
  patch_at (pos := fun e => (e.2, g e)) a b fun j hj => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hj
    exact Prod.ext (by_contra fun n => h ⟨j.1, n, h1 ▸ h2⟩) h1
variable [Fintype X] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y] (A : ((L.vrf Y).system U false).Player Prop)
  (f : Fin U × X → V) (y) (b : X × V → Y)
abbrev Listed.middle (f : Fin U × X → V) (y : Fin U × X → Y) (b : X × V → Y) := L.model ω pk f y (written f y b)
omit [Fintype X] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y] in
theorem Listed.ideal_middle : let H := patch (fun e => (e.2, f e)) y b
    let ε := ever (L.middle ω pk f y b) (fun c s => L.Guesses f c s ∨ L.Clashes f c s) (A pk) (S.mid₀ U)
    L.yes A ω pk f (fun e => H (e.2, f e)) (fun _ => H) ≤ L.yes A ω pk f y (written f y b) + ε ∧
    L.yes A ω pk f y (written f y b) ≤ L.yes A ω pk f (fun e => H (e.2, f e)) (fun _ => H) + ε := by
  refine until_bad (Inv := Apart f) (fun c s i n => ⟨L.model_congr ω pk c s ?_ (fun e he => ?_) fun _ _ => rfl, fun r hr e he => ?_⟩)
    _ (fun _ => ind_le_one _) _ (by simp [Apart, mid₀])
  · rintro a rfl
    rcases e : s.2.1.find? fun e => (e.2, f e) = a with _ | e'
    · rw [written, e]; refine dif_neg ?_
      rintro ⟨j, rfl⟩
      exact n (.inl ⟨_, rfl, j.1, fun h => by simpa using List.find?_eq_none.1 e j h, rfl⟩)
    · have := List.find?_some e
      rw [written, e, ← of_decide_eq_true this]
      exact patch_apart (i e' (.inr (List.mem_of_find?_eq_some e))) y b
  · exact patch_apart (L.apart_next pk i (fun h => n (.inr h)) (.inl he)) y b
  · obtain ⟨h1, h2⟩ := L.model_next ω pk c s r hr
    exact L.apart_next pk i (fun h => n (.inr h)) (h1 ▸ h2 ▸ he)
omit [Fintype X] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y] in
theorem Listed.blind_middle (t : X × Y → V) : let v := fun e => patch (fun e => (e.2, y e)) f t (e.2, y e)
    let ε := ever (L.middle ω pk f y b) (L.Clashes y) (A pk) (S.mid₀ U)
    L.yes A ω pk v y (written v y b) ≤ L.yes A ω pk f y (written f y b) + ε ∧
    L.yes A ω pk f y (written f y b) ≤ L.yes A ω pk v y (written v y b) + ε := by
  refine until_bad (Inv := Apart y) (fun c s i n => ⟨L.model_congr ω pk c s ?_ (fun _ _ => rfl) fun e he => ?_, fun r hr e he => ?_⟩)
    _ (fun _ => ind_le_one _) _ (by simp [Apart, mid₀])
  · rintro a rfl
    rw [written, written, find?_congr' fun e he => by rw [patch_apart (i e (.inr he))]]
  · exact patch_apart (L.apart_next pk i n (.inr he)) f t
  · obtain ⟨h1, h2⟩ := L.model_next ω pk c s r hr
    exact L.apart_next pk i n (h1 ▸ h2 ▸ he)
omit [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y] in
theorem Listed.clashes_rare [Fintype B] [Nonempty B] (D : Set (Fin U × X)) (t : Fin U × X → B) (c : L.Call Y U) (s : S.Mid U)
    (h : ∀ e ∈ D, e ∈ s.1 ∨ e ∈ s.2.1) : mean (unif (Fin U × X → B)) (fun g => ind (L.Clashes (merge D t g) c s)) ≤
      (second c).toNat * (U / Fintype.card B) := by
  by_cases n : ∃ e, L.entry c = some e ∧ ¬ (e ∈ s.1 ∨ e ∈ s.2.1)
  · obtain ⟨e, h1, h2⟩ := n
    have : second c = true := by rcases c with c | c; · cases h1
                                 · rfl
    rw [this, Bool.toNat_true, Nat.cast_one, one_mul]
    refine le_trans (mean_ind_mono _ fun g _ h => ?_)
      (fresh_hit (fun he => h2 (h e he)) t (fun g => {v | ∃ j, j ≠ e.1 ∧ g (j, e.2) = v}) U (fun g => ?_) fun g v => ?_)
    · obtain ⟨e', h1', -, tw⟩ := h; cases h1.symm.trans h1'; exact tw
    · refine le_trans (Set.encard_le_encard fun v ⟨j, _, e'⟩ => (⟨j, trivial, e'⟩ : v ∈ (fun j => g (j, e.2)) '' Set.univ))
        ((Set.encard_image_le ..).trans (by simp))
    · ext w; refine exists_congr fun j => and_congr_right fun n => ?_
      have : (j, e.2) ≠ e := fun h => n (congrArg Prod.fst h)
      simp [this]
  · exact (mean_le _ fun g _ => (ind_neg fun ⟨e, h1, h2, _⟩ => n ⟨e, h1, h2⟩).le).trans zero_le
omit [Fintype Y] [Nonempty Y] in
theorem Listed.guesses_rare (t : Fin U × X → V) (c : L.Call Y U) (s : S.Mid U) :
    mean (unif (Fin U × X → V)) (fun g => ind (L.Guesses (merge {e | e ∈ s.2.1} t g) c s)) ≤
      (onOut c).toNat * (U / Fintype.card V) := by
  by_cases n : ∃ a, c = .inl (.inr a)
  · obtain ⟨a, rfl⟩ := n
    refine le_trans (mean_ind_mono (E' := fun g => ∃ i ∈ Finset.univ, (i, a.1) ∉ s.2.1 ∧ merge {e | e ∈ s.2.1} t g (i, a.1) = a.2) _
      fun g _ ⟨a', h, i, hi⟩ => by cases h; exact ⟨i, Finset.mem_univ i, hi⟩) ((mean_ind_exists_le ..).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ≥0∞) / Fintype.card V) fun i _ => ?_).trans (by simp [onOut, div_eq_mul_inv])
    by_cases h : (i, a.1) ∈ s.2.1
    · simp [h, ind]
    · simpa [h] using fresh_hit (S := {e | e ∈ s.2.1}) h t (fun _ => {a.2}) 1 (by simp) fun _ _ => rfl
  · exact (mean_le _ fun g _ => (ind_neg fun ⟨a, h, _⟩ => n ⟨a, h⟩).le).trans zero_le
omit [Fintype Y] [Nonempty Y] in
theorem Listed.ever_values (bad : (Fin U × X → V) → L.Call Y U → S.Mid U → Prop) (o) (ε : ℝ≥0∞) (n : ℕ) (c : (A pk).Calls o n)
    (rare : ∀ t c s, mean (unif (Fin U × X → V)) (fun g => ind (bad (merge {e | e ∈ s.2.1} t g) c s)) ≤ (o c).toNat * ε) :
    mean (unif (Fin U × X → V)) (fun f => ever (L.middle ω pk f y b) (bad f) (A pk) (S.mid₀ U)) ≤ n * ε := by
  have := ever_hidden (fun f => L.middle ω pk f y b) bad (fun s => {e | e ∈ s.2.1}) (fun c s => {e | e ∈ L.shown pk c s}) o ε
    (fun c s => L.sub_shown pk c s) (fun t t' c s h => L.model_congr ω pk c s (fun a _ => by
      rw [written, written, find?_congr' fun e he => by rw [h e (L.sub_shown pk c s he)]]) (fun _ _ => rfl) h)
    (fun t c s r hr => by rw [(L.model_next ω pk c s r hr).2]) rare (A pk) n (S.mid₀ U) (fun _ => Classical.arbitrary V) c
  simpa [mid₀, show ∀ t g : Fin U × X → V, merge ∅ t g = g from fun _ _ => funext fun _ => if_neg id] using this
omit [Fintype V] [Nonempty V] in
theorem Listed.ever_outputs (n : ℕ) (c : (A pk).Calls second n) :
    mean (unif (Fin U × X → Y)) (fun y => ever (L.middle ω pk f y b) (L.Clashes y) (A pk) (S.mid₀ U)) ≤ n * (U / Fintype.card Y) := by
  have := ever_hidden (fun y => L.middle ω pk f y b) L.Clashes (fun s => {e | e ∈ s.1 ∨ e ∈ s.2.1})
    (fun c s => {e | e ∈ L.asked c s ∨ e ∈ L.shown pk c s}) second (U / Fintype.card Y)
    (fun c s e => Or.imp (L.sub_asked c s ·) (L.sub_shown pk c s ·)) (fun t t' c s h => L.model_congr ω pk c s (fun a _ => by
      rw [written, written]
      rcases e : s.2.1.find? fun e => (e.2, f e) = a with _ | e'
      · rfl
      · exact h e' (.inr (L.sub_shown pk c s (List.mem_of_find?_eq_some e)))) (fun e he => h e (.inl he)) fun _ _ => rfl)
    (fun t c s r hr => by rw [(L.model_next ω pk c s r hr).1, (L.model_next ω pk c s r hr).2])
    (fun t c s => L.clashes_rare _ t c s fun _ h => h) (A pk) n (S.mid₀ U) (fun _ => Classical.arbitrary Y) c
  simpa [mid₀, show ∀ t g : Fin U × X → Y, merge ∅ t g = g from fun _ _ => funext fun _ => if_neg id] using this
end Scheme
end Vrf.Ring
