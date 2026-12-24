import Ledger.Averages
/-! The potential: the real table is the ideal state with values put in for the secret nodes. -/
namespace Hide
open Function
variable {τ : Type} [DecidableEq τ] {N Q Z : Nat}

def Good (seen : Finset Nat) (sec : List Nat) (ω : Nat → Nat) : Prop :=
  (∀ i ∈ sec, ω i ∉ seen) ∧ ∀ i ∈ sec, ∀ j ∈ sec, ω i = ω j → i = j
open Classical in
noncomputable def Phi (N : Nat) (seen : Finset Nat) (sec : List Nat) (F : (Nat → Nat) → ℚ) : ℚ :=
  Ex N sec fun ω => if Good seen sec ω then F ω else 0
def cst (N Q Z next len : Nat) : ℚ := ((Z + len - next : Nat) : ℚ) * Q / N

theorem Phi_mono {seen seen' sec} {F F' : (Nat → Nat) → ℚ} (hs : seen ⊆ seen') (h0 : ∀ ω, 0 ≤ F ω)
    (h : ∀ ω, Good seen' sec ω → F' ω ≤ F ω) : Phi N seen' sec F' ≤ Phi N seen sec F := by
  refine Ex_mono _ fun ω => ?_
  by_cases g : Good seen' sec ω
  · have : Good seen sec ω := ⟨fun i hi h => g.1 i hi (hs h), g.2⟩
    simp [g, this, h ω g]
  · simp only [g, ite_false]; split; exact h0 ω; exact le_rfl
theorem Phi_nonneg (hN : 0 < N) {seen sec} {F : (Nat → Nat) → ℚ} (h0 : ∀ ω, 0 ≤ F ω) : 0 ≤ Phi N seen sec F := by
  rw [← Ex_const hN sec 0]; refine Ex_mono _ fun ω => ?_; split; exact h0 ω; exact le_rfl
theorem Phi_avg (hN : 0 < N) {seen sec} (F : Nat → (Nat → Nat) → ℚ) :
    Phi N seen sec (fun ω => avg N fun v => F v ω) = avg N fun v => Phi N seen sec (F v) := by
  unfold Phi; rw [← Ex_avg]; congr 1; funext ω
  split <;> simp [avg_const hN]

theorem reveal (hN : 0 < N) {seen : Finset Nat} {sec : List Nat} {next i : Nat} (hi : i ∈ sec)
    (hq : seen.card ≤ Q) (hz : next ≤ Z) (I : Nat → ℚ) (hI : ∀ v, I v ≤ 1)
    (F : (Nat → Nat) → ℚ) (hF : ∀ ω, 0 ≤ F ω)
    (h : ∀ v ∉ seen, I v ≤ Phi N (insert v seen) (sec.erase i) (fun ω => F (update ω i v))
      + cst N Q Z next (sec.erase i).length) :
    avg N I ≤ Phi N seen sec F + cst N Q Z next sec.length := by
  classical
  have hl : sec.length = (sec.erase i).length + 1 := by
    rw [List.length_erase_of_mem hi]; have := List.length_pos_of_mem hi; omega
  have hc : 0 ≤ cst N Q Z next (sec.erase i).length := by
    unfold cst; positivity
  have e1 : cst N Q Z next sec.length = cst N Q Z next (sec.erase i).length + Q / N := by
    unfold cst; rw [show Z + sec.length - next = (Z + (sec.erase i).length - next) + 1 by omega]; push_cast; ring
  have e2 : avg N (fun v => if v ∈ seen then (1:ℚ) else 0) ≤ Q / N :=
    (avg_mem seen).trans (div_le_div_of_nonneg_right (by exact_mod_cast hq) (by positivity))
  unfold Phi
  rw [Ex_front sec i hi, e1, ← avg_const hN (cst N Q Z next (sec.erase i).length), ← add_assoc, ← avg_add]
  refine le_trans ?_ (add_le_add le_rfl e2)
  rw [← avg_add]
  refine avg_mono fun v _ => ?_
  by_cases hv : v ∈ seen
  · have : 0 ≤ Ex N (sec.erase i) fun ω => if Good seen sec (update ω i v) then F (update ω i v) else 0 := by
      refine le_trans (Ex_const hN (sec.erase i) 0).ge (Ex_mono _ fun ω => ?_); split; exact hF _; exact le_rfl
    simp only [hv, ite_true]; linarith [hI v]
  · simp only [hv, ite_false, add_zero]
    refine (h v hv).trans (add_le_add (Ex_mono _ fun ω => ?_) le_rfl)
    by_cases g : Good (insert v seen) (sec.erase i) ω
    · have m : ∀ j ∈ sec, j ≠ i → j ∈ sec.erase i := fun j hj hn => (List.mem_erase_of_ne hn).2 hj
      have : Good seen sec (update ω i v) := by
        constructor
        · intro j hj
          by_cases e : j = i
          · subst e; simpa using hv
          · have := g.1 j (m j hj e); simp [update_of_ne e]; simp at this; exact this.2
        · intro j hj l hl2
          by_cases e : j = i <;> by_cases e' : l = i
          · simp [e, e']
          · subst e; have := g.1 l (m l hl2 e'); simp [update_of_ne e'] at this ⊢
            exact fun h => absurd h.symm this.1
          · subst e'; have := g.1 j (m j hj e); simp [update_of_ne e] at this ⊢
            exact fun h => absurd h this.1
          · simpa [update_of_ne e, update_of_ne e'] using g.2 j (m j hj e) l (m l hl2 e')
      simp [g, this]
    · simp only [g, ite_false]; split; exact hF _; exact le_rfl

theorem final (hN : 0 < N) {next : Nat} (hz : next ≤ Z) (sec : List Nat) : ∀ seen : Finset Nat, sec.Nodup →
    seen.card + sec.length ≤ Q → 1 ≤ Phi N seen sec (fun _ => 1) + cst N Q Z next sec.length := by
  induction sec with
  | nil =>
    intro seen _ _
    simp [Phi, Ex, Good, cst]; positivity
  | cons i s ih =>
    intro seen nd hq
    rw [← avg_const hN 1]
    have := reveal (Q := Q) (Z := Z) hN (seen := seen) (List.mem_cons_self (a := i) (l := s)) (by omega) hz
      (fun _ => 1) (fun _ => le_rfl) (fun _ => 1) (fun _ => zero_le_one) (fun v hv => by
        simp only [List.erase_cons_head]
        refine ih _ (List.nodup_cons.1 nd).2 ?_
        rw [Finset.card_insert_of_notMem hv]; simp at hq; omega)
    simpa [avg_const hN] using this

def inst (ω : Nat → Nat) : Ref → Nat | .w n => n | .s i => ω i
def tb (ω : Nat → Nat) (base : Table τ) : List (K τ Ref × Ref) → Table τ
  | [] => base
  | e :: l => update (tb ω base l) (e.1.map (inst ω)) (some (inst ω e.2))
def simT (prog G : Table τ) : Table τ := fun c => (prog c).or (G c)

theorem tb_not {ω} {base : Table τ} {c} : ∀ l : List (K τ Ref × Ref), (∀ e ∈ l, e.1.map (inst ω) ≠ c) → tb ω base l c = base c
  | [], _ => rfl
  | e :: l, h => by
    simp only [tb]; rw [update_of_ne (h e (by simp)).symm]; exact tb_not l fun e he => h e (by simp [he])
theorem tb_upd {ω} {base : Table τ} {c v} : ∀ l : List (K τ Ref × Ref), (∀ e ∈ l, e.1.map (inst ω) ≠ c) →
    tb ω (update base c v) l = update (tb ω base l) c v
  | [], _ => rfl
  | e :: l, h => by
    simp only [tb]; rw [tb_upd l fun e he => h e (by simp [he]), update_comm (h e (by simp))]
theorem tb_look {ω} {base : Table τ} {c r} : ∀ l : List (K τ Ref × Ref),
    (∀ e ∈ l, e.1.map (inst ω) = c.map (inst ω) → e.1 = c) → l.lookup c = some r →
    tb ω base l (c.map (inst ω)) = some (inst ω r)
  | [], _, h => by simp at h
  | (a, b) :: l, h, h' => by
    simp only [tb]
    by_cases e : c = a
    · subst e; simp at h'; simp [h']
    · rw [update_of_ne fun x => e (h (a, b) (by simp) x.symm).symm]
      have : (c == a) = false := by simpa using e
      simp only [List.lookup, this] at h'
      exact tb_look l (fun e he => h e (by simp [he])) h'
omit [DecidableEq τ] in
theorem K.map_congr {α β} {f g : α → β} (c : K τ α) (h : ∀ r ∈ c.args, f r = g r) : c.map f = c.map g := by
  cases c with
  | atom => rfl
  | call t a => simp only [K.map]; rw [List.map_congr_left (l := a) h]
omit [DecidableEq τ] in
theorem K.map_map {α β γ} (f : α → β) (g : β → γ) (c : K τ α) : (c.map f).map g = c.map (g ∘ f) := by
  cases c <;> simp [K.map]
omit [DecidableEq τ] in
theorem K.map_id' {α} (c : K τ α) : c.map (fun x => x) = c := by cases c <;> simp [K.map]
omit [DecidableEq τ] in
theorem K.args_map {α β} (f : α → β) (c : K τ α) : (c.map f).args = c.args.map f := by cases c <;> simp [K.map, K.args]
theorem list_inj {α β} {f : α → β} : ∀ (a b : List α), (∀ x ∈ a, ∀ y ∈ b, f x = f y → x = y) → a.map f = b.map f → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: a, y :: b, h, h' => by
    simp at h'; rw [h x (by simp) y (by simp) h'.1, list_inj a b (fun x hx y hy => h x (by simp [hx]) y (by simp [hy])) h'.2]
omit [DecidableEq τ] in
theorem K.map_inj {α β} {f : α → β} (c c' : K τ α) (h : ∀ x ∈ c.args, ∀ y ∈ c'.args, f x = f y → x = y)
    (e : c.map f = c'.map f) : c = c' := by
  cases c <;> cases c' <;> simp [K.map] at e ⊢
  · exact e
  · exact ⟨e.1, list_inj _ _ h e.2⟩
theorem tb_congr {ω ω'} {base : Table τ} (g : Ref → Ref) : ∀ l : List (K τ Ref × Ref),
    (∀ e ∈ l, (∀ r ∈ e.1.args, inst ω' r = inst ω (g r)) ∧ inst ω' e.2 = inst ω (g e.2)) →
    tb ω' base l = tb ω base (l.map fun e => (e.1.map g, g e.2))
  | [], _ => rfl
  | e :: l, h => by
    simp only [tb, List.map_cons]
    rw [tb_congr g l fun e he => h e (by simp [he]), K.map_map, (h e (by simp)).2, K.map_congr _ (h e (by simp)).1]
    rfl
theorem inst_put (ω i v r) : inst (update ω i v) r = inst ω (Ref.put i v r) := by
  cases r with
  | w n => simp [Ref.put, inst]
  | s j => by_cases e : j = i <;> simp [Ref.put, inst, e]
omit [DecidableEq τ] in
theorem plain_some {c : K τ Ref} {p} (h : c.plain = some p) : c = p.map .w ∧ ∃ t a, p = .call t a := by
  cases c with
  | atom => simp [K.plain] at h
  | call t a =>
    simp only [K.plain] at h
    split at h
    · rename_i h'
      cases h
      refine ⟨?_, _, _, rfl⟩
      simp only [K.map]; congr 1
      induction a with
      | nil => rfl
      | cons r a ih =>
        cases r with
        | s i => simpa [Ref.word] using h' (.s i) (by simp)
        | w n => simp [Ref.word]; simpa [Ref.word] using ih fun r hr => h' r (by simp [hr])
    · cases h
omit [DecidableEq τ] in
theorem plain_call (t : τ) (a : List Nat) : ((K.call t a).map Ref.w).plain = some (.call t a) := by
  simp [K.plain, K.map, Ref.word, List.filterMap_map, Function.comp_def]
omit [DecidableEq τ] in
theorem inst_w (ω) (p : K τ Nat) : (p.map .w).map (inst ω) = p := by
  rw [K.map_map]; exact K.map_id' p
omit [DecidableEq τ] in
theorem pick_none : ∀ l : List (K τ Ref × Ref), pick l = none → ∀ e ∈ l, e.1.plain = none
  | [], _ => by simp
  | e :: l, h => by
    simp only [pick] at h; split at h
    · cases h
    · rename_i h'; simp at h; intro x hx; rcases List.mem_cons.1 hx with rfl | hx; exact h'; exact pick_none l h x hx
omit [DecidableEq τ] in
theorem pick_some : ∀ (l : List (K τ Ref × Ref)) {p r l'}, pick l = some (p, r, l') →
    ∃ l1 l2 c, l = l1 ++ (c, r) :: l2 ∧ l' = l1 ++ l2 ∧ c.plain = some p
  | [], _, _, _, h => by simp [pick] at h
  | e :: l, p, r, l', h => by
    simp only [pick] at h; split at h
    · rename_i h'; cases h; exact ⟨[], l, e.1, rfl, rfl, h'⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨p, r, l'⟩, h, h2⟩ := h; cases h2
      obtain ⟨l1, l2, c, rfl, rfl, h3⟩ := pick_some l h
      exact ⟨e :: l1, l2, c, rfl, rfl, h3⟩
theorem tb_app {ω} {base : Table τ} (l2) : ∀ l1 : List (K τ Ref × Ref), tb ω base (l1 ++ l2) = tb ω (tb ω base l2) l1
  | [] => rfl
  | e :: l => by simp only [List.cons_append, tb, tb_app l2 l]
end Hide
