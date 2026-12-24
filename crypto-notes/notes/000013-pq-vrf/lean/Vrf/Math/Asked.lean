import Vrf.Qrom.Proof.Plant.Lucky
import Vrf.Core.Statement.System
import Common.Hops.Proof.Eval
/-! # Lucky answers for verifiers that draw nothing

The rule on lucky answers with `Hop.eval` and `Hop.asked`, counts of calls by `Law.Plain`, and a form of the rule that
sets aside a bad event on finitely many points. -/
noncomputable section
namespace Vrf.Asked
open Classical Common Function Vrf.Qrom Hop
open scoped ENNReal
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Counts -/
/-- The program draws nothing and makes at most `n` calls. -/
abbrev Plain (p : Prog Z V α) (n : ℕ) : Prop := Law.Plain all p n
theorem Plain.mono {p : Prog Z V α} {a b : ℕ} (h : Plain p a) (l : a ≤ b) : Plain p b := by
  induction p generalizing a b with
  | ret x => trivial
  | draw p k ih => exact h.elim
  | ask x k ih => exact ⟨rfl, h.2.1.trans_le l, fun r => ih r (h.2.2 r) (by omega)⟩
theorem Plain.noDraw {p : Prog Z V α} {a : ℕ} (h : Plain p a) : NoDraw p := by
  induction p generalizing a with
  | ret x => trivial
  | draw p k ih => exact h.elim
  | ask x k ih => exact fun r => ih r (h.2.2 r)
theorem Plain.calls {p : Prog Z V α} {a : ℕ} (h : Plain p a) (o : Z → Bool) : Law.Calls o p a := by
  have mono : ∀ {p : Prog Z V α} {a b : ℕ}, Law.Calls o p a → a ≤ b → Law.Calls o p b := fun {p} => by
    induction p with
    | ret x => exact fun _ _ => trivial
    | draw p k ih => exact fun h l x hx => ih x (h x hx) l
    | ask x k ih => exact fun h l => ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
  induction p generalizing a with
  | ret x => trivial
  | draw p k ih => exact h.elim
  | ask x k ih =>
    have := h.2.1; have := Bool.toNat_le (o x)
    exact ⟨by omega, fun r => mono (ih r (h.2.2 r)) (by omega)⟩
theorem plain_pure (a : α) (n : ℕ) : Plain (pure a : Prog Z V α) n := trivial
theorem plain_call (z : Z) : Plain (call z : Prog Z V _) 1 := ⟨rfl, one_pos, fun _ => trivial⟩
/-- The second part is counted on the results that the first part can give. -/
theorem Plain.bind_leaves {p : Prog Z V α} {f : α → Prog Z V β} {a b : ℕ} {T : α → Prop} (hp : Plain p a) (hT : Leaves T p)
    (hf : ∀ x, T x → Plain (f x) b) : Plain (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact (hf x hT).mono (by omega)
  | draw p k ih => exact hp.elim
  | ask x k ih =>
    have := hp.2.1
    exact ⟨rfl, by omega, fun r => (ih r (hp.2.2 r) (hT r)).mono (by omega)⟩
theorem leaves_true (p : Prog Z V α) : Leaves (fun _ => True) p := by
  induction p with
  | ret x => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ih
theorem Plain.bind {p : Prog Z V α} {f : α → Prog Z V β} {a b : ℕ} (hp : Plain p a) (hf : ∀ x, Plain (f x) b) :
    Plain (p >>= f) (a + b) := hp.bind_leaves (leaves_true p) fun x _ => hf x
theorem Plain.map {p : Prog Z V α} {a : ℕ} (f : α → β) (hp : Plain p a) : Plain (f <$> p) a :=
  hp.bind (b := 0) fun _ => trivial
theorem plain_each {n a : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Plain (f i) a) : Plain (each n f) (n * a) := by
  induction n with
  | zero => trivial
  | succ n ih => exact Plain.mono (a := a + (n * a + 0)) ((h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial) (by simp [add_mul, add_comm])
theorem Plain.via {p : Prog Z' V' α} {a : ℕ} (hp : Plain p a) {r : (z : Z') → Prog Z V (V' z)} (hr : ∀ z, Plain (r z) 1) :
    Plain (p.via r) a := by
  induction p generalizing a with
  | ret x => trivial
  | draw p k ih => exact hp.elim
  | ask x k ih =>
    have := hp.2.1
    exact ((hr x).bind fun v => ih v (hp.2.2 v)).mono (by omega)
theorem plain_anyOf {l : List α} {f : α → Prog Z V Prop} {a : ℕ} (h : ∀ x ∈ l, Plain (f x) a) :
    Plain (Core.anyOf l f) (l.length * a) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    exact Plain.mono (a := a + (l.length * a + 0))
      ((h x List.mem_cons_self).bind fun _ => (ih fun y hy => h y (List.mem_cons_of_mem _ hy)).bind fun _ => trivial)
      (by simp [add_mul, add_comm])

theorem Plain.both {p : Prog Z V α} {a : ℕ} (h : Plain p a) : NoDraw p ∧ Law.Calls all p a := ⟨h.noDraw, h.calls _⟩
theorem calls_bind {o : Z → Bool} {p : Prog Z V α} {f : α → Prog Z V β} {n : ℕ} (hp : Law.Calls o p 0)
    (hf : ∀ x, Law.Calls o (f x) n) : Law.Calls o (p >>= f) n := by
  induction p with
  | ret x => exact hf x
  | draw p k ih => exact fun x hx => ih x (hp x hx)
  | ask x k ih =>
    have e : (o x).toNat = 0 := Nat.le_zero.1 hp.1
    exact ⟨by omega, fun r => e ▸ ih r (by simpa using hp.2 r)⟩
theorem calls_each {o : Z → Bool} {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Law.Calls o (f i) 0) :
    Law.Calls o (each n f) 0 := by
  induction n with
  | zero => trivial
  | succ n ih => exact calls_bind (h 0) fun _ => calls_bind (ih fun i => h i.succ) fun _ => trivial

/-! ## Values and calls on a table -/
variable (g : Table V)
theorem mem_asked_each {n : ℕ} (f : Fin n → Prog Z V α) (z : Z) : z ∈ asked g (each n f) ↔ ∃ i, z ∈ asked g (f i) := by
  induction n with
  | zero => simp [each]
  | succ n ih => simp [each, ih, Fin.exists_fin_succ, or_comm]
omit g in
theorem anyOf_cons (x : α) (l : List α) (f : α → Prog Z V Prop) :
    Core.anyOf (x :: l) f = f x >>= fun u => Core.anyOf l f >>= fun w => pure (u ∨ w) := rfl
theorem eval_anyOf (l : List α) (f : α → Prog Z V Prop) : eval g (Core.anyOf l f) ↔ ∃ x ∈ l, eval g (f x) := by
  induction l with
  | nil => simp [Core.anyOf]
  | cons x l ih => simp [anyOf_cons, ih]
theorem mem_asked_anyOf (l : List α) (f : α → Prog Z V Prop) (z : Z) :
    z ∈ asked g (Core.anyOf l f) ↔ ∃ x ∈ l, z ∈ asked g (f x) := by
  induction l with
  | nil => simp [Core.anyOf]
  | cons x l ih => simp [anyOf_cons, ih, or_comm]
/-- On the table `g` the program calls no point of the set. -/
def Avoids (bad : Z → Prop) (p : Prog Z V α) : Prop := ∀ z ∈ asked g p, ¬ bad z
section
variable {bad : Z → Prop}
@[simp] theorem avoids_pure (a : α) : Avoids g bad (pure a : Prog Z V α) := by simp [Avoids]
@[simp] theorem avoids_call (z : Z) : Avoids g bad (call z) ↔ ¬ bad z := by simp [Avoids]
@[simp] theorem avoids_bind (p : Prog Z V α) (f : α → Prog Z V β) :
    Avoids g bad (p >>= f) ↔ Avoids g bad p ∧ Avoids g bad (f (eval g p)) := by
  simp [Avoids, or_imp, forall_and, and_comm]
@[simp] theorem avoids_map (f : α → β) (p : Prog Z V α) : Avoids g bad (f <$> p) ↔ Avoids g bad p := by simp [Avoids]
@[simp] theorem avoids_each {n : ℕ} (f : Fin n → Prog Z V α) : Avoids g bad (each n f) ↔ ∀ i, Avoids g bad (f i) := by
  simp only [Avoids, mem_asked_each, forall_exists_index]; exact forall_comm
theorem avoids_anyOf (l : List α) (f : α → Prog Z V Prop) : Avoids g bad (Core.anyOf l f) ↔ ∀ x ∈ l, Avoids g bad (f x) := by
  simp only [Avoids, mem_asked_anyOf, forall_exists_index, and_imp]
  exact ⟨fun h x hx z hz => h z x hx hz, fun h z x hx hz => h x hx z hz⟩
end
theorem mem_logged {p : Prog Z V α} (h : NoDraw p) {r} (hr : r ∈ (fixed g (logged p)).support) :
    r.1 = eval g p ∧ ∀ z, z ∈ r.2 ↔ z ∈ asked g p := by
  induction p generalizing r with
  | ret a => obtain rfl : r = (a, []) := by simpa [logged, fixed] using hr
             exact ⟨rfl, fun _ => Iff.rfl⟩
  | draw p k ih => exact h.elim
  | ask x k ih =>
    rw [logged, fixed, Qrom.fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨r', h', rfl⟩ := hr
    obtain ⟨a, b⟩ := ih _ (h _) h'
    exact ⟨a, fun z => by simp [asked, b, or_comm]⟩
theorem mem_fixed_leaves {T : α → Prop} {p : Prog Z V α} (h : Leaves T p) {y} (hy : y ∈ (fixed g p).support) : T y := by
  induction p with
  | ret a => obtain rfl : y = a := by simpa [fixed] using hy
             exact h
  | draw p k ih => obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hy; exact ih b (h b) hb
  | ask x k ih => exact ih _ (h _) hy

/-! ## The rule -/
variable {g}
/-- Distinct points of random oracles, drawn on a list that holds them, have independent answers. -/
theorem mean_drawOn (ν : (z : Z) → PMF (V z)) {l : List Z} {n : ℕ} (e : Fin n → Z) (he : Injective e) (hl : ∀ i, e i ∈ l)
    (c : ∀ i, V (e i) → β) (μ : PMF β) (hc : ∀ i, (ν (e i)).map (c i) = μ) (φ : (Fin n → β) → ℝ≥0∞) :
    mean (drawOn ν l) (fun g => φ fun i => c i (g (e i))) = mean (each n fun _ => μ) φ := by
  induction n with
  | zero => simp only [each, mean_pure', Subsingleton.elim _ (Fin.elim0 : Fin 0 → β), mean_const]
  | succ n ih =>
    rw [redraw ν (hl 0), mean_comm, each]
    simp only [mean_bind', mean_pure']
    rw [← hc 0, Common.mean_map, hc 0]
    refine congrArg _ (funext fun v => ?_)
    rw [← ih (fun i => e i.succ) (he.comp (Fin.succ_injective n)) (fun i => hl _) (fun i => c i.succ) (fun i => hc _)]
    refine congrArg _ (funext fun g => congrArg φ (funext fun i => ?_))
    cases i using Fin.cases with
    | zero => simp
    | succ i => rw [update_of_ne fun h => Fin.succ_ne_zero i (he h)]; rfl
/-- **Lucky answers, apart from a bad event** on the points `l₀`, which has chance `δ`. -/
theorem lucky_off (ν : (z : Z) → PMF (V z)) {lucky : Table V → Z → Prop} {p : Prog Z V α} {verify : α → Prog Z V Prop}
    {o j q d h n} {ε δ : ℝ} {T : α → Prop} (l₀ : List Z) (bad : Table V → Prop) (h0 : 0 ≤ ε) (h1 : 0 ≤ δ)
    (rare : Rare ν o lucky ε) (cp : Counted all o j q d h p) (hT : Leaves T p)
    (cv : ∀ y, T y → NoDraw (verify y) ∧ Law.Calls o (verify y) n)
    (few : ∀ l, (∀ z ∈ l₀, z ∈ l) → mean (drawOn ν l) (fun g => ind (bad g)) ≤ .ofReal δ)
    (sound : ∀ g y, eval g (verify y) → Avoids g (lucky g) (verify y) → bad g ∧ ∀ z ∈ l₀, z ∈ asked g (verify y)) :
    (Env.random ν).Pr (p >>= verify) ≤ Core.work (j * q) d (h + n) * ε + δ := by
  let v' (y : α) : Prog Z V Prop := if T y then verify y else pure False
  have pl (y) : NoDraw (v' y) ∧ Law.Calls o (v' y) n := by
    simp only [v']; split_ifs with c
    exacts [cv y c, ⟨trivial, trivial⟩]
  have same : p >>= verify = p >>= v' := by
    clear cp
    induction p with
    | ret a => exact (if_pos hT).symm
    | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b (hT b))
    | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (hT b))
  have w0 : 0 ≤ Core.work (j * q) d (h + n) * ε := mul_nonneg (sq_nonneg _) h0
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg w0 h1) ?_
  rw [same, ← mean_ind_true, map_bind_logged, law_map, Common.mean_map, ENNReal.ofReal_add w0 h1]
  refine random_le ν _ _ Prod.snd fun l => le_trans (Common.mean_mono _ (g' := fun g => _ + ind (bad g ∧ ∀ z ∈ l₀, z ∈ l))
    fun g hg => ?_) ((mean_add ..).le.trans (add_le_add
      (lucky_on h0 rare id id injective_id (fun g z v => ⟨v, rfl⟩) (fun _ => id) cp (fun y => (pl y).2) l) ?_))
  · rw [bind_eq, fixed_bind', Common.mean_bind, ← mean_add_const]
    refine Common.mean_mono _ fun y hy => ?_
    rw [← mean_add_const]
    refine Common.mean_mono _ fun r hr => ?_
    rw [← ind_and]
    refine (ind_mono fun u => ?_).trans (ind_or_le _ _)
    obtain ⟨a, b⟩ := mem_logged g (pl y).1 hr
    have t : T y := by_contra fun c => by simpa [v', c, a] using u.1
    simp only [v', if_pos t] at a b
    by_cases av : Avoids g (lucky g) (verify y)
    · have s := sound g y (a ▸ u.1) av
      exact .inr ⟨s.1, fun z hz => u.2 z ((b z).2 (s.2 z hz))⟩
    · obtain ⟨z, hz, lz⟩ : ∃ z ∈ asked g (verify y), lucky g z := by simpa [Avoids] using av
      exact .inl ⟨z, u.2 z ((b z).2 hz), (b z).2 hz, lz⟩
  · by_cases c : ∀ z ∈ l₀, z ∈ l
    · exact (mean_ind_mono _ fun _ _ => And.left).trans (few l c)
    · simp [ind_neg fun u : _ ∧ _ => c u.2]
/-- **Lucky answers,** for a verifier that draws nothing. -/
theorem lucky_eval (ν : (z : Z) → PMF (V z)) {lucky : Table V → Z → Prop} {p : Prog Z V α} {verify : α → Prog Z V Prop}
    {o j q d h n} {ε : ℝ} {T : α → Prop} (h0 : 0 ≤ ε) (rare : Rare ν o lucky ε) (cp : Counted all o j q d h p)
    (hT : Leaves T p) (cv : ∀ y, T y → NoDraw (verify y) ∧ Law.Calls o (verify y) n)
    (sound : ∀ g y, eval g (verify y) → ¬ Avoids g (lucky g) (verify y)) :
    (Env.random ν).Pr (p >>= verify) ≤ Core.work (j * q) d (h + n) * ε := by
  simpa using lucky_off ν (δ := 0) [] (fun _ => False) h0 le_rfl rare cp hT cv (by simp) fun g y e a => (sound g y e a).elim
end Vrf.Asked
