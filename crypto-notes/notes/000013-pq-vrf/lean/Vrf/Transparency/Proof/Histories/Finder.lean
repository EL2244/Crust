import Vrf.Transparency.Statement.Finder
import Vrf.Nizk.Proof.Counts
import Vrf.Core.Statement.Work
/-! # The finder, and rare answers of an oracle -/
noncomputable section
namespace Vrf.Transparency.Game
open Classical Common Vrf.Nizk ENNReal
section General
variable {Q α β σ : Type} {R : Q → Type}
theorem calls_bind_leaves {o : Q → Bool} {A : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {n m : ℕ} (h : Law.Calls o p n)
    (l : Leaves A p) (h' : ∀ a, A a → Law.Calls o (f a) m) : Law.Calls o (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact Law.calls_mono (h' a l) (Nat.le_add_left ..)
  | draw q k ih => exact fun b hb => ih b (h b hb) (l b)
  | ask x k ih =>
    exact ⟨h.1.trans (Nat.le_add_right ..), fun r => Law.calls_mono (ih r (h.2 r) (l r)) (by have := h.1; omega)⟩
/-- On each path with no bad answer the result misses `A`. -/
def Needs (bad : (x : Q) → R x → Prop) (A : α → Prop) : Prog Q R α → Prop
  | .ret a => ¬ A a
  | .draw _ k => ∀ b, Needs bad A (k b)
  | .ask x k => ∀ r, ¬ bad x r → Needs bad A (k r)
variable {bad : (x : Q) → R x → Prop}
theorem Needs.bind {A : α → Prop} {B : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Needs bad A p)
    (h' : ∀ a, ¬ A a → Needs bad B (f a)) : Needs bad B (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r n => ih r (h r n)
theorem Needs.false (p : Prog Q R α) : Needs bad (fun _ => False) p := by
  induction p with
  | ret a => exact id
  | draw q k ih => exact ih
  | ask x k ih => exact fun r _ => ih r
theorem Needs.each : ∀ (n : ℕ) (A : Fin n → α → Prop) (f : Fin n → Prog Q R α),
    (∀ i, Needs bad (A i) (f i)) → Needs bad (fun v => ∃ i, A i (v i)) (each n f)
  | 0, _, _, _ => fun ⟨i, _⟩ => i.elim0
  | n + 1, A', f, h => (h 0).bind fun a ha => (Needs.each n (fun i => A' i.succ) _ fun i => h i.succ).bind fun v hv ⟨i, hi⟩ => by
      induction i using Fin.cases with
      | zero => exact ha hi
      | succ i => exact hv ⟨i, hi⟩
theorem mean_needs {h : (x : Q) → σ → PMF (R x × σ)} {Bad : σ → Prop} {o : Q → Bool} {ε : ℝ≥0∞}
    (h1 : ∀ x s, ¬ Bad s → mean (h x s) (fun r => ind (Bad r.2)) ≤ (o x).toNat * ε)
    (h2 : ∀ x s, ∀ r ∈ (h x s).support, bad x r.1 → Bad r.2) {A : α → Prop} {p : Prog Q R α} (c : Needs bad A p) {n : ℕ}
    (k : Law.Calls o p n) (s : σ) : mean (lawWith h p s) (fun r => ind (A r.1)) ≤ ind (Bad s) + n * ε := by
  induction p generalizing n s with
  | ret a => simp [lawWith, ind_neg c]
  | draw q f ih => rw [lawWith, mean_bind]; exact mean_le _ fun b hb => ih b (c b) (k b hb) s
  | ask x f ih =>
    by_cases b : Bad s
    · rw [ind_pos b]; exact (mean_ind_le_one _ _).trans le_self_add
    rw [lawWith, mean_bind, ind_neg b, zero_add]
    refine (mean_mono _ (g' := fun r => ind (Bad r.2) + (n - (o x).toNat : ℕ) * ε) fun r hr => ?_).trans ?_
    · by_cases q : bad x r.1
      · rw [ind_pos (h2 x s r hr q)]; exact (mean_ind_le_one _ _).trans le_self_add
      · exact ih r.1 (c r.1 q) (k.2 r.1) r.2
    · rw [mean_add_const]
      refine (add_le_add (h1 x s b) le_rfl).trans_eq ?_
      rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' k.1]
end General

variable {G S W Z P K α β Br : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} {Γ : System rel V P K}
theorem witnesses {l : List (S × P)} {r : List (Bool × Option W)} (h : List.Forall₂ (fun x => Γ.Good [] x.1) l r)
    (ok : ∀ v ∈ r.map Prod.fst, v = true) :
    ∃ w : List {x : S × W // rel x.1 x.2}, w.map (·.1.1) = l.map (·.1) ∧ w.map (·.1.2) = r.filterMap (·.2) := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons a b _ _ g _ ih =>
    obtain ⟨w, e1, e2⟩ := ih fun v m => ok v (List.mem_cons_of_mem _ m)
    obtain ⟨x, hx, r⟩ := System.good_nil.1 g (ok _ (List.mem_cons_self ..))
    exact ⟨⟨(a.1, x), r⟩ :: w, by simp [e1], by simp [e2, Option.mem_def.1 hx]⟩
theorem wins_le (E : Env (G ⊕ Z) (Two RG V)) (h0 : ∀ z, Γ.set Γ.start z = none) (B : World RG V α) (l : α → List (S × P))
    {win Bad : α → Prop} {sus : α → List W → List Br} {holds : Br → Prop}
    (h : ∀ a (w : List {x : S × W // rel x.1 x.2}), w.map (·.1.1) = (l a).map (·.1) → win a → ¬ Bad a →
      ∃ b ∈ sus a (w.map (·.1.2)), holds b) :
    wins Γ E B l win ≤ Γ.simExt E (extractor B l) + E.Pr (Bad <$> B) + E.Pr ((·.isSome) <$> finder Γ B l sus holds) := by
  have e : wins Γ E B l win = E.Pr ((fun r => (∀ v ∈ r.2, v = true) ∧ win r.1) <$> (B >>= fun a => (a, ·) <$> Γ.verdicts (l a))) := by
    simp [wins]
  have e2 : E.Pr (Bad <$> B) = E.Pr ((fun r => Bad r.1.1) <$> Γ.ideal true (extractor B l)) := by
    have := congrArg (fun p => E.Pr ((fun r => Bad r.1) <$> p)) (System.ideal_plain_checks true h0 B l)
    simp only [Functor.map_map] at this
    rw [extractor, this, Env.pr_eq_mean, Env.pr_eq_mean]
    simp [mean_lawWith_seq, mean_lawWith_map]
  rw [e, e2, add_assoc]
  refine (System.extract_list E h0 B l _).trans (add_le_add le_rfl ?_)
  rw [finder, Functor.map_map]
  refine E.pr_le_add_of_imp _ fun r _ ⟨⟨ok, wn⟩, g⟩ => (Classical.em _).imp id fun nb => ?_
  obtain ⟨w, e1, e2⟩ := witnesses g ok
  obtain ⟨b, m, hb⟩ := h _ w e1 wn nb
  exact List.find?_isSome.2 ⟨b, e2 ▸ m, by simpa using hb⟩
theorem wins_le' (E : Env (G ⊕ Z) (Two RG V)) (h0 : ∀ z, Γ.set Γ.start z = none) (B : World RG V α) (l : α → List (S × P))
    {win : α → Prop} {sus : α → List W → List Br} {holds : Br → Prop}
    (h : ∀ a (w : List {x : S × W // rel x.1 x.2}), w.map (·.1.1) = (l a).map (·.1) → win a →
      ∃ b ∈ sus a (w.map (·.1.2)), holds b) :
    wins Γ E B l win ≤ Γ.simExt E (extractor B l) + E.Pr ((·.isSome) <$> finder Γ B l sus holds) := by
  have := wins_le E h0 B l (Bad := fun _ => False) fun a w e wn _ => h a w e wn
  rwa [pr_zero E (p := _ <$> B) (Hop.leaves_map _ fun _ => id), add_zero] at this
/-- The answers of the middle oracle that `b` marks. -/
def marked {X Y : Type} (b : X → Y → Prop) : (x : (G ⊕ X) ⊕ Z) → Two (Two RG fun _ => Y) V x → Prop
  | .inl (.inr x), v => b x v
  | _, _ => False
theorem rare {X Y : Type} (E : Env G RG) (μ : PMF Y) (ν : (z : Z) → PMF (V z)) {b : X → Y → Prop} {ε : ℝ} (h0 : 0 ≤ ε)
    (hb : ∀ x, mean μ (fun v => ind (b x v)) ≤ .ofReal ε) {A : α → Prop} {p : World (Two RG fun _ : X => Y) V α}
    (c : Needs (marked b) A p) {q : ℕ} {o : (G ⊕ X) ⊕ Z → Bool} (ho : ∀ x, o (.inl (.inr x)) = true) (k : Law.Calls o p q) :
    (rom (Core.beside E (.random fun _ => μ)) ν).Pr (A <$> p) ≤ q * ε := by
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [Env.law_true]
  refine mean_le _ fun s hs' => ?_
  rw [mean_lawWith_map]
  refine (mean_needs (h := (rom (Core.beside E (.random fun _ => μ)) ν).answer) (Bad := fun u => ∃ x v, u.1.2 x = some v ∧ b x v)
    (ε := .ofReal ε) ?_ ?_ c k s).trans ?_
  · rintro ((g | x) | z) u nb
    · simp [rom, Core.beside, ind_neg nb]
    · simp only [rom, Core.beside, Env.random, mean_map, ho, Bool.toNat_true, Nat.cast_one, one_mul]
      split
      · simp [ind_neg nb]
      · rw [mean_map]
        refine (mean_mono _ fun v _ => ind_mono fun ⟨y, w, e, r⟩ => ?_).trans (hb x)
        by_cases q : y = x
        · subst q; simp only [Function.update_self, Option.some.injEq] at e; exact e ▸ r
        · simp only [Function.update_of_ne q] at e; exact absurd ⟨y, w, e, r⟩ nb
    · simp [rom, ind_neg nb]
  · rintro ((g | x) | z) u r hr m
    · exact m.elim
    · simp only [rom, Core.beside, Env.random, PMF.support_map, Set.mem_image] at hr
      obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hr
      refine ⟨x, t.1, ?_, m⟩
      split at ht
      · rename_i e; simp only [PMF.support_pure, Set.mem_singleton_iff] at ht; subst ht; exact e
      · simp only [PMF.support_map, Set.mem_image] at ht; obtain ⟨v, -, rfl⟩ := ht; simp
    · exact m.elim
  · simp only [rom, Core.beside, Env.random, PMF.support_map, Set.mem_image, PMF.pure_map] at hs'
    obtain ⟨_, hs', rfl⟩ := hs'
    obtain ⟨_, _, hs'⟩ := (PMF.mem_support_bind_iff ..).1 hs'
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hs'
    rw [ind_neg (by simp), zero_add, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
theorem checks_guesses {o : Try G Z S P → Bool} (ho : ∀ s π, o (.check s π) = false) (l : List (S × P)) :
    Law.Calls o (checks l : Trier RG V S W P K _) 0 := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [checks_cons]; exact Hop.calls_add (n := 0) (m := 0) (Hop.calls_call _ (by simp [ho])) fun _ => Law.calls_map.2 ih
theorem costs {B : World RG V β} {B' : World RG V α} {size : β → ℕ} {l : α → List (S × P)} {sus : α → List W → List Br}
    {holds : Br → Prop} {n : ℕ} (h1 : ∀ q, Law.Calls Sum.isRight B q → Law.Calls Sum.isRight B' q)
    (h2 : ∀ p, Leaves (size · ≤ p) B → Leaves (fun a => (l a).length ≤ p) B')
    (h3 : ∀ o k, Law.Calls (Sum.elim o fun _ => false) B k → Law.Calls (Sum.elim o fun _ => false) B' (k + n)) :
    FinderCosts Γ B size 0 (extractor B' l : Trier RG V S W P K _) (finder Γ B' l sus holds) n := by
  intro q p hq hp
  have pl := Trier.Fits.plain (S := S) (W := W) (P := P) (K := K) (h1 q hq)
  have lv : Leaves (fun a => (l a).length ≤ p) (System.plain B' : Trier RG V S W P K α) := leaves_via (h2 p hp) _
  have f : (extractor B' l : Trier RG V S W P K _).Fits q 0 p :=
    ⟨Hop.calls_add (m := 0) pl.1 fun a => Law.calls_map.2 (Trier.Fits.checks _).1,
      Hop.calls_add (n := 0) (m := 0) pl.2.1 fun a => Law.calls_map.2 (Trier.Fits.checks _).2.1,
      by simpa [extractor] using calls_bind_leaves pl.2.2 lv fun a le =>
        (Law.calls_map (f := (a, ·))).2 (Law.calls_mono (Trier.Fits.checks (l a)).2.2 le)⟩
  exact ⟨f, Hop.calls_add (n := 0) (m := 0) (calls_via_zero (fun c => by cases c <;> exact Hop.calls_call _ le_rfl) _)
    fun a => Law.calls_map.2 (checks_guesses (fun _ _ => rfl) _), fun g np nv ns lw => Law.calls_map.2 (by simpa using lw.ideal_calls true f), fun o k hk =>
    Law.calls_map.2 (Γ.ideal_others true (Hop.calls_add (m := 0) (plain_others (h3 o k hk)) fun a => Law.calls_map.2 (checks_others _)))⟩
theorem costs_same {B : World RG V α} {l : α → List (S × P)} {sus : α → List W → List Br} {holds : Br → Prop} :
    FinderCosts Γ B (fun a => (l a).length) 0 (extractor B l : Trier RG V S W P K _) (finder Γ B l sus holds) 0 :=
  costs (fun _ => id) (fun _ => id) fun _ _ => id
end Vrf.Transparency.Game
