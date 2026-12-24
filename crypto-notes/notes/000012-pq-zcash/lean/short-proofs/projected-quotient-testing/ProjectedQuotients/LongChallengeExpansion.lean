import ProjectedQuotients.LongChallengeDefinitions
import ProjectedQuotients.CompiledKnowledge
/-! Long challenges expanded by further queries. -/
open Finset Function
open scoped Classical NNReal
namespace ProjQuotientTest
section
open PolyMultLevels
variable {Tr Str Col Lab Ctr Pos Inp : Type} [Fintype Lab] [Fintype Ctr] [Fintype Inp] [Inhabited Col] {ε : ℝ}
  {path : Pos → List Bool} {G : (Pos → Col) → Tr → Prop} {start : Node Tr Str (Lab × (Ctr → Lab))}
  {tag : Inp → Query Col Lab Str}

lemma Pr_swap {A Ω : Type} [Fintype A] [Fintype Ω] (E : Ω → Prop) (f : Ω → A) (σ : A × Ω → A × Ω)
    (h : Injective σ) : Pr E ≤ Pr fun c => E (σ c).2 := by
  rcases isEmpty_or_nonempty A with hA | hA
  · exact (Pr_false fun H => isEmptyElim (f H)).trans_le (Pr_nonneg _)
  refine le_of_eq (Eq.trans ?_ (Pr_equiv (Equiv.ofBijective σ (Finite.injective_iff_bijective.1 h))
    fun c => E c.2).symm)
  have : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Pr_prod]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ this]

def glue : (Inp → Lab) × (Lab → Ctr → Lab) ≃ (Inp ⊕ Lab × Ctr → Lab) where
  toFun w := Sum.elim w.1 fun p => w.2 p.1 p.2
  invFun H := (fun x => H (.inl x), fun l c => H (.inr (l, c)))
  left_inv _ := rfl
  right_inv H := funext fun y => by cases y <;> rfl

lemma upd1 {Ext : Type} [Fintype Ext] (E : (Inp → Lab) × (Lab → Ext) → Prop) (x : Inp) : Pr E ≤
    Pr fun c : (Lab × Ext) × (Inp → Lab) × (Lab → Ext) => E (update c.2.1 x c.1.1, update c.2.2 c.1.1 c.1.2) :=
  Pr_swap E (fun w => (w.1 x, w.2 (w.1 x))) (fun c => ((c.2.1 x, c.2.2 c.1.1),
    (update c.2.1 x c.1.1, update c.2.2 c.1.1 c.1.2))) (LeftInverse.injective (g := fun c =>
      ((c.2.1 x, c.2.2 (c.2.1 x)), (update c.2.1 x c.1.1, update c.2.2 (c.2.1 x) c.1.2))) fun c => by simp)
lemma upd2 {Ext : Type} [Fintype Ext] (E : (Inp → Lab) × (Lab → Ext) → Prop) (l : Lab) : Pr E ≤
    Pr fun c : Ext × (Inp → Lab) × (Lab → Ext) => E (c.2.1, update c.2.2 l c.1) :=
  Pr_swap E (fun w => w.2 l) (fun c => (c.2.2 l, (c.2.1, update c.2.2 l c.1))) (Involutive.injective fun c => by simp)

lemma run_safeX (hε : 0 ≤ ε) (hg : start.1.Ground ε start.2) (hG : ∀ U, start.1.RBR (G U))
    (adv : Prog (Inp ⊕ Lab × Ctr) Lab) : ∀ (n m : ℕ) (log : Log Col Lab (Ctr → Lab) Str) (seen : List Lab)
      (fix : (Inp → Lab) × (Lab → Ctr → Lab) → (Inp → Lab) × (Lab → Ctr → Lab)), adv.Bound n →
      log.length + seen.length ≤ m → Safe start path G log →
      (∀ x, (∀ w, (fix w).1 x = w.1 x) ∨ ∃ a, (tag x, a) ∈ log ∧ ∀ w, (fix w).1 x = a.1 ∧ (fix w).2 a.1 = a.2) →
      (∀ l, (∀ w, (fix w).2 l = w.2 l) ∨ ∃ e, (l ∈ seen ∨ ∃ q, (q, l, e) ∈ log) ∧ ∀ w, (fix w).2 l = e) →
      Pr (fun w => ¬ Safe start path G (runX tag (glue (fix w)) adv log)) ≤
        n * ε + (n * m + n ^ 2 / 2) * (3 / Fintype.card Lab) := by
  have hu : (0 : ℝ) ≤ 3 / Fintype.card Lab := by positivity
  induction adv with
  | stop => exact fun n m log _ fix _ _ h _ _ => (Pr_false fun _ => not_not.2 h).trans_le (by positivity)
  | ask y next ih =>
    rintro (_ | n) m log seen fix hb hm h hf hl
    · exact hb.elim
    have h0 : (0 : ℝ) ≤ m * (3 / Fintype.card Lab) := by positivity
    have step : n * ε + (n * (m + 1 : ℕ) + n ^ 2 / 2) * (3 / Fintype.card Lab) + (ε + m * (3 / Fintype.card Lab)) ≤
        (n + 1 : ℕ) * ε + ((n + 1 : ℕ) * m + (n + 1 : ℕ) ^ 2 / 2) * (3 / Fintype.card Lab) := by
      push_cast; nlinarith
    rcases y with x | ⟨l, c⟩
    · have run : ∀ w a, (fix w).1 x = a.1 → (fix w).2 a.1 = a.2 → runX tag (glue (fix w)) (.ask (.inl x) next) log =
          runX tag (glue (fix w)) (next a.1) ((tag x, a) :: log) := fun w a e1 e2 => by
        show runX tag _ (next ((fix w).1 x)) ((tag x, (fix w).1 x, (fix w).2 ((fix w).1 x)) :: log) = _
        rw [e1, e2]
      rcases hf x with hx | ⟨a, ha, hx⟩
      · refine (upd1 _ x).trans
          ((Pr_prod_le (Bad := fun a => ¬ Safe start path G ((tag x, a) :: log) ∨ a.1 ∈ seen)
          (q := n * ε + (n * (m + 1 : ℕ) + n ^ 2 / 2) * (3 / Fintype.card Lab)) zero_le_one (by positivity)
          (fun _ _ => Pr_le_one _) fun a ha => ?_).trans ?_)
        · rw [not_or, not_not] at ha
          have e1 : ∀ w : (Inp → Lab) × (Lab → Ctr → Lab), (fix (update w.1 x a.1, update w.2 a.1 a.2)).1 x = a.1 :=
            fun w => by simp [hx]
          have e2 : ∀ w : (Inp → Lab) × (Lab → Ctr → Lab), (fix (update w.1 x a.1, update w.2 a.1 a.2)).2 a.1 = a.2 :=
            fun w => by
              rcases hl a.1 with k | ⟨e, k | ⟨q, k⟩, k'⟩
              · simp [k]
              · exact (ha.2 k).elim
              · rw [k']
                exact congrArg (·.2.2) (ha.1.1 _ (List.mem_cons_of_mem _ k) _ List.mem_cons_self rfl)
          simp only [fun w => run _ a (e1 w) (e2 w)]
          refine ih a.1 n _ _ seen (fun w => fix (update w.1 x a.1, update w.2 a.1 a.2)) (hb a.1)
            (by rw [List.length_cons]; omega) ha.1 (fun y => ?_) fun l => ?_
          · rcases hf y with hy | ⟨b, hb, hy⟩
            · by_cases e : y = x
              · exact Or.inr ⟨a, e ▸ List.mem_cons_self, fun w => ⟨e ▸ e1 w, e2 w⟩⟩
              · exact Or.inl fun H => by simp [hy, e]
            · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, fun H => hy _⟩
          · rcases hl l with hy | ⟨b, hb, hy⟩
            · by_cases e : l = a.1
              · exact Or.inr ⟨a.2, .inr ⟨tag x, by rw [e]; exact List.mem_cons_self⟩, fun w => e ▸ e2 w⟩
              · exact Or.inl fun H => by simp [hy, e]
            · exact Or.inr ⟨b, hb.imp_right fun ⟨q, k⟩ => ⟨q, List.mem_cons_of_mem _ k⟩, fun H => hy _⟩
        · have k1 := h.fresh hε hg hG (tag x)
          have k2 : Pr (fun a : Lab × (Ctr → Lab) => a.1 ∈ seen) ≤ seen.length * (3 / Fintype.card Lab) := by
            refine (Pr_fst fun l => l ∈ seen).trans ?_
            rw [mul_div_assoc', mul_comm]
            exact_mod_cast Pr_le_of_card (n := 3 * seen.length) ((card_le_card fun l hl => by
              simpa using hl).trans ((List.toFinset_card_le seen).trans (by omega)))
          have k3 := Pr_or_le (fun a => ¬ Safe start path G ((tag x, a) :: log)) fun a => a.1 ∈ seen
          have k4 := mul_le_mul_of_nonneg_right (show (log.length + seen.length : ℝ) ≤ m by exact_mod_cast hm) hu
          linarith
      · simp only [fun w => run w a (hx w).1 (hx w).2]
        exact (ih a.1 n (m + 1) _ seen fix (hb a.1) (by rw [List.length_cons]; omega) (h.again ha)
          (fun y => (hf y).imp_right fun ⟨b, hb, hy⟩ => ⟨b, List.mem_cons_of_mem _ hb, hy⟩)
          fun l => (hl l).imp_right fun ⟨b, hb, hy⟩ =>
            ⟨b, hb.imp_right fun ⟨q, k⟩ => ⟨q, List.mem_cons_of_mem _ k⟩, hy⟩).trans (by linarith)
    · have run : ∀ w e, (fix w).2 l = e → runX tag (glue (fix w)) (.ask (.inr (l, c)) next) log =
          runX tag (glue (fix w)) (next (e c)) log := fun w a e1 => e1 ▸ rfl
      rcases hl l with hx | ⟨a, ha, hx⟩
      · refine (upd2 _ l).trans ((Pr_prod_le'
          (q := n * ε + (n * (m + 1 : ℕ) + n ^ 2 / 2) * (3 / Fintype.card Lab)) (by positivity)
          fun a => ?_).trans (by linarith))
        have e2 : ∀ w : (Inp → Lab) × (Lab → Ctr → Lab), (fix (w.1, update w.2 l a)).2 l = a := fun w => by simp [hx]
        simp only [fun w => run _ a (e2 w)]
        refine ih (a c) n _ _ (l :: seen) (fun w => fix (w.1, update w.2 l a)) (hb _)
          (by rw [List.length_cons]; omega) h (fun y => (hf y).imp (fun k w => k _) fun ⟨b, hb, hy⟩ =>
            ⟨b, hb, fun w => hy _⟩) fun l' => ?_
        rcases hl l' with hy | ⟨b, hb, hy⟩
        · by_cases e : l' = l
          · exact Or.inr ⟨a, .inl (e ▸ List.mem_cons_self), fun w => e ▸ e2 w⟩
          · exact Or.inl fun H => by simp [hy, e]
        · exact Or.inr ⟨b, hb.imp_left (List.mem_cons_of_mem _), fun H => hy _⟩
      · simp only [fun w => run w a (hx w)]
        exact (ih (a c) n (m + 1) _ seen fix (hb _) (by omega) h hf hl).trans (by linarith)

theorem oracle_knowledgeX {reads : Tr → Set Pos} {acc : Tr → (Pos → Col) → Prop}
    {good : (Pos → Col) → Tr → Prop} (hε : 0 ≤ ε) (hg : start.1.Ground ε start.2)
    (loc : ∀ tr U U', (∀ x ∈ reads tr, U x = U' x) → acc tr U → acc tr U')
    (h : ∀ U, start.1.RBR fun tr => acc tr U → good U tr) {n : ℕ} {adv : Prog (Inp ⊕ Lab × Ctr) Lab}
    (hb : adv.Bound n) :
    Pr (fun H : Inp ⊕ Lab × Ctr → Lab => ∃ root tr, Accepts (runX tag H adv []) start path reads acc root tr ∧
      ¬ good (descent (runX tag H adv []) path root) tr) ≤ n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) := by
  have := run_safeX (path := path) (tag := tag) hε hg h adv n 0 [] [] id hb le_rfl ⟨by simp [Distinct],
    fun _ _ _ _ hc => by simpa [targets] using chain_root hc⟩ (fun _ => Or.inl fun _ => rfl)
    fun _ => Or.inl fun _ => rfl
  rw [← Pr_equiv glue]
  refine le_trans ?_ (this.trans_eq (by simp; ring))
  apply Pr_mono
  rintro H ⟨root, tr, ⟨⟨i, l, h1⟩, cols, h2, h3⟩, hn⟩ ⟨hu, hc⟩
  refine hn (hc _ _ _ _ h1 (loc tr _ _ (fun x hx => ?_) h3))
  have : ∃ c, Path (runX tag (glue H) adv []) 0 root (path x) c := ⟨_, h2 x hx⟩
  rw [id, descent, dite_eq_left this]
  exact path_unique hu (h2 x hx) this.choose_spec rfl
end

open Polynomial Module
open PolyMultLevels (Pr Proto Query Prog Accepts descent)
variable {B W Ω Out St Wit Qs : Type} [Field B] [Fintype B] [Fintype W] [Fintype Ω] [Fintype Qs] {Dom : Finset B}
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)]
  {R' : Out → Type} [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)] [∀ o, Module B[X] (R' o)]
  [∀ o, IsScalarTower B B[X] (R' o)] [∀ o, Finite (R' o)]
  {d s As : ℕ} {O : Finset W} {ψ : ∀ o, W → R o} {E : Ends W R'} {π : ∀ o, R o → St → Proto Out}
  {ε₁ εγ εq : ℝ≥0} {Rd : Vec B W → Option Wit} {Rel : St → Wit → Prop} {pts : Qs → Set Dom}

theorem compiled_knowledge_oracleX {Lab Ctr Str Inp : Type} [Fintype Lab] [Fintype Ctr] [Fintype Inp] [Inhabited B]
    (h : ((commit d s O (fun _ : Dom → W → B => Subtype.val) id ψ E π ε₁ εγ).bind
      (points As Rd εq pts)).Knowledge Rel) {ε : ℝ}
    (fmt : (clear B d s O R' π ε₁ εγ εq Qs).Format Str (Lab × (Ctr → Lab))) (hε : Proto.Ground ε _ fmt)
    (path : Dom → List Bool) (tag : Inp → Query (W → B) Lab Str) {n : ℕ} {adv : Prog (Inp ⊕ Lab × Ctr) Lab}
    (hn : adv.Bound n) :
    Pr (fun H : Inp ⊕ Lab × Ctr → Lab =>
      let log := runX tag H adv []
      ∃ root tr, Accepts log ⟨_, fmt⟩ path (fun tr => pts tr.q)
          (fun tr U => (state Subtype.val U ψ E tr.v tr.st tr.γ tr.g).accepts univ (pts tr.q)) root tr ∧
        ¬ ∃ w ∈ (state Subtype.val (descent log path root) ψ E tr.v tr.st tr.γ tr.g).extract As Rd,
          Rel tr.st w) ≤ n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) := by
  refine oracle_knowledgeX (start := ⟨_, fmt⟩) (good := fun U tr =>
    ∃ w ∈ (state Subtype.val U ψ E tr.v tr.st tr.γ tr.g).extract As Rd, Rel tr.st w) ?_ hε ?_ ?_ hn
  · obtain ⟨⟨γ, h, -⟩, -⟩ := hε
    exact le_trans (by positivity) h
  · refine fun tr U U' e ha => ⟨ha.1, fun a hx => ?_⟩
    obtain ⟨c, c1, c2, c3⟩ := ha.2 a hx
    obtain rfl : c = a := Subtype.ext c3
    have c4 := (mem_filter.1 c2).2
    refine ⟨c, c1, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    simpa only [Agrees, word, e c hx] using c4
  · intro U
    obtain ⟨bad, b1, b2⟩ := h U
    refine ⟨bad, b1, fun o ho m => (Proto.rbr_bind _ _).2 ?_⟩
    have := (Proto.rbr_bind (π o m.1 m.2) _).1 ((Proto.rbr_bind _ _).1 (b2 o ho m))
    exact this
end ProjQuotientTest
