import MaskedHiding.SeededCoinDefs
import Reproof.UniversalKeys
/-! tools: resampling one entry, lazy tables, patterns, halting -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law Adv
variable {Pt Val Rq Rc Out I I' In D σ α β : Type}

theorem E_updS [Finite I] [Finite D] [Nonempty D] (i : I) (f : (I → D) → ℝ) :
    (unif (I → D)).E f = (unif D).E fun d => (unif (I → D)).E fun F => f (Function.update F i d) := by
  have := Fintype.ofFinite I
  rw [← pi_unif (A := fun _ : I => D), resample _ (fun j => j = i)]
  rw [← E_pi_coord (fun _ : I => unif D) i]
  refine E_congr _ fun x => E_congr _ fun y => congrArg f ?_
  funext j; by_cases c : j = i
  · subst c; simp
  · simp [c]

theorem E_inj [Finite I] [Finite I'] [Finite D] [Nonempty D] {ι : I → I'} (hι : Function.Injective ι)
    (f : (I → D) → ℝ) : ((unif (I' → D)).E fun F => f fun i => F (ι i)) = (unif (I → D)).E f := by
  let e : I ⊕ {j // j ∉ Set.range ι} ≃ I' :=
    ((Equiv.ofInjective ι hι).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range ι))
  let e' : (I → D) × ({j // j ∉ Set.range ι} → D) ≃ (I' → D) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (e.arrowCongr (Equiv.refl D))
  rw [← E_unif_equiv e', E_unif_prod]
  refine E_congr _ fun a => ?_
  have : ∀ b, (fun i => e' (a, b) (ι i)) = a := fun b => funext fun i => by
    have : e.symm (ι i) = Sum.inl i := by rw [Equiv.symm_apply_eq]; rfl
    simp [e', this]
  simp only [this, E_const]

theorem adv_E (p q : Law Bool) : adv p q
    = |(p.E fun b => if b = true then 1 else 0) - q.E fun b => if b = true then 1 else 0| := by
  unfold adv; rw [w_eq, w_eq]; congr!

theorem abs_E_le (μ : Law α) (f : α → ℝ) : |μ.E f| ≤ μ.E fun a => |f a| := by
  rw [abs_le]
  have a := μ.E_mono fun a => le_abs_self (f a)
  have b := μ.E_mono (f := fun a => -1 * |f a|) (g := f) fun a => by linarith [neg_abs_le (f a)]
  rw [E_mul] at b
  constructor <;> linarith

theorem adv_bind' (μ : Law α) (f g : α → Law Bool) :
    adv (μ.bind f) (μ.bind g) ≤ μ.E fun a => adv (f a) (g a) := by
  simp only [adv_E, E_bind]; rw [← E_sub]; exact abs_E_le _ _

theorem adv_comm (p q : Law Bool) : adv p q = adv q p := abs_sub_comm _ _
theorem adv_tr (p q r : Law Bool) : adv p r ≤ adv p q + adv q r := abs_sub_le _ _ _

theorem adv_ret (x y : Bool) (p : Prop) (h : ¬ p → x = y) :
    adv (ret x) (ret y) ≤ if p then 1 else 0 := by
  rw [adv_E]; simp only [E_ret]
  by_cases c : p
  · cases x <;> cases y <;> simp [c]
  · simp [h c, c]

theorem adv_opt (μ : Law α) (ν : Law β) (x : α → Bool) (y : β → Bool) (f : α → Option Bool)
    (g : β → Option Bool) (e : μ.map f = ν.map g) (hf : ∀ a, f a = none ∨ f a = some (x a))
    (hg : ∀ b, g b = none ∨ g b = some (y b)) (p : β → Prop) (hp : ∀ b, g b = none → p b) :
    adv (μ.map x) (ν.map y) ≤ ν.Pr p := by
  rw [adv_E, E_map, E_map, abs_le]
  have e1 := congrArg (fun l => Law.E l fun o => if o = some true then (1:ℝ) else 0) e
  have e0 := congrArg (fun l => Law.E l fun o => if o = some false then (0:ℝ) else 1) e
  simp only [E_map] at e1 e0
  have a1 := μ.E_mono (f := fun a => if f a = some true then (1:ℝ) else 0)
    (g := fun a => if x a = true then 1 else 0) fun a => by
      rcases hf a with h | h <;> cases hx : x a <;> simp [h, hx]
  have a0 := μ.E_mono (g := fun a => if f a = some false then (0:ℝ) else 1)
    (f := fun a => if x a = true then 1 else 0) fun a => by
      rcases hf a with h | h <;> cases hx : x a <;> simp [h, hx]
  have b1 := ν.E_mono (g := fun a => (if g a = some true then (1:ℝ) else 0) + if p a then 1 else 0)
    (f := fun a => if y a = true then 1 else 0) fun a => by
      rcases hg a with h | h <;> cases hx : y a <;> by_cases c : p a <;> simp_all
  have b0 := ν.E_mono (f := fun a => (if g a = some false then (0:ℝ) else 1))
    (g := fun a => (if y a = true then 1 else 0) + if p a then 1 else 0) fun a => by
      rcases hg a with h | h <;> cases hx : y a <;> by_cases c : p a <;> simp_all
  rw [E_add] at b1 b0
  unfold Pr
  constructor <;> linarith

theorem look_congr (key : Rq → I) {q q' : Rq} (h : key q = key q') (l : List (Rq × Rc)) :
    look key q l = look key q' l := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [look, h, ih]

theorem lazy [Finite I] [Finite D] [Nonempty D] (key : Rq → I) (inp : Rq → In)
    (hk : ∀ q q', key q = key q' → inp q = inp q') (att : In → D → Rc) (rd : σ → Pt → Val) (s : σ)
    (O : σ → In → Law (Rc × σ)) (hO : ∀ i, O s i = (unif D).map fun d => (att i d, s))
    (f : Out → ℝ) (A : Adv Pt Val Rq Rc Out) : ∀ l,
    ((unif (I → D)).E fun F => f (A.eval (rd s) fun q => (look key q l).getD (att (inp q) (F (key q)))))
      = (A.play (fun t => rd t.1) (replay key inp O) (s, l)).E f := by
  induction A with
  | done o => intro l; simp [eval, play, playS]
  | call x k ih => intro l; simpa only [eval, play, playS] using ih _ l
  | req q k ih =>
    intro l
    simp only [play, E_map] at ih
    simp only [eval, play, playS, replay, E_map, E_bind]
    cases c : look key q l with
    | some r =>
      simp only [Option.getD_some, Option.elim_some, E_ret, ← ih]
      refine E_congr _ fun F => ?_
      congr 2; funext q'
      by_cases e : key q = key q'
      · simp [look, e, ← look_congr key e, c]
      · simp [look, e]
    | none =>
      simp only [Option.getD_none, Option.elim_none, hO, E_map, ← ih]
      rw [E_updS (key q)]
      refine E_congr _ fun d => E_congr _ fun F => ?_
      simp only [Function.update_self]
      congr 2; funext q'
      by_cases e : key q = key q'
      · simp [look, e, ← look_congr key e, c, hk _ _ e]
      · simp [look, e, Function.update_of_ne (Ne.symm e)]

theorem look_pat (key : Rq → I) (key' : Rq → I') (q : Rq) (l : List (Rq × Rc))
    (h : ∀ q' ∈ l.map Prod.fst, key q' = key q ↔ key' q' = key' q) : look key q l = look key' q l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [look, h e.1 (by simp), ih fun q' m => h q' (by simp at m ⊢; tauto)]

theorem pattern (key : Rq → I) (key' : Rq → I') (inp : Rq → In) (rd) (O : σ → In → Law (Rc × σ))
    (A : Adv Pt Val Rq Rc Out) : ∀ s l,
    A.Always (fun q' q => key q' = key q ↔ key' q' = key' q) (l.map Prod.fst) →
    A.playS rd (replay key inp O) (s, l) = A.playS rd (replay key' inp O) (s, l) := by
  induction A with
  | done o => intro s l _; rfl
  | call x k ih => intro s l h; exact ih _ s l (h _)
  | req q k ih =>
    intro s l h
    refine ext_E fun f => ?_
    simp only [playS, replay, ← look_pat key key' q l h.1, E_bind]
    cases look key q l with
    | some r => simp only [Option.elim_some, E_ret]; rw [ih r s ((q, r) :: l) (h.2 r)]
    | none =>
      simp only [Option.elim_none, E_map]
      exact E_congr _ fun a => by rw [ih a.1 a.2 ((q, a.1) :: l) (h.2 _)]

/-- stop at a bad pair; see draws in place of records -/
def halt (bad : Rq → Rq → Prop) (att : Rq → D → Rc) :
    Adv Pt Val Rq Rc Out → List Rq → Adv Pt Val Rq D (Option Out)
  | .done o, _ => .done (some o)
  | .call x k, l => .call x fun y => halt bad att (k y) l
  | .req q k, l => if ∃ q' ∈ l, bad q' q then .done none else
      .req q fun d => halt bad att (k (att q d)) (q :: l)

theorem halt_always (bad : Rq → Rq → Prop) (att : Rq → D → Rc) (P : Rq → Rq → Prop)
    (hP : ∀ q' q, ¬ bad q' q → P q' q) (A : Adv Pt Val Rq Rc Out) :
    ∀ l, (halt bad att A l).Always P l := by
  induction A with
  | done o => intro l; trivial
  | call x k ih => intro l y; exact ih y l
  | req q k ih =>
    intro l; simp only [halt]; split_ifs with c
    · trivial
    · exact ⟨fun q' m => hP _ _ fun b => c ⟨q', m, b⟩, fun d => ih _ _⟩

theorem halt_eval (bad : Rq → Rq → Prop) (att : Rq → D → Rc) (h : Pt → Val) (a : Rq → D)
    (A : Adv Pt Val Rq Rc Out) : ∀ l,
    (halt bad att A l).eval h a = some (A.eval h fun q => att q (a q)) ∨
    ((halt bad att A l).eval h a = none ∧ ∃ q ∈ A.asked h fun q => att q (a q),
      ∃ q', (q' ∈ l ∨ q' ∈ A.asked h fun q => att q (a q)) ∧ bad q' q) := by
  induction A with
  | done o => intro l; left; rfl
  | call x k ih => intro l; exact ih _ l
  | req q k ih =>
    intro l; simp only [halt]; split_ifs with c
    · obtain ⟨q', m, b⟩ := c
      exact Or.inr ⟨rfl, q, by simp [asked], q', Or.inl m, b⟩
    · rcases ih (att q (a q)) (q :: l) with e | ⟨e, q1, m1, q2, m2, b⟩
      · exact Or.inl e
      · refine Or.inr ⟨e, q1, by simp [asked, m1], q2, ?_, b⟩
        simp only [asked, List.mem_cons] at m2 ⊢; tauto

/-- changing the index of a uniform table costs the chance of a pair on which the indices disagree -/
theorem reindex [Finite I] [Finite I'] [Finite D] [Nonempty D] (key : Rq → I) (key' : Rq → I')
    (att : Rq → D → Rc) (h : Pt → Val) (A : Adv Pt Val Rq Rc Bool) (bad : Rq → Rq → Prop)
    (hb : ∀ q' q, ¬ bad q' q → (key q' = key q ↔ key' q' = key' q)) :
    adv ((unif (I → D)).map fun F => A.eval h fun q => att q (F (key q)))
      ((unif (I' → D)).map fun F => A.eval h fun q => att q (F (key' q)))
    ≤ (unif (I' → D)).Pr fun F => ∃ q' ∈ A.asked h fun q => att q (F (key' q)),
        ∃ q ∈ A.asked h fun q => att q (F (key' q)), bad q' q := by
  refine adv_opt _ _ _ _ (fun F => (halt bad att A []).eval h fun q => F (key q))
    (fun F => (halt bad att A []).eval h fun q => F (key' q)) (ext_E fun f => ?_)
    (fun F => (halt_eval bad att h (fun q => F (key q)) A []).symm.imp_left And.left)
    (fun F => (halt_eval bad att h (fun q => F (key' q)) A []).symm.imp_left And.left) _ fun F e => ?_
  · have a := lazy key (fun _ => ()) (fun _ _ _ => rfl) (fun _ (d : D) => d) (fun _ : Unit => h) ()
      (fun _ _ => (unif D).map fun d => (d, ())) (fun _ => rfl) f (halt bad att A []) []
    have b := lazy key' (fun _ => ()) (fun _ _ _ => rfl) (fun _ (d : D) => d) (fun _ : Unit => h) ()
      (fun _ _ => (unif D).map fun d => (d, ())) (fun _ => rfl) f (halt bad att A []) []
    simp only [look, Option.getD_none, play] at a b
    rw [E_map, E_map, a, b, pattern key key' _ _ _ _ () [] (halt_always bad att _ hb A [])]
  · rcases halt_eval bad att h (fun q => F (key' q)) A [] with e' | ⟨-, q, m, q', m', b⟩
    · rw [e'] at e; cases e
    · exact ⟨q', by simpa using m', q, m, b⟩

theorem eval_congr {h h' : Pt → Val} {a a' : Rq → Rc} (A : Adv Pt Val Rq Rc Out)
    (hh : ∀ x ∈ A.called h a, h' x = h x) (ha : ∀ q ∈ A.asked h a, a' q = a q) :
    A.eval h' a' = A.eval h a ∧ A.called h' a' = A.called h a := by
  induction A with
  | done o => exact ⟨rfl, rfl⟩
  | call x k ih =>
    simp only [eval, called, hh x (by simp [called])]
    have := ih (h x) (fun y m => hh y (by simp [called, m])) ha
    exact ⟨this.1, by rw [this.2]⟩
  | req q k ih =>
    simp only [eval, called, ha q (by simp [asked])]
    exact ih (a q) hh fun y m => ha y (by simp [asked, m])

theorem called_len (h : Pt → Val) (a : Rq → Rc) (A : Adv Pt Val Rq Rc Out) :
    ∀ c, A.Calls c → (A.called h a).length ≤ c := by
  induction A with
  | done o => intro c _; simp [called]
  | call x k ih => intro c hc; have := ih _ _ (hc.2 (h x)); have := hc.1; simp only [called, List.length_cons]; omega
  | req q k ih => intro c hc; exact ih _ _ (hc _)
theorem asked_len (h : Pt → Val) (a : Rq → Rc) (A : Adv Pt Val Rq Rc Out) :
    ∀ c, A.Reqs c → (A.asked h a).length ≤ c := by
  induction A with
  | done o => intro c _; simp [asked]
  | call x k ih => intro c hc; exact ih _ _ (hc _)
  | req q k ih => intro c hc; have := ih _ _ (hc.2 (a q)); have := hc.1; simp only [asked, List.length_cons]; omega

theorem Pr_orS (μ : Law α) (p q : α → Prop) : (μ.Pr fun a => p a ∨ q a) ≤ μ.Pr p + μ.Pr q := by
  unfold Pr; rw [← E_add]
  exact μ.E_mono fun a => by by_cases p a <;> by_cases q a <;> simp [*]
theorem Pr_list (μ : Law α) (p : β → α → Prop) {P : ℝ} (h : ∀ b, μ.Pr (p b) ≤ P) (l : List β) :
    (μ.Pr fun a => ∃ b ∈ l, p b a) ≤ l.length * P := by
  induction l with
  | nil => simp [Pr]
  | cons b l ih =>
    refine le_trans (le_of_eq ?_) ((Pr_orS μ (p b) fun a => ∃ b ∈ l, p b a).trans ?_)
    · simp
    · have := h b; push_cast [List.length_cons]; linarith

theorem hidden (κ : Law α) (A : Adv Pt Val Rq Rc Bool) (h : Pt → Val) (a : Rq → Rc)
    (h' : α → Pt → Val) (a' : α → Rq → Rc) {P P' : ℝ} (P0 : 0 ≤ P) (P0' : 0 ≤ P')
    (hP : ∀ x, (κ.Pr fun k => h' k x ≠ h x) ≤ P) (hP' : ∀ q, (κ.Pr fun k => a' k q ≠ a q) ≤ P')
    {C N : ℕ} (hC : A.Calls C) (hN : A.Reqs N) :
    adv (κ.map fun k => A.eval (h' k) (a' k)) (ret (A.eval h a)) ≤ C * P + N * P' := by
  rw [← bind_const κ (ret _)]
  refine (adv_bind' κ _ _).trans ((κ.E_mono fun k => adv_ret _ _
    ((∃ x ∈ A.called h a, h' k x ≠ h x) ∨ ∃ q ∈ A.asked h a, a' k q ≠ a q) fun n => ?_).trans ?_)
  · push Not at n; exact (eval_congr A n.1 n.2).1
  · refine (Pr_orS κ _ _).trans (add_le_add ((Pr_list κ _ hP _).trans ?_) ((Pr_list κ _ hP' _).trans ?_))
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast called_len h a A C hC) P0
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast asked_len h a A N hN) P0'
end MaskedHiding
