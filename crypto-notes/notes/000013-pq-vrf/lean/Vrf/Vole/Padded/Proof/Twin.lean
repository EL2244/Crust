import Vrf.Vole.Padded.Statement
import Common.Tools.Same
/-! Two laws of strategies that agree at each list of challenges give one law of simulated proofs. -/
noncomputable section
namespace Vrf.Vole
open Classical Common
open scoped ENNReal
section Twin
variable {A B Z β γ : Type} {V : Z → Type}
/-- On the event E, the program P has one law under μ and μ'. -/
def Twin (μ μ' : PMF A) (E : A → Prop) (P : A → Prog Z V β) : Prop :=
  ∀ (σ : Type) (h : (x : Z) → σ → PMF (V x × σ)) (s : σ) (φ : β × σ → ℝ≥0∞),
    mean μ (fun a => ind (E a) * mean (lawWith h (P a) s) φ) = mean μ' fun a => ind (E a) * mean (lawWith h (P a) s) φ
variable {μ μ' : PMF A} {E : A → Prop}
theorem Twin.same {P : A → Prog Z V β} (t : Twin μ μ' (fun _ => True) P) : (sample μ >>= P).Same (sample μ' >>= P) :=
  fun σ h s => ext_mean fun φ => by simpa only [mean_lawWith_sample_seq, ind_true, one_mul] using t σ h s φ
theorem Twin.bind (p : Prog Z V γ) {f : γ → A → Prog Z V β} (t : ∀ b, Twin μ μ' E (f b)) :
    Twin μ μ' E fun a => p >>= fun b => f b a := fun σ h s φ => by
  simp only [mean_lawWith_seq, ← mean_mul]
  rw [mean_comm, mean_comm μ']
  exact congrArg _ (funext fun r => by simpa only [mean_mul] using t r.1 σ h r.2 φ)
theorem mean_split (μ : PMF A) (v : A → B) (g : B → A → ℝ≥0∞) :
    mean μ (fun a => g (v a) a) = ∑' b, mean μ fun a => ind (v a = b) * g b a := by
  unfold mean
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  beta_reduce
  rw [ENNReal.tsum_mul_left, tsum_eq_single (v a) fun b hb => by rw [ind_neg (Ne.symm hb), zero_mul], ind_pos rfl, one_mul]
theorem Twin.split (v : A → B) {P : B → A → Prog Z V β} (t : ∀ b, Twin μ μ' (fun a => v a = b ∧ E a) (P b)) :
    Twin μ μ' E fun a => P (v a) a := fun σ h s φ => by
  rw [mean_split μ v fun b a => ind (E a) * mean (lawWith h (P b a) s) φ,
    mean_split μ' v fun b a => ind (E a) * mean (lawWith h (P b a) s) φ]
  exact tsum_congr fun b => by simpa only [ind_and, mul_assoc] using t b σ h s φ
theorem Twin.congr {E' : A → Prop} {P P' : A → Prog Z V β} (t : Twin μ μ' E' P') (e : ∀ a, E a ↔ E' a) (e' : ∀ a, E a → P a = P' a) :
    Twin μ μ' E P := fun σ h s φ => by
  have : ∀ a, ind (E a) * mean (lawWith h (P a) s) φ = ind (E' a) * mean (lawWith h (P' a) s) φ := fun a => by
    rw [← ind_congr (e a)]
    by_cases c : E a
    · rw [e' a c]
    · rw [ind_neg c, zero_mul, zero_mul]
  simpa only [this] using t σ h s φ
theorem Twin.fixed {P : A → Prog Z V β} (e : mean μ (fun a => ind (E a)) = mean μ' fun a => ind (E a))
    (d : ∀ a a', E a → E a' → P a = P a') : Twin μ μ' E P := by
  by_cases c : ∃ a, E a
  · obtain ⟨a₀, c⟩ := c
    refine Twin.congr (E' := E) (P' := fun _ => P a₀) (fun σ h s φ => ?_) (fun _ => .rfl) fun a ha => d _ _ ha c
    rw [mean_mul_const, mean_mul_const, e]
  · intro σ h s φ
    simp only [fun a => ind_neg (not_exists.1 c a), zero_mul, mean_const]
theorem Twin.draw {C : Type} (ν : PMF γ) (g : A → γ → C) {P : C → Prog Z V β}
    (t : Twin (μ.bind fun a => ν.map (g a)) (μ'.bind fun a => ν.map (g a)) (fun _ => True) P) :
    Twin μ μ' (fun _ => True) fun a => sample ν >>= fun u => P (g a u) := fun σ h s φ => by
  simpa only [mean_bind, mean_map, mean_lawWith_sample_seq, ind_true, one_mul] using t σ h s φ
end Twin

variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z β : Type} {V : Z → Type}
abbrev Sayings (R : Rel S.K S.Wit S.Pad) := R.M0 × (List R.Ch → R.Msg)
def Said (m : R.M0) (l : List (R.Ch × R.Msg)) (a : Sayings R) : Prop := a.1 = m ∧ R.said a.2 (l.map Prod.fst) = l
theorem said_suffix {a a' : List R.Ch → R.Msg} {cs ds : List R.Ch} (h : R.said a cs = R.said a' cs) (hs : ds <:+ cs) (n : ds ≠ []) :
    a ds = a' ds := by
  induction cs with
  | nil => exact (n (List.suffix_nil.1 hs)).elim
  | cons c cs ih =>
    simp only [Rel.said, List.cons.injEq, Prod.mk.injEq, true_and] at h
    rcases List.suffix_cons_iff.1 hs with rfl | hs
    exacts [h.1, ih h.2 hs]
theorem twin_rounds {Salt F : Type} (C : Chain R V Salt F) {μ μ' : PMF (Sayings R)} (m : R.M0)
    (f : C.D × List (R.Ch × R.Msg) → Sayings R → Prog Z V β) (k : ℕ) (h : C.D) (l)
    (t : ∀ h' l', l <:+ l' → l'.length = l.length + k → Twin μ μ' (Said m l') (f (h', l'))) :
    Twin μ μ' (Said m l) fun a => C.rounds k (fun _ => a.2) h l >>= fun r => f r a := by
  induction k generalizing h l with
  | zero => exact t h l (List.suffix_refl _) rfl
  | succ k ih =>
    simp only [Chain.rounds, bind_assoc]
    refine Twin.bind _ fun c => Twin.split (fun a : Sayings R => a.2 (c :: l.map Prod.fst))
      (P := fun b a => C.next k h b >>= fun h => C.rounds k (fun _ => a.2) h ((c, b) :: l) >>= fun r => f r a) fun b => ?_
    refine Twin.congr (E' := Said m ((c, b) :: l)) (Twin.bind _ fun h' => ih h' _ fun h'' l' s e => t h'' l'
      ((List.suffix_cons _ _).trans s) (by simp at e; omega)) (fun a => ?_) fun _ _ => rfl
    simp only [Said, List.map_cons, Rel.said, List.cons.injEq, Prod.mk.injEq, true_and]; tauto
theorem fake_same (O : Ops R Z V) (F : Faker O) (s : R.St) {μ μ' : PMF R.Say}
    (e : ∀ l : List R.Ch, l.length = R.more + 1 → R.heard μ l = R.heard μ' l) :
    (sample μ >>= fun y => O.fake F (s, y)).Same (sample μ' >>= fun y => O.fake F (s, y)) := by
  refine Twin.same ?_
  have all : ∀ {A : Type} {ν ν' : PMF A}, mean ν (fun _ => ind True) = mean ν' fun _ => ind True := by simp [mean_const]
  unfold Ops.fake
  refine .bind _ fun sent => .bind _ fun σ => .bind _ fun plan => ?_
  cases F.found plan with
  | none => exact .fixed all fun _ _ _ _ => rfl
  | some p =>
  obtain ⟨i, c⟩ := p
  refine .bind _ fun o => .bind _ fun fix => .bind _ fun garbled => .bind _ fun hidden => .bind _ fun α => .bind _ fun a => ?_
  let close (x : S.First × S.Tags) (m : R.M0) (b : R.Msg) (r : O.C.D × List (R.Ch × R.Msg)) (y : Sayings R) :
      Prog Z V (Option (O.Made F)) := do
    let χ ← O.C.chi r.1
    let h ← O.C.third r.1 a (Rel.const (R.batch s m r.2 χ) a x.2 (S.lift c))
    let π₁ : Proof O := ⟨sent, fix, garbled, o, hidden, m, α, b,
      fun j => y.2 ((r.2.map Prod.fst).drop (R.more - 1 - j)), a, c, i⟩
    pure (some ⟨σ, π₁, ← F.note σ π₁, h, plan⟩)
  let mid (x : S.First × S.Tags) (m : R.M0) (h : O.C.D) (Mc : R.Mat × R.Ch) (b : R.Msg) (y : Sayings R) := do
    let h ← O.C.second h α (R.beta s m Mc.1 α x.2 (S.lift c)) b
    let r ← O.C.rounds R.more (fun _ => y.2) h [(Mc.2, b)]
    close x m b r y
  let tail (x : S.First × S.Tags) (m : R.M0) (y : Sayings R) := do
    let h ← O.C.first s σ x.1 m
    let Mc ← O.C.one h
    mid x m h Mc (y.2 [Mc.2]) y
  let y₀ := μ.support_nonempty.some
  refine Twin.congr (Twin.draw (unif (S.Pad → S.K)) (fun y u => ((y.1, y.2 u) : Sayings R)) (P := fun y =>
    O.recover σ ⟨sent, fix, garbled, o, hidden, y₀.1, α, y₀.2 0 [], fun _ => y₀.2 0 [], a, c, i⟩ >>= fun x =>
      x.elim (pure none) fun x => tail x y.1 y) (.bind _ fun x => ?_)) (fun _ => .rfl) fun y _ => ?_
  swap
  · refine congrArg _ (funext fun u => congrArg₂ _ rfl (funext fun x => ?_))
    rcases x with _ | ⟨f, q⟩ <;> rfl
  cases x with
  | none => exact .fixed all fun _ _ _ _ => rfl
  | some x =>
  refine Twin.split (fun y : Sayings R => y.1) (P := tail x) fun m => .bind _ fun h => .bind _ fun Mc => ?_
  refine Twin.split (fun y : Sayings R => y.2 [Mc.2]) (P := mid x m h Mc) fun b => .bind _ fun h => ?_
  refine Twin.congr (twin_rounds O.C m (close x m b) _ h [(Mc.2, b)] fun h' l _ hl => Twin.fixed ?_ fun y y' hy hy' => ?_)
    (fun y => by simp [Said, Rel.said, and_comm]) fun _ _ => rfl
  · have := congrArg (mean · fun r => ind (r = (m, l))) (e (l.map Prod.fst) (by simp [hl, add_comm]))
    simpa only [Rel.heard, mean_bind, mean_map, Said, Prod.mk.injEq] using this
  · have d := fun ds => @said_suffix _ R y.2 y'.2 _ ds (hy.2.trans hy'.2.symm)
    have d2 : ∀ j : Fin R.more, y.2 ((l.map Prod.fst).drop (R.more - 1 - j)) = y'.2 ((l.map Prod.fst).drop (R.more - 1 - j)) :=
      fun j => d _ (List.drop_suffix _ _) (by simp [hl]; omega)
    simp only [close, d2]
end Vrf.Vole
