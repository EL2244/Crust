import MaskedHiding.LateQueries
import MaskedHiding.SeededQuantumResults
import MaskedHiding.ExtendedTableDefs
/-! the first two hops, with inverse queries -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law QAdv

section cond
variable {Ω α β : Type} {μ : Law Ω} {R : Ω → Ω → Prop} {p q : Ω → Prop} {P P' : ℝ}
theorem CondLe.imp (h : CondLe μ R q P) (i : ∀ ω, p ω → q ω) (le : P ≤ P') : CondLe μ R p P' :=
  fun φ φ0 m => le_trans (E_mono _ fun ω => by
    have := φ0 ω
    by_cases a : p ω
    · simp [a, i ω a]
    · by_cases b : q ω <;> simp [a, b, this]) ((h φ φ0 m).trans
      (mul_le_mul_of_nonneg_right le (E_nonneg _ φ0)))
theorem CondLe.or (h : CondLe μ R p P) (h' : CondLe μ R q P') : CondLe μ R (fun ω => p ω ∨ q ω) (P + P') := by
  intro φ φ0 m
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h φ φ0 m) (h' φ φ0 m))
  rw [← E_add]
  refine E_mono _ fun ω => ?_
  have := φ0 ω
  by_cases a : p ω <;> by_cases b : q ω <;> simp [a, b, this]
theorem condLe_fst [Finite α] [Nonempty α] [Finite β] [Nonempty β] {R : α × β → α × β → Prop}
    (hR : ∀ a b b', R (a, b) (a, b')) {p : α × β → Prop} (h : ∀ a, ((unif β).Pr fun b => p (a, b)) ≤ P) :
    CondLe (unif (α × β)) R p P := by
  intro φ φ0 m
  rw [E_unif_prod, E_unif_prod, ← E_mul]
  exact E_mono _ fun a => condLe_top (h a) (fun b => φ (a, b)) (fun _ => φ0 _) fun b b' _ => m _ _ (hR a b b')
theorem condLe_upd {I D : Type} [Finite I] [Finite D] [Nonempty D] [Finite β] [Nonempty β]
    {R : (I → D) × β → (I → D) × β → Prop} (i : I)
    (hR : ∀ a d d' b b', R (Function.update a i d, b) (Function.update a i d', b')) {p : D × β → Prop}
    (h : (unif (D × β)).Pr p ≤ P) : CondLe (unif ((I → D) × β)) R (fun ω => p (ω.1 i, ω.2)) P := by
  intro φ φ0 m
  rw [E_unif_prod, E_unif_prod, E_updS i, E_updS i fun a => (unif β).E fun b => φ (a, b), E_comm,
    E_comm (unif D), ← E_mul]
  refine E_mono _ fun a => ?_
  have := condLe_top h (fun x => φ (Function.update a i x.1, x.2)) (fun _ => φ0 _) fun x x' _ => m _ _ (hR ..)
  rw [E_unif_prod, E_unif_prod] at this
  simpa only [Function.update_self] using this
theorem Pr_fstS [Finite α] [Nonempty α] [Finite β] [Nonempty β] {p : α × β → Prop}
    (h : ∀ b, ((unif α).Pr fun a => p (a, b)) ≤ P) : (unif (α × β)).Pr p ≤ P := by
  unfold Pr; rw [E_unif_prod, E_comm]; exact E_le _ h
theorem Pr_sndS [Finite α] [Nonempty α] [Finite β] [Nonempty β] {p : α × β → Prop}
    (h : ∀ a, ((unif β).Pr fun b => p (a, b)) ≤ P) : (unif (α × β)).Pr p ≤ P := by
  unfold Pr; rw [E_unif_prod]; exact E_le _ h
theorem Pr_andS [Finite α] [Nonempty α] [Finite β] [Nonempty β] {p : α → Prop} {q : β → Prop}
    (h : (unif α).Pr p ≤ P) (h' : (unif β).Pr q ≤ P') :
    ((unif (α × β)).Pr fun x => p x.1 ∧ q x.2) ≤ P * P' := by
  have : ((unif (α × β)).Pr fun x => p x.1 ∧ q x.2) = (unif α).Pr p * (unif β).Pr q := by
    unfold Pr; rw [E_unif_prod, ← E_mul']
    refine E_congr _ fun a => ?_
    rw [← E_mul]; exact E_congr _ fun b => by by_cases p a <;> by_cases q b <;> simp [*]
  rw [this]; exact mul_le_mul h h' (Pr_nonneg _ _) ((Pr_nonneg _ _).trans h)
end cond

namespace QAdv
variable {B Pt Val Rq Rc Out I In σ : Type} [Fintype B]
theorem val_short (N : ℕ) (rd : List Rq → Pt → Val) (h : Pt → Val) (e : ∀ l, l.length ≤ N → rd l = h)
    (a : Rq → Rc) (A : QAdv B Pt Val Rq Rc Bool) : ∀ l ψ d T C n, l.length + n ≤ N → A.Total d T C n →
    A.pr rd (fun _ => a) (fun s _ => s) (fun l q _ => q :: l) l ψ
      = A.win (fun _ : Unit => h) (fun _ q => ret (a q, ())) () ψ := by
  unfold Total pr win
  induction A with
  | done o => intros; rfl
  | call x k ih => intro l ψ d T C n le ⟨_, _, b⟩; simp only [val, e l (by omega)]; exact ih _ _ _ _ _ _ _ le (b _)
  | req q k ih =>
    intro l ψ d T C n le ⟨n', hn, b⟩
    simp only [val, E_ret]; exact ih _ _ _ _ _ _ n' (by simp at hn ⊢; omega) (b _)
  | query Q k ih =>
    intro l ψ d T C n le ⟨_, _, _, _, b⟩; simp only [val, e l (by omega)]; exact ih _ _ _ _ _ _ le b
  | meas n M hM k ih => intro l ψ d T C n le b; exact sum_congr rfl fun i _ => ih _ _ _ _ _ _ _ le (b i)

def rep (key : Rq → I) (inp : Rq → In) : QAdv B Pt Val Rq Rc Out → List (Rq × Rc) → QAdv B Pt Val In Rc Out
  | .done o, _ => .done o
  | .call x k, l => .call x fun y => rep key inp (k y) l
  | .req q k, l => match look key q l with
    | none => .req (inp q) fun r => rep key inp (k r) ((q, r) :: l)
    | some r => rep key inp (k r) ((q, r) :: l)
  | .query Q k, l => .query Q (rep key inp k l)
  | .meas n M hM k, l => .meas n M hM fun i => rep key inp (k i) l

theorem rep_win (key : Rq → I) (inp : Rq → In) (rd : σ → Pt → Val)
    (O : σ → In → Law (Rc × σ)) (A : QAdv B Pt Val Rq Rc Bool) : ∀ s l ψ,
    A.win (fun t => rd t.1) (replay key inp O) (s, l) ψ = (rep key inp A l).win rd O s ψ := by
  unfold win
  induction A with
  | done o => intro s l ψ; rfl
  | call x k ih => intro s l ψ; exact ih _ s l ψ
  | req q k ih =>
    intro s l ψ
    simp only [val, replay, rep]
    cases look key q l with
    | some r => simp only [Option.elim_some, E_ret]; exact ih _ _ _ _
    | none => simp only [Option.elim_none, E_map, val]; exact E_congr _ fun a => ih _ _ _ _
  | query Q k ih => intro s l ψ; exact ih _ _ _
  | meas n M hM k ih => intro s l ψ; exact sum_congr rfl fun i _ => ih _ _ _ _

theorem rep_bud (key : Rq → I) (inp : Rq → In) (T0 C0 : ℕ) (A : QAdv B Pt Val Rq Rc Out) : ∀ l,
    (∀ d T C N N', N ≤ N' → A.Total d T C N → (rep key inp A l).Total d T C N')
    ∧ ∀ t c, A.Early T0 C0 t c → (rep key inp A l).Early T0 C0 t c := by
  unfold Total
  induction A with
  | done o => intro l; exact ⟨fun _ _ _ _ _ _ _ => trivial, fun _ _ _ => trivial⟩
  | call x k ih =>
    intro l
    exact ⟨fun d T C N N' b ⟨c, e, h⟩ => ⟨c, e, fun y => (ih _ l).1 _ _ _ _ _ b (h _)⟩,
        fun t c h y => (ih _ l).2 _ _ (h _)⟩
  | req q k ih =>
    intro l
    simp only [rep]
    cases look key q l with
    | some r => exact ⟨fun d T C N N' b ⟨c, e, h⟩ => (ih _ _).1 _ _ _ _ _ (by simp at e; omega) (h _),
        fun t c h => (ih _ _).2 _ _ (h.2.2 _)⟩
    | none => exact ⟨fun d T C N N' b ⟨c, e, h⟩ => ⟨c, e.trans b, fun y => (ih _ _).1 _ _ _ _ _ le_rfl (h _)⟩,
        fun t c h => ⟨h.1, h.2.1, fun r => (ih _ _).2 _ _ (h.2.2 _)⟩⟩
  | query Q k ih =>
    intro l
    exact ⟨fun d T C N N' b ⟨d', T', e1, e2, h⟩ => ⟨d', T', e1, e2, (ih _).1 _ _ _ _ _ b h⟩,
      fun t c h => (ih _).2 _ _ h⟩
  | meas n M hM k ih =>
    intro l
    exact ⟨fun d T C N N' b h i => (ih _ _).1 _ _ _ _ _ b (h i), fun t c h i => (ih _ _).2 _ _ (h i)⟩
end QAdv

namespace IRom
variable {B Pe Ans Pt Rd Un Rq Rc NS NF Wd In Dg Tag σ : Type} [Fintype B] [Finite Pt] [Finite Rd]
  [Nonempty Rd] [Finite Un] [Nonempty Un] [Finite NS] [Finite NF] [Finite Wd] [Nonempty Wd] [Finite Dg]
  [Finite Tag] (g : IRom B Pe Ans Pt Rd Un Rq Rc NS NF Wd In Dg Tag)

abbrev Om (NS NF Wd Dg Tag Rd Un : Type) := ((NS ⊕ NF) × Wd × Dg → (Tag → Rd) × Unit) ×
  (NS ⊕ NF → Wd) × (((NS ⊕ NF) × Wd × Dg) × Tag → Un)
def GG (ω : Om NS NF Wd Dg Tag Rd Un) (H : Wd × Wd × Dg × Tag → Rd × Un) :=
  Rom.G ω.2.1 (fun i t => ((ω.1 i).1 t, ω.2.2 (i, t))) H
def rom : Rom Pt (Rd × Un) Rq Rc NS NF Wd In Dg Tag :=
  ⟨.done false, g.name, g.o, g.inp, g.dg, fun H i d => g.att H i (fun t => (d t).1, ())⟩

theorem real_eq : g.real = (unif ((Wd × Wd × Dg × Tag → Rd × Un) × (Pt → Rd × Un))).E fun H =>
    (unif (Om NS NF Wd Dg Tag Rd Un)).E fun ω =>
    g.A.win (fun _ : Unit => g.ext (GG ω H.1, H.2)) (fun _ q => ret (g.att H.2 (g.inp q) (fun t =>
      (GG ω H.1 ((g.words ω.2.1 q).1, (g.words ω.2.1 q).2, g.dg H.2 (g.inp q), t)).1, ()), ())) () g.ψ := by
  let e : Om NS NF Wd Dg Tag Rd Un ≃ (NS ⊕ NF → Wd) × ((NS ⊕ NF) × Wd × Dg → Tag → Rd × Un) :=
    { toFun := fun ω => (ω.2.1, fun i t => ((ω.1 i).1 t, ω.2.2 (i, t)))
      invFun := fun p => (fun i => (fun t => (p.2 i t).1, ()), p.1, fun i => (p.2 i.1 i.2).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [E_comm]
  refine Eq.trans ?_ (E_unif_equiv e fun p => (unif ((Wd × Wd × Dg × Tag → Rd × Un) × (Pt → Rd × Un))).E fun H =>
    g.A.win (fun _ : Unit => g.ext (Rom.G p.1 p.2 H.1, H.2)) (fun _ q => ret (g.att H.2 (g.inp q) (fun t =>
      (Rom.G p.1 p.2 H.1 ((g.words p.1 q).1, (g.words p.1 q).2, g.dg H.2 (g.inp q), t)).1, ()), ())) () g.ψ).symm
  unfold real
  simp only [E_unif_prod]
  exact E_congr _ fun κ => (Rom.G_unif κ _).symm

theorem pt_cond (hL : g.Local) (H) (l : List Rq) (p : Pe) (ix : Rq → (NS ⊕ NF) × Wd × Dg) :
    CondLe (unif (Om NS NF Wd Dg Tag Rd Un)) (fun ω ω' => ∀ q ∈ l, ω.1 (ix q) = ω'.1 (ix q))
      (fun ω => g.ext (GG ω H.1, H.2) p ≠ g.ext H p)
      (Nat.card (NS ⊕ NF) * (Nat.card Wd : ℝ)⁻¹ + (l.length * (Nat.card Tag * (Nat.card Un : ℝ)⁻¹)
        + Nat.card (((NS ⊕ NF) × Wd × Dg) × Tag) * ((Nat.card Rd : ℝ)⁻¹ * (Nat.card Un : ℝ)⁻¹))) := by
  obtain ⟨z, y, hz⟩ := hL H p
  have := Fintype.ofFinite (((NS ⊕ NF) × Wd × Dg) × Tag)
  have u : ∀ i, ((unif ((NS ⊕ NF → Wd) × (((NS ⊕ NF) × Wd × Dg) × Tag → Un))).Pr fun b => b.2 i = y.2)
      ≤ (Nat.card Un : ℝ)⁻¹ := fun i => Pr_sndS fun _ => Pr_hit i (fun _ => y.2) fun _ _ => rfl
  refine CondLe.imp (CondLe.or (p := fun ω => ∃ x, z = some x ∧ QRom.InS ω.2.1 x)
    (P := Nat.card (NS ⊕ NF) * (Nat.card Wd : ℝ)⁻¹) (condLe_fst (fun _ _ _ _ _ => rfl) fun a => Pr_fstS fun b => ?_)
    (CondLe.or (p := fun ω => ∃ q ∈ l, ∃ t, ω.2.2 (ix q, t) = y.2)
      (condLe_fst (fun _ _ _ _ _ => rfl) fun a => Pr_list _
        (fun q (b : (NS ⊕ NF → Wd) × (((NS ⊕ NF) × Wd × Dg) × Tag → Un)) => ∃ t, b.2 (ix q, t) = y.2)
        (fun q => Pr_fin _ _ fun t => u (ix q, t)) l)
      (CondLe.list (p := fun (i : ((NS ⊕ NF) × Wd × Dg) × Tag) ω => (¬ ∃ q ∈ l, ix q = i.1) ∧
        (ω.1 i.1).1 i.2 = y.1 ∧ ω.2.2 i = y.2) (P := (Nat.card Rd : ℝ)⁻¹ * (Nat.card Un : ℝ)⁻¹)
        (fun i => ?_) univ.toList))) (fun ω n => ?_) (le_of_eq ?_)
  rotate_right
  · rw [length_toList, card_univ, Nat.card_eq_fintype_card (α := _ × Tag)]
  · cases z with
    | none => simp [Pr]; positivity
    | some x => simpa using QRom.InS_pr (NS := NS) (NF := NF) x
  · by_cases c : ∃ q ∈ l, ix q = i.1
    · intro φ φ0 _; simp only [c, not_true, false_and, if_false, E_const]
      exact mul_nonneg (by positivity) (E_nonneg _ φ0)
    · refine CondLe.imp (condLe_upd i.1 (p := fun x => x.1.1 i.2 = y.1 ∧ x.2.2 i = y.2)
        (fun a d d' b b' q m => ?_) (Pr_andS (p := fun d : (Tag → Rd) × Unit => d.1 i.2 = y.1)
          (Pr_fstS fun _ => Pr_hit i.2 (fun _ => y.1) fun _ _ => rfl) (u i))) (fun ω h => h.2) le_rfl
      have : ix q ≠ i.1 := fun e => c ⟨q, m, e⟩
      simp [this]
  · obtain ⟨x, ne, h⟩ := hz _ n
    unfold GG Rom.G at ne h
    rcases QRom.io_cases ω.2.1 x with ⟨-, c⟩ | ⟨i, c, -, c2⟩
    · simp [c] at ne
    · rcases h with h | h
      · exact Or.inl ⟨x, h, _, c2⟩
      · rw [c, Sum.elim_inl] at h
        by_cases w : ∃ q ∈ l, ix q = i.1
        · obtain ⟨q, m, e⟩ := w
          exact Or.inr (Or.inl ⟨q, m, i.2, by rw [e, ← h]⟩)
        · exact Or.inr (Or.inr ⟨i, by simp, w, by rw [← h], by rw [← h]⟩)

theorem mask_hop (hL : g.Local) (h1 : ‖g.ψ‖ = 1) {d T C N : ℕ} (b : g.A.Total d T C N) {P : ℝ}
    (hP : Nat.card (NS ⊕ NF) * (Nat.card Wd : ℝ)⁻¹ + (N * (Nat.card Tag * (Nat.card Un : ℝ)⁻¹)
        + Nat.card (((NS ⊕ NF) × Wd × Dg) × Tag) * ((Nat.card Rd : ℝ)⁻¹ * (Nat.card Un : ℝ)⁻¹)) ≤ P) :
    |(unif _).E g.seeded.on - g.real|
      ≤ 2 * √(d * (T * P)) + (C * P + N * (Nat.card (NS ⊕ NF) * (Nat.card Wd : ℝ)⁻¹)) := by
  have P0 : 0 ≤ P := le_trans (by positivity) hP
  rw [real_eq]
  unfold QSeeded.on
  rw [E_comm]
  refine (abs_E_subS _ _ _).trans (E_le _ fun H => ?_)
  have := hiddenQ (unif (Om NS NF Wd Dg Tag Rd Un)) (fun _ (_ : List Rq) => g.ext H)
    (fun ω l => if l.length ≤ N then g.ext (GG ω H.1, H.2) else g.ext H)
    (fun ω _ q => g.att H.2 (g.inp q) (ω.1 (g.name q, g.o q, g.dg H.2 (g.inp q))))
    (fun ω _ q => g.att H.2 (g.inp q) (fun t =>
      (GG ω H.1 ((g.words ω.2.1 q).1, (g.words ω.2.1 q).2, g.dg H.2 (g.inp q), t)).1, ()))
    (fun s _ => s) (fun l q _ => q :: l)
    (fun l ω ω' => ∀ q ∈ l, ω.1 (g.name q, g.o q, g.dg H.2 (g.inp q)) = ω'.1 (g.name q, g.o q, g.dg H.2 (g.inp q)))
    (fun _ => True) ⟨fun _ _ _ _ r => ⟨r, rfl⟩, fun l q _ ω ω' r => ⟨fun q' m => r q' (List.mem_cons_of_mem _ m),
      by simp only [r q List.mem_cons_self]⟩⟩ (fun _ _ n => (n trivial).elim)
    (P' := Nat.card (NS ⊕ NF) * (Nat.card Wd : ℝ)⁻¹) P0 (by positivity) (fun l p _ => ?_)
    (fun l q _ => condLe_fst (fun _ _ _ _ _ => rfl) fun a => Pr_fstS fun U => ?_) g.A [] g.ψ h1
    (bud_map (fun _ => ()) (fun _ _ => rfl) (fun _ _ _ => rfl) _ [] _ _ _ _ (budFree _ _ _ _ _ _ _ _ _ b))
  · refine le_trans (le_of_eq ?_) this
    congr 2
    · rw [E_unif_prod]
      refine E_congr _ fun Φ => ?_
      simp only [E_const]
      exact (val_short N _ _ (fun _ _ => rfl) _ g.A [] g.ψ d T C N (by simp) b).symm
    · exact E_congr _ fun ω => (val_short N _ _ (fun l le => if_pos le) _ g.A [] g.ψ d T C N (by simp) b).symm
  · by_cases c : l.length ≤ N
    · simp only [if_pos c]
      refine (g.pt_cond hL H l p _).imp (fun _ h => h) (le_trans ?_ hP)
      have : (l.length : ℝ) ≤ N := by exact_mod_cast c
      gcongr
    · intro φ φ0 _; simp only [if_neg c, ne_eq, not_true, if_false, E_const]
      exact mul_nonneg P0 (E_nonneg _ φ0)
  · refine le_trans (Pr_mono _ fun κ _ h => ?_)
      (g.rom.G_req (fun i t => ((a i).1 t, U (i, t))) H.1 q (g.dg H.2 (g.inp q)))
    intro e; apply h
    exact congrArg (g.rom.att H.2 (g.inp q)) e
end IRom
end MaskedHiding
