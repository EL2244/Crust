import MaskedHiding.InverseHiddenHops
import MaskedHiding.LeafTopQueryBounds
import MaskedHiding.BackwardQueryDefs
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

section first
variable {α : Type} [LinearOrder α] {p p' : α → Prop}
theorem first_iff {a : α} : first p = some a ↔ p a ∧ ∀ b < a, ¬ p b := by
  unfold first; split_ifs with h
  · refine ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg some ?_⟩
    rcases lt_trichotomy h.choose a with c | c | c
    exacts [absurd h.choose_spec.1 (e.2 _ c), c, absurd e.1 (h.choose_spec.2 _ c)]
  · exact ⟨fun e => (by cases e), fun e => absurd ⟨a, e⟩ h⟩
theorem first_none [Finite α] (h : first p = none) (a : α) : ¬ p a := fun ha => by
  obtain ⟨b, hb, m⟩ := (wellFounded_lt (α := α)).has_min {a | p a} ⟨a, ha⟩
  rw [(first_iff (p := p)).mpr ⟨hb, fun c hc k => m c k hc⟩] at h; cases h
theorem first_sub [Finite α] (h1 : ∀ a, p' a → p a) (h2 : ∀ a, first p = some a → p' a) : first p' = first p := by
  rcases e : first p with _ | a
  · rcases e' : first p' with _ | b
    · rfl
    · exact absurd (h1 b (first_spec e')) (first_none e b)
  · exact first_iff.mpr ⟨h2 a e, fun b hb k => (first_iff.mp e).2 b hb (h1 b k)⟩
end first

theorem Pr_mem {α β : Type} (μ : Law α) (S : Finset β) (c : β → α → Prop) {m : ℝ} (h : ∀ b, μ.Pr (c b) ≤ m) :
    (μ.Pr fun a => ∃ b ∈ S, c b a) ≤ S.card * m := by
  refine le_trans ?_ ((sum_le_card_nsmul S _ m fun b _ => h b).trans (le_of_eq (nsmul_eq_mul _ _)))
  simp only [Pr]; rw [← E_sum]
  refine E_mono _ fun a => ?_
  have nn : ∀ b ∈ S, (0 : ℝ) ≤ @ite _ (c b a) (propDecidable _) 1 0 := fun b _ => by split_ifs <;> norm_num
  split_ifs with e
  · obtain ⟨b, hb, e⟩ := e
    have := single_le_sum nn hb
    rwa [if_pos e] at this
  · exact sum_nonneg nn
theorem Pr_or2 {α : Type} (μ : Law α) (p q : α → Prop) : (μ.Pr fun a => p a ∨ q a) ≤ μ.Pr p + μ.Pr q := by
  simp only [Pr]; rw [← E_add]
  exact E_mono _ fun a => by by_cases c : p a <;> by_cases d : q a <;> simp [c, d]
theorem Pr_pt {α : Type} [Finite α] [Nonempty α] (a : α) : ((unif α).Pr fun b => b = a) = (Nat.card α : ℝ)⁻¹ := by
  rw [← w_unif a, w_eq]; rfl

variable {X P0 Nn Val Sn : Type} [LinearOrder Nn] [Fintype Nn] [Finite Val] [Nonempty Val]
omit [LinearOrder Nn] in
theorem line_hit (v : Val) : ((unif (Nn → Val)).Pr fun l => ∃ ν, l ν = v) ≤ Fintype.card Nn * (Nat.card Val : ℝ)⁻¹ := by
  have := Pr_mem (unif (Nn → Val)) univ (fun ν l => l ν = v) (m := (Nat.card Val : ℝ)⁻¹) fun ν => by
    rw [← Pr_pt v]; exact (E_at ν fun b => if b = v then 1 else 0).le
  simpa using this

section rd
variable [LinearOrder (P0 ⊕ X × Nn)]
def rdG (H0 : P0 → Val) (s : (X → Nn → Val) × (X → Option (Nn × Val))) :
    (P0 ⊕ X × Nn) ⊕ Val → Val ⊕ Option (P0 ⊕ X × Nn)
  | .inl p => .inl (rdO H0 vS s p)
  | .inr v => if h : ∃ a : X × Nn, s.2 a.1 = some (a.2, v) then .inr (some (.inr h.choose))
      else ext (tabH H0 s.1) (.inr v)
def dep : (P0 ⊕ X × Nn) ⊕ Val → Val ⊕ Option (P0 ⊕ X × Nn) → Option X
  | .inl (.inr a), _ => some a.1
  | .inr _, .inr (some (.inr a)) => some a.1
  | _, _ => none

variable [Finite P0] [Fintype X] [Fintype (Nn → Val)]
theorem sens_G (H0 : P0 → Val) (L : X → Option (Nn × Val)) (p) : Sens (fun O => rdG H0 (O, L) p)
    (fun a => (dep p a).toFinset) (Fintype.card Nn * (Nat.card Val : ℝ)⁻¹) := by
  intro O z hz
  rcases p with (p | ⟨x, ν⟩) | v
  · simp only [rdG, rdO, Pr, ne_eq, not_true, if_false, E_const]; positivity
  · have : x ≠ z := fun e => hz (by simp [dep, e])
    simp only [rdG, rdO, Pr, Function.update_of_ne this, ne_eq, not_true, if_false, E_const]; positivity
  · refine (Pr_mono _ fun l _ c => ?_).trans (line_hit v)
    by_contra k
    apply c
    simp only [rdG] at hz ⊢
    split_ifs at hz ⊢
    · rfl
    refine congrArg Sum.inr (first_sub (fun a h => ?_) fun a e => ?_)
    · rcases a with a | ⟨x, ν⟩
      · exact h
      · by_cases c : x = z
        · subst c; exact absurd ⟨ν, by simpa [tabH, rdO, vR] using h⟩ k
        · simpa [tabH, rdO, vR, c] using h
    · have h := first_spec e
      rcases a with a | ⟨x, ν⟩
      · exact h
      · have c : x ≠ z := fun c => hz (by simp [ext, e, dep, c])
        simpa [tabH, rdO, vR, c] using h

omit [Fintype Nn] [Finite Val] [Nonempty Val] [Finite P0] [Fintype X] [Fintype (Nn → Val)] in
theorem rdG_none (H0 : P0 → Val) (O : X → Nn → Val) : rdG H0 (O, fun _ => none) = ext (tabH H0 O) := by
  funext p; rcases p with (p | ⟨x, ν⟩) | v
  · rfl
  · rfl
  · simp [rdG]
end rd

abbrev Src (X Nn Val : Type) := (X → Nn → Val) × (X → Option (Nn × Val)) × List X
def mg (s : Src X Nn Val) : (X → Nn → Val) × Unit := (fun x => vw (s.2.1 x) (s.1 x), ())
def mv (s : Src X Nn Val) (h : X → Option Val) (w : Val) (z : X) : Option Val := if z ∈ s.2.2 then some w else h z
def um (s : Src X Nn Val × (X → Option Val)) : (X → Nn → Val) × (X → Option (Nn × Val)) :=
  (fun x => vw ((s.1.2.1 x).map fun a => (a.1, (s.2 x).getD a.2)) (s.1.1 x), s.1.2.1)
def hitB {Pt : Type} (h : X → Option Val) (p : Pt ⊕ Val) : Prop := ∃ x v, p = .inr v ∧ h x = some v
def GoodS (H0 : P0 → Val) (ps : Val → Prop) (S S' : Finset Val) (s : Src X Nn Val) : Prop :=
  (∀ x a, s.2.1 x = some a → a.2 ∈ S' ∧ ∀ p, tabH H0 (mg s).1 p = a.2 → p = .inr (x, a.1)) ∧
  ∀ p, ps (tabH H0 (mg s).1 p) → tabH H0 (mg s).1 p ∈ S
def GoodI (H0 : P0 → Val) (ps : Val → Prop) (c0 : ℕ) (s : Src X Nn Val) (r : ℕ) : Prop :=
  ∃ S S' : Finset Val, S.card ≤ c0 + r * Fintype.card Nn ∧ S'.card ≤ r ∧ GoodS H0 ps S S' s

omit [LinearOrder Nn] [Fintype Nn] [Finite Val] [Nonempty Val] in
theorem vw_vw (o : Option (Nn × Val)) (g : Nn × Val → Val) (l : Nn → Val) :
    vw o (vw (o.map fun a => (a.1, g a)) l) = vw o l := by cases o <;> simp [vw]

theorem rd_good [LinearOrder (P0 ⊕ X × Nn)] (H0 : P0 → Val) (ps c0) (s : Src X Nn Val) (r h p)
    (hg : GoodI H0 ps c0 s r) (hh : ¬ hitB h p) : rdG H0 (um (s, h)) p = ext (tabH H0 (mg s).1) p := by
  obtain ⟨S, S', -, -, hg, -⟩ := hg
  rcases p with (p | ⟨x, ν⟩) | v
  · rfl
  · simp only [rdG, rdO, vS, um, vw_vw]; rfl
  · simp only [rdG]
    split_ifs with c
    · have e : s.2.1 c.choose.1 = some (c.choose.2, v) := c.choose_spec
      refine congrArg Sum.inr (first_iff.mpr ⟨?_, fun b hb k => hb.ne ((hg _ _ e).2 b k)⟩).symm
      show vw (s.2.1 c.choose.1) (s.1 c.choose.1) c.choose.2 = v
      rw [e]; simp [vw]
    · refine congrArg (fun q => Sum.inr (first q)) (funext fun p => ?_)
      rcases p with p | ⟨x, ν⟩
      · rfl
      simp only [tabH, rdO, vR, um, mg]
      rcases e : s.2.1 x with _ | ⟨ν0, y⟩
      · rfl
      by_cases k : ν = ν0
      · subst k
        have n1 : y ≠ v := fun k => c ⟨(x, ν), k ▸ e⟩
        have n2 : (h x).getD y ≠ v := by
          rcases e2 : h x with _ | w
          · exact n1
          · exact fun k => hh ⟨x, v, rfl, by rw [e2, ← k]; rfl⟩
        simp [vw, n1, n2]
      · simp [vw, k]

variable (cap : Nn → Prop) (ps : Val → Prop)
def srch (l : Nn → Val) : Option (Nn × Val) := (first fun ν => cap ν ∧ ps (l ν)).map fun ν => (ν, l ν)
def BadL (S S' : Finset Val) (l : Nn → Val) : Prop :=
  (∃ a, srch cap ps l = some a ∧ (a.2 ∈ S ∨ ∃ ν ≠ a.1, l ν = a.2)) ∨ ∃ v ∈ S', ∃ ν, l ν = v

omit [Fintype Nn] [Finite Val] [Nonempty Val] in
theorem vw_srch (l : Nn → Val) : vw (srch cap ps l) l = l := by
  unfold srch; cases (first fun ν => cap ν ∧ ps (l ν)) <;> simp [vw]

theorem good_step (H0 : P0 → Val) {S S'} {s : Src X Nn Val} (hg : GoodS H0 ps S S' s) (x l la)
    (hb : ¬ BadL cap ps S S' l) :
    GoodS H0 ps (S ∪ univ.image l) (S' ∪ ((srch cap ps l).map Prod.snd).toFinset)
      (Function.update s.1 x l, Function.update s.2.1 x (srch cap ps l), la) := by
  have tb : ∀ p, (∃ ν, p = .inr (x, ν) ∧ tabH H0 (mg (Function.update s.1 x l,
      Function.update s.2.1 x (srch cap ps l), la)).1 p = l ν) ∨ tabH H0 (mg (Function.update s.1 x l,
      Function.update s.2.1 x (srch cap ps l), la)).1 p = tabH H0 (mg s).1 p := fun p => by
    rcases p with p | ⟨z, ν⟩
    · exact Or.inr rfl
    · by_cases c : z = x
      · subst c; exact Or.inl ⟨ν, rfl, by simp only [tabH, rdO, vR, mg, Function.update_self, vw_srch]⟩
      · exact Or.inr (by simp only [tabH, rdO, vR, mg, Function.update_of_ne c])
  refine ⟨fun z a e => ?_, fun p hp => ?_⟩
  · by_cases c : z = x
    · subst c
      simp only [Function.update_self] at e
      refine ⟨mem_union_right _ (by simp [e]), fun p hp => ?_⟩
      rcases tb p with ⟨ν, rfl, k⟩ | k
      · by_contra n
        exact hb (Or.inl ⟨a, e, Or.inr ⟨ν, fun q => n (by rw [q]), k.symm.trans hp⟩⟩)
      · obtain ⟨ν, e', rfl⟩ := Option.map_eq_some_iff.mp e
        rw [k] at hp
        exact absurd (Or.inl ⟨_, e, Or.inl (hp ▸ hg.2 p (hp ▸ (first_spec e').2))⟩) hb
    · simp only [Function.update_of_ne c] at e
      refine ⟨mem_union_left _ (hg.1 z a e).1, fun p hp => ?_⟩
      rcases tb p with ⟨ν, rfl, k⟩ | k
      · exact absurd (Or.inr ⟨_, (hg.1 z a e).1, ν, k.symm.trans hp⟩) hb
      · exact (hg.1 z a e).2 p (k.symm.trans hp)
  · rcases tb p with ⟨ν, rfl, k⟩ | k
    · rw [k]; exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
    · rw [k] at hp ⊢; exact mem_union_left _ (hg.2 p hp)

theorem star_pt [Nonempty {y // ps y}] (v : Val) :
    ((unif {y // ps y}).Pr fun y => y.1 = v) ≤ (Nat.card {y // ps y} : ℝ)⁻¹ := by
  by_cases c : ps v
  · exact (Pr_mono _ fun y _ e => Subtype.ext e).trans (Pr_pt (⟨v, c⟩ : {y // ps y})).le
  · exact (Pr_mono _ fun y _ e => absurd (e ▸ y.2) c).trans (Pr_pt (Classical.arbitrary _)).le

theorem bad_pr [Finite Sn] [Nonempty {y // ps y}] (S S' : Finset Val) (c : Sn) :
    ((unif (Sn → Nn → Val)).Pr fun ρ => BadL cap ps S S' (ρ c)) ≤ (S.card + Fintype.card Nn) *
      (Nat.card {y // ps y} : ℝ)⁻¹ + S'.card * (Fintype.card Nn * (Nat.card Val : ℝ)⁻¹) := by
  refine (Pr_or2 _ _ _).trans (add_le_add ?_ (Pr_mem _ _ _ fun v => le_trans (le_of_eq ?_) (line_hit v)))
  · rw [Pr, ← E_patch cap ps c, E_comm]
    refine E_le _ fun ρ => ?_
    have := Pr_mem (unif {y // ps y}) (S ∪ univ.image (ρ c)) (fun v y => y.1 = v) (star_pt ps)
    refine le_trans (Pr_mono _ (q := fun y => ∃ b ∈ S ∪ univ.image (ρ c), y.1 = b) fun y _ h => ?_) (this.trans ?_)
    · obtain ⟨a, e, h⟩ := h
      simp only [Function.update_self, srch, first_patch _ _ y.2] at e h
      obtain ⟨ν, e', rfl⟩ := Option.map_eq_some_iff.mp e
      simp only [patch, e', vw, Option.map_some, Option.elim_some, Function.update_self] at h
      rcases h with h | ⟨ν', n, h⟩
      · exact ⟨_, mem_union_left _ h, rfl⟩
      · exact ⟨_, mem_union_right _ (mem_image_of_mem _ (mem_univ ν')), by simpa [n] using h.symm⟩
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (card_union_le _ _).trans (add_le_add le_rfl card_image_le)
  · exact E_at c fun l : Nn → Val => @ite _ (∃ ν, l ν = v) (propDecidable _) 1 0

theorem E_patch2 [Finite Sn] [Nonempty {y // ps y}] (c : Sn) (F : {y // ps y} → (Sn → Nn → Val) → ℝ) :
    ((unif {y // ps y}).E fun y => (unif (Sn → Nn → Val)).E fun ρ =>
      F (oldv cap ps y (ρ c)) (Function.update ρ c (patch cap ps y (ρ c))))
      = (unif {y // ps y}).E fun y => (unif (Sn → Nn → Val)).E (F y) := by
  have e : Function.Injective fun p : {y // ps y} × (Sn → Nn → Val) =>
      (oldv cap ps p.1 (p.2 c), Function.update p.2 c (patch cap ps p.1 (p.2 c))) := by
    refine Function.LeftInverse.injective (g := fun p : {y // ps y} × (Sn → Nn → Val) =>
      (oldv cap ps p.1 (p.2 c), Function.update p.2 c (patch cap ps p.1 (p.2 c)))) ?_
    rintro ⟨y, ρ⟩
    simp only [Function.update_self, Function.update_idem]
    have k := first_patch cap ps y.2 (ρ c)
    have k1 : oldv cap ps (oldv cap ps y (ρ c)) (patch cap ps y (ρ c)) = y := by
      apply Subtype.ext
      simp only [oldv, k]
      unfold patch
      rcases (first fun ν => cap ν ∧ ps (ρ c ν)) with _ | ν0 <;> simp [vw]
    have k2 : patch cap ps (oldv cap ps y (ρ c)) (patch cap ps y (ρ c)) = ρ c := by
      conv_lhs => rw [patch, k]
      simp only [oldv]
      unfold patch
      rcases (first fun ν => cap ν ∧ ps (ρ c ν)) with _ | ν0 <;> simp [vw]
    rw [k1, k2, Function.update_eq_self]
  have := E_unif_inj e (fun p => F p.1 p.2)
  rw [E_unif_prod, E_unif_prod] at this
  exact this
end MaskedHiding
