import Vrf.Transparency.Proof.Bits
/-! # Privacy under rotation -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Core Function Labelling

theorem pr_split {Q ι α : Type} {A : Q → Type} [Fintype ι] (E : Env Q A) (p : Prog Q A α) (f : α → Prop) (g : α → ι) :
    E.Pr (f <$> p) = ∑ i, E.Pr ((fun a => f a ∧ g a = i) <$> p) := by
  simp only [Env.Pr, Env.law_map, ← mean_ind_true, mean_map]
  rw [← ENNReal.toReal_sum fun i _ => mean_ind_ne_top _ _, ← mean_sum]
  refine congrArg _ (mean_congr _ fun a _ => ?_)
  rw [Finset.sum_eq_single (g a) (fun i _ n => ind_neg fun h => n h.2.symm) (by simp)]
  simp

theorem privacy : Privacy := by
  intro G X U Y Key Pub Z P K R V N _ L Γ read cut E νX ν ε εs g np nv ns q n A h1 law hid hr hcut stray fit
  set W := world E νX ν with hW
  have ord b := run_orderly L cut hcut b A
  have fits b {β : Type} (f : _ → β) : Front.Fits (f <$> run cut b A) q n := ⟨Law.calls_map.2 (fit b).1, Law.calls_map.2 (fit b).2⟩
  have one b := L.first_round Γ E νX ν h1 law hid hr (fun _ _ _ => trivial) stray (F := Prod.fst <$> run cut b A)
    (Post := fun _ _ => True) (Order.Keeps.map ((ord b).mono fun _ _ _ => trivial)) (fits b _)
  have two b (t : Fin N) := L.second_round Γ E νX ν h1 law hid hr (fun _ _ _ => trivial) stray
    (F := (fun r => r.1 ∧ r.2 = some t) <$> run cut b A) t (Order.Keeps.map ((ord b).mono fun _ _ h m e => h t m e.2)) (fits b _)
  have amap b {β : Type} (f : _ → β) : L.allIdeal Γ (f <$> run cut b A) = f <$> L.allIdeal Γ (run cut b A) := by
    simp [allIdeal, System.ideal_map]
  have split b : W.Pr (L.allIdeal Γ (Prod.fst <$> run cut b A)) = W.Pr (L.allIdeal Γ ((fun r => r.1 ∧ r.2 = none) <$> run cut b A)) +
      ∑ t, W.Pr (L.allIdeal Γ ((fun r => r.1 ∧ r.2 = some t) <$> run cut b A)) := by
    simp only [amap]; rw [pr_split W _ Prod.fst Prod.snd, Fintype.sum_option]
  have ideal (F : Front R X U Y Key Pub V P (Says U Y Pub) N Prop) :=
    Twin.pr_eq (A := id) (B := Prod.fst) ((L.allIdeal_twin Γ law.start F).mono fun _ _ e => iff_of_eq e) W
  simp only [id_map] at ideal
  have none : W.Pr (L.allIdeal Γ ((fun r => r.1 ∧ r.2 = none) <$> run cut false A)) =
      W.Pr (L.allIdeal Γ ((fun r => r.1 ∧ r.2 = none) <$> run cut true A)) := by
    rw [ideal, ideal]; exact L.bits_eq _ Option.none nofun cut _ _ _ A _ W
  have step (t : Fin N) : |W.Pr (L.allIdeal Γ ((fun r => r.1 ∧ r.2 = some t) <$> run cut false A)) -
      W.Pr (L.allIdeal Γ ((fun r => r.1 ∧ r.2 = some t) <$> run cut true A))| ≤ 2 * ε (q + n * max np ns) n + 2 * εs +
      ∑ b, ∑ test, |L.fresh W t (L.teller Γ read Says.pubs true test t ((fun r => r.1 ∧ r.2 = some t) <$> run cut b A))| := by
    have e := L.bits_eq (Γ := Γ) (plan true t True) (some t) (by simp [plan, source]) cut false true (sim Γ False) A (Γ.first, []) W
    have a := two false t
    have b := two true t
    rw [← hW, abs_le] at a b
    rw [Fintype.sum_bool, abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  have sum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s := Finset.univ) fun t _ => step t)
  have a := one false
  have b := one true
  rw [← hW, split] at a b
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fintype.sum_bool, Bool.false_eq_true, false_imp_iff, and_true, forall_const] at sum a b ⊢
  rw [abs_le] at sum a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2, sum.1, sum.2]
end Vrf.Transparency
