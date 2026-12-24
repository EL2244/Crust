import Vrf.Ring.Quantum.Proof.Values
import Vrf.Qrom.Proof.Normal.Worlds
/-! # Parts 1 and 2, table by table -/
noncomputable section
namespace Vrf.Ring.Owned
open Vrf.Ring.Scheme
open Common Classical Function Vrf.Ideal Vrf.Nizk Vrf.Qrom
open Vrf.Vole (val val_bind val_pure val_map val_via val_call val_ite val_ask val_ret noDraw_bind noDraw_map noDraw_via noDraw_ite fixed_eq_val)
open Quantum (Tabled)
open scoped ENNReal
theorem law_three {Q : Type} {R : Q → Type} {E : Env Q R} (hE : Tabled E all) {p p₁ p₂ p₃ : Prog Q R Prop}
    (h : ∀ g, fixed g p True ≤ fixed g p₁ True + fixed g p₂ True + fixed g p₃ True) :
    E.law p True ≤ E.law p₁ True + E.law p₂ True + E.law p₃ True := by
  have t (p : PMF Prop) := p.apply_ne_top True
  have a := ENNReal.add_ne_top.2 ⟨t (E.law p₁), t (E.law p₂)⟩
  refine (ENNReal.toReal_le_toReal (t _) (ENNReal.add_ne_top.2 ⟨a, t _⟩)).1 ?_
  rw [ENNReal.toReal_add a (t _), ENNReal.toReal_add (t _) (t _)]
  exact Normal.mix_three hE h
section
variable {W : Ideal.World} {K X M V Y N B α : Type} {S : Scheme W K X M V} (L : S.Listed) [Fintype Y] [Nonempty Y] (E₀ : Env S.Z S.RZ)
theorem master {Q : Type} {R : Q → Type} {E : Env Q R} (hE : Tabled E all) (r : W.Ω → (c : _) → Prog Q R (S.Hashes Y c))
    (pl : ∀ ω c, NoDraw (r ω c)) (law : ∀ ω (p : Prog _ _ Prop), (side E₀).law (p.via (drop ω)) = E.law (p.via (r ω)))
    {p p₁ : Prog _ (S.Hashes Y) Prop} {p₂ : W.Ω → Prog _ (S.Hashes Y) Prop} {p₃ : W.Ω → Prog Q R Prop}
    (h : ∀ ω g, let G := fun c => val g (r ω c); fixed G p True ≤ fixed g (p₃ ω) True + fixed G p₁ True + fixed G (p₂ ω) True) :
    (S.upon E₀ Y).Pr p ≤ ((W.μ.bind fun ω => E.law (p₃ ω)) True).toReal + (S.upon E₀ Y).Pr p₁ +
      chanceBy W (side E₀) fun ω => (p₂ ω).via toSide := by
  have t (p : PMF Prop) := p.apply_ne_top True
  rw [chanceBy_eq, Env.Pr, Env.Pr, upon_law, upon_law, ← ENNReal.toReal_add (t _) (t _),
    ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨t _, t _⟩) (t _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨t _, t _⟩, t _⟩) ?_
  simp only [← mean_ind_true, mean_bind, ← mean_add]
  refine mean_mono _ fun ω _ => ?_
  simp only [mean_ind_true, law]
  refine law_three hE fun g => ?_
  simpa only [Math.fixed_via g _ _ fun c => fixed_eq_val g (pl ω c)] using h ω g
omit [Fintype Y] [Nonempty Y] in
theorem drop_plain (ω c) : NoDraw (drop (S := S) (Y := Y) ω c) := by rcases c with (z | z) | a <;> first | trivial | exact fun _ => trivial
variable [Fintype K] [Nonempty K]
theorem lies_eq (u₀) (A : Prog _ (S.Hashes Y) (List (L.vrf Y).Claim)) : S.lies (outerHash X V Y) E₀ (L.liar u₀ A) =
    (S.upon E₀ Y).Pr (A >>= fun l => up (L.pick u₀ l) >>= lieTest Y) := by
  rw [Env.Pr, ← wide_law, lies, System.sound, Env.Pr, Listed.liar, ← LawfulMonad.bind_assoc, via_bind (f := lieTest Y), LawfulMonad.bind_assoc]
  congr 4; funext x
  have a {α} (p : Prog W.Z W.R α) : (up (up p) : Prog _ (S.Hashes Y) α).via toWide = up (up p) := by
    simp only [up, via_via, via_call]; rfl
  have b {α} (p : Prog S.Z S.RZ α) : (up (own p) : Prog _ (S.Hashes Y) α).via toWide = own p := by
    simp only [up, own, via_via, via_call]; rfl
  have c {α β} (p : S.Base α) (f : α → S.Base β) : (up (p >>= f) : Prog _ (S.Hashes Y) β) = up p >>= fun a => up (f a) := via_bind ..
  simp only [lieTest, c, via_bind, a, b, Scheme.full, bind_map_left]
  rfl
omit [Fintype K] [Nonempty K] in
theorem twin_eq (f : α → List (Option X × V)) (A : Prog _ (S.Hashes Y) α) : twin S.F (side E₀) (f <$> A.via toSide) =
    chanceBy W (side E₀) fun ω => ((fun l => Twinned (S := S) ω (f l)) <$> A).via toSide := by
  simp only [twin, via_map, Functor.map_map]; rfl
omit [Fintype Y] [Nonempty Y] in
/-- A bad event that needs a lie or a twin. -/
theorem split (pl : S.Plain) {ω} {G : Table (S.Hashes Y)} (hG : Holds ω G) (u₀) (l : List (L.vrf Y).Claim) (f : List (Option X × V))
    {P P' : Prop} (h : ¬ L.Lie ω G l → ¬ Twinned (S := S) ω f → P → P') :
    ind P ≤ ind P' + mean (fixed G (up (L.pick u₀ l) >>= lieTest Y)) ind + ind (Twinned (S := S) ω f) := by
  rw [fixed_eq_val G (noDraw_bind (plain_up (L.pick_plain pl ..)) (lieTest_plain pl)), mean_pure, val_bind]
  by_cases a : L.Lie ω G l
  · exact (ind_le_one _).trans ((ind_pos (L.pick_val hG u₀ a)).ge.trans (le_add_right le_add_self))
  by_cases b : Twinned (S := S) ω f
  · exact (ind_le_one _).trans ((ind_pos b).ge.trans le_add_self)
  exact le_add_right (le_add_right (ind_mono (h a b)))
theorem one_bound (tb : Tabled E₀ all) (pl : S.Plain) (u₀) (A : Prog _ (S.Hashes Y) (List (L.vrf Y).Claim))
    {last : List (L.vrf Y).Claim → Prog _ (S.Hashes Y) Prop} {P : Table (S.Hashes Y) → List (L.vrf Y).Claim → Prop}
    (e : ∀ G l, fixed G (last l) = .pure (P G l))
    (h : ∀ ω G l, Holds ω G → ¬ L.Lie ω G l → ¬ Twinned (S := S) ω (L.rings l) → ¬ P G l) :
    (S.upon E₀ Y).Pr (A >>= last) ≤ S.lies (outerHash X V Y) E₀ (L.liar u₀ A) + twin S.F (side E₀) (L.keysOf A) := by
  rw [lies_eq, Listed.keysOf, twin_eq]
  refine (master E₀ (side_tabled E₀ tb) drop drop_plain (fun _ _ => rfl) (p₃ := fun _ => pure False) fun ω g => ?_).trans_eq
    (congrArg₂ (· + ·) (add_eq_right.2 (by simp only [Env.law_pure]; simp)) rfl)
  simp only [Math.fixed_seq (p := A), Math.fixed_map, ← mean_ind_true, mean_bind, mean_map, Math.fixed_pure, mean_pure, ind_false,
    zero_add, ← mean_add, e]
  refine mean_mono _ fun l _ => ?_
  simpa only [ind_false, zero_add] using split L pl (ω := ω) (G := fun c => val g (drop ω c)) rfl u₀ l _ (P' := False) fun a b => h ω (fun c => val g (drop ω c)) l rfl a b
end
theorem qUnique : QUnique := by
  intro W K X M V Y _ _ _ _ ⟨S, L, E₀, rd, pl, tb⟩ u₀ A
  have ck := L.check_plain (Y := Y) pl
  have tr := (S.truth Y pl.F).plain
  refine ⟨one_bound L E₀ tb pl u₀ (A ()) (P := fun G l => ∃ c ∈ l, val G ((L.vrf Y).check c) ≠ none ∧
      ¬ ∃ k ∈ c.1, val G ((L.vrf Y).check c) = val G ((S.truth Y pl.F).at' k c.2.1)) (fun G l => Math.fixed_anyOf G _ _ l fun c _ => ?_) ?_,
    one_bound L E₀ tb pl u₀ (A ()) (P := fun G l => (∃ x, ∀ c ∈ l, c.2.1 = x) ∧ (l.flatMap (·.1)).toFinset.card <
      ((l.map fun c => val G ((L.vrf Y).check c)).filterMap id).toFinset.card) (fun G l => ?_) ?_⟩
  · rw [Math.fixed_seq, fixed_eq_val G (ck c), PMF.pure_bind, Math.fixed_seq, Math.fixed_anyOf G _
      (fun k => val G ((L.vrf Y).check c) = val G ((S.truth Y pl.F).at' k c.2.1)) _ fun k _ => by
        rw [Math.fixed_map, fixed_eq_val G (tr ..), PMF.pure_map], PMF.pure_bind]; rfl
  · rintro ω G l hG a b ⟨c, hc, some', no⟩
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 some'
    obtain ⟨k, m, rfl, m₀, -⟩ := L.keyed hG rd a hc hy
    refine no ⟨_, m, ?_⟩
    rw [truth_val hG, chosen_of b m₀, hy]; rfl
  · rw [Math.fixed_seq, Math.fixed_mapM G _ _ l fun c _ => fixed_eq_val G (ck c), PMF.pure_bind]; rfl
  · rintro ω G l hG a b ⟨⟨x, hx⟩, lt⟩
    refine lt.not_ge (le_trans (Finset.card_le_card (t := ((l.flatMap (·.1)).toFinset.image fun pk =>
      ((S.chosen ω pk).map fun k => G (.inr (x, (S.F k (some x)).val ω))).getD (Classical.arbitrary Y))) fun y hy => ?_) Finset.card_image_le)
    obtain ⟨_, hc, e⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hy)
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
    replace hc := hc'
    obtain ⟨k, m, rfl, m₀, -⟩ := L.keyed hG rd a hc e
    have m' := List.mem_flatMap.2 ⟨c, hc, m⟩
    exact Finset.mem_image.2 ⟨_, List.mem_toFinset.2 m', by rw [chosen_of b m₀, hx c hc]; rfl⟩
end Vrf.Ring.Owned
