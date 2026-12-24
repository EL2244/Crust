import Vrf.Transparency.Quantum.Proof.Simulate
import Vrf.Transparency.Main.Privacy
/-! # The two rounds of steps, and Theorem 2 -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Function Labelling
variable {G X U Y Key Pub Z P K S α β τ ω : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
  (L : Labelling R U Y Key Pub) {rel : S → Key × Key → Prop} {pubs : S → List Pub} {sup : X → U → Prop}
  (Γ : System rel V P K) (T : Tester S (Key × Key) P V)
theorem twin_pr {Q : Type} {A : Q → Type} {p q : Prog Q A Prop} (h : Twin Eq p q) (W : Env Q A) : W.Pr p = W.Pr q := by
  simpa using (h.mono (Rel' := fun a b => id a ↔ id b) fun _ _ e => e ▸ .rfl).pr_eq W
theorem asking_last (flag : Prop) : asking (N := N) false N flag = asking false N False := by
  simp only [asking, plan, Plan.mk.injEq, and_true]
  funext j l
  have : source false N j l ≠ .oracle := fun o => absurd (oracle_eq o) j.2.ne
  simp [this]
/-- The world after the first round, as a game of the family. -/
theorem late_twin {F : Front R X U Y Key Pub V P S N α} {Po} (hF : Orderly L rel pubs sup Po F) :
    Twin Eq (late L T F) (Prod.fst <$> play L rel false N False (tested T) (T.start, []) F) := by
  have := teller_ideal L T false N hF
  rwa [play, asking_last] at this
theorem fresh_play (two t) {F : Front R X U Y Key Pub V P S N Prop} {Po} (hF : Orderly L rel pubs sup Po F) (W : Env _ (Hashes R X U V)) :
    fresh L W t (teller L T two t F) = W.Pr (Prod.fst <$> play L rel two t False (tested T) (T.start, []) F) -
      W.Pr (Prod.fst <$> play L rel two t True (tested T) (T.start, []) F) := by
  rw [fresh, twin_pr (teller_real L T two t hF), twin_pr (teller_ideal L T two t hF)]
theorem chain {F : Front R X U Y Key Pub V P S N Prop} {Po} (hF : Orderly L rel pubs sup Po F) (W : Env _ (Hashes R X U V)) :
    |W.Pr (Prod.fst <$> play L rel false 0 False (tested T) (T.start, []) F) - W.Pr (late L T F)| ≤
      ∑ t : Fin N, |fresh L W t (teller L T false t F)| := by
  let H (t : ℕ) := W.Pr (Prod.fst <$> play L rel false t False (tested T) (T.start, []) F)
  simp only [fresh_play L T _ _ hF, twin_pr (late_twin L T hF), play, asking_succ]
  rw [Fin.sum_univ_eq_sum_range fun t => |H t - H (t + 1)|]
  simpa [Real.dist_eq] using dist_le_range_sum_dist H N
theorem late_map (f : α → β) (F : Front R X U Y Key Pub V P S N α) : late L T (f <$> F) = f <$> late L T F := by
  simp [late, teller]
theorem real_map (f : α → β) (F : Front R X U Y Key Pub V P S N α) : L.real Γ (f <$> F) = f <$> L.real Γ F := by simp [real]
section
variable (E : Env G R) (νX : X → PMF U) (E₀ : Env Z V) (hs : ∀ x, ∀ u ∈ (νX x).support, sup x u) (pins : Pins L rel pubs)
  {F : Front R X U Y Key Pub V P S N Prop} {Po} (hF : Orderly L rel pubs sup Po F) (keep : Bool)
include hs pins hF
/-- **The first round,** for any front that keeps to the order. -/
theorem first_round : let W := world E νX E₀
    |W.Pr (L.real Γ (stored keep F)) - W.Pr (late L T (stored keep F))| ≤
      max (gap Γ T W (only rel) (kept keep (asker L pubs F))) (gap Γ T W (only rel) (kept keep (asker L pubs (Not <$> F)))) +
      doubles L.opens W (namer L Γ pubs keep F) + ∑ t : Fin N, |fresh L W t (teller L T false t (stored keep F))| := by
  intro W
  have a := simulate_all L Γ T E νX E₀ hs pins hF keep
  have b := simulate_all L Γ T E νX E₀ hs pins (F := Not <$> F) (Po := fun _ _ => True) (.map (hF.mono fun _ _ _ => trivial)) keep
  have c := abs_le.1 (chain L T (orderly_stored L rel hF keep) W)
  have n : namer L Γ pubs keep (Not <$> F) = namer L Γ pubs keep F := by
    simp only [namer, noting, serve_map, stored_map, real_map, Functor.map_map]
  rw [n, stored_map, real_map, play, game_map, Functor.map_map, Env.pr_not,
    show (fun r => ¬ r.1) <$> L.game _ _ _ _ (stored keep F) = Not <$> Prod.fst <$> _ from (Functor.map_map ..).symm, Env.pr_not] at b
  have l := le_max_left (gap Γ T W (only rel) (kept keep (asker L pubs F))) (gap Γ T W (only rel) (kept keep (asker L pubs (Not <$> F))))
  have r := le_max_right (gap Γ T W (only rel) (kept keep (asker L pubs F))) (gap Γ T W (only rel) (kept keep (asker L pubs (Not <$> F))))
  rw [abs_le]; constructor <;> linarith [c.1, c.2]
end
/-- The key of `t` is withheld. -/
theorem switch (t : Fin N) {F : Front R X U Y Key Pub V P S N Prop} (hF : Orderly L rel pubs sup (fun a m => t ∈ m.stolen → ¬ a) F)
    (lo : Low V S (Key × Key) P τ) (s : τ) (W : Env _ (Hashes R X U V)) :
    W.Pr (Prod.fst <$> play L rel false N False lo s F) = W.Pr (Prod.fst <$> play L rel true t False lo s F) := by
  have same c u : step (X := X) (N := N) L rel false N False lo c u = step L rel true t False lo c u ∨ c = .key t := by
    have i (j : Fin N) l : (asking false N False).ideal j l = (asking true t False).ideal j l := propext ((plan_last j l).trans (plan_two t j l).symm)
    rcases c with ((c | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩)
    case key =>
      by_cases e : j = t
      · exact .inr (by rw [e])
      · exact .inl (by simp [uni, keyOf, asking, plan, Fin.val_inj, e])
    all_goals refine .inl ?_
    case pub => simp only [uni, pubOf, i, ask_mark]
    case label => simp only [uni, labelOf, i]
    all_goals rfl
  have stay (c : Back ((G ⊕ X) ⊕ Z) X S N) (m : Rec X U Y Pub N) (r : c.Reply (Hashes R X U V) Y Key Pub P) (h : t ∈ m.stolen) :
      t ∈ (Rec.next c m r).stolen := by
    rcases c with (((c | c) | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp [Rec.next, h]
  apply le_antisymm <;>
    refine (Order.Keeps.below (Inv := fun _ u u' => u = u') (Dead := fun m _ => t ∈ m.stolen) (fun c m u _ _ e => ?_)
      (fun c m _ _ d => leaves_mono (Hop.leaves_true _) fun r _ => stay c m _ d) (fun _ _ _ _ _ _ => id) (fun _ _ _ h d => h d) hF rfl).pr W <;>
    subst e <;> refine (same c u).imp (fun e => ?_) (by rintro rfl; exact List.mem_cons_self)
  all_goals unfold step at e; rw [e]; exact (Twin.refl _).mono fun _ _ e => e ▸ ⟨rfl, rfl⟩
theorem says_pins : Pins L L.rel Says.pubs := by
  rintro (⟨p, l⟩ | ⟨p, p', l⟩) ⟨k, k'⟩ ⟨j, j'⟩ h h' n
  · obtain rfl : k = j := by_contra fun e => n p (by simp [Says.pubs]) ⟨k, j, e, h.1, h'.1⟩
    exact Prod.ext rfl (h.2.1.trans h'.2.1.symm)
  · exact Prod.ext (by_contra fun e => n p (by simp [Says.pubs]) ⟨k, j, e, h.1, h'.1⟩)
      (by_contra fun e => n p' (by simp [Says.pubs]) ⟨k', j', e, h.2.1, h'.2.1⟩)
theorem bits_stored [NeZero N] (two t flag) (o : Option (Fin N)) (ha : ∀ t' ∈ o, (asking two t flag).ideal t' false ∧ ∀ j : Fin N, (asking two t flag).ideal j true)
    (cut) (keep) (lo : Low V (Says U Y Pub) (Key × Key) P τ) (s : τ) (A : Attacker R X U Y Key Pub V P N) (W : Env _ (Hashes R X U V)) :
    W.Pr (Prod.fst <$> play L L.rel two t flag lo s (stored keep ((fun r => r.1 ∧ r.2 = o) <$> run cut false A))) =
      W.Pr (Prod.fst <$> play L L.rel two t flag lo s (stored keep ((fun r => r.1 ∧ r.2 = o) <$> run cut true A))) := by
  cases keep
  · exact L.bits_eq _ o ha cut _ _ _ A _ W
  · rw [play_stored, play_stored]; exact L.bits_eq _ o ha cut _ _ _ A _ W

theorem privacy : QPrivacy := by
  intro G X U Y Key Pub Z P K R V N _ L Γ T keep cut E νX E₀ A W F hcut
  have ord b := run_orderly L cut hcut b A
  have one b := first_round L Γ T E νX E₀ (fun _ _ _ => trivial) (says_pins L) (F := Prod.fst <$> run cut b A)
    (Po := fun _ _ => True) (Order.Keeps.map ((ord b).mono fun _ _ _ => trivial)) keep
  have n b : namer L Γ Says.pubs keep (Prod.fst <$> run cut b A) = namer L Γ Says.pubs keep (run cut b A) := by
    simp only [namer, noting, serve_map, stored_map, real_map, Functor.map_map]
  have ordt b (o : Option (Fin N)) : Orderly L L.rel Says.pubs (fun _ _ => True) (fun a m => ∀ t ∈ o, t ∈ m.stolen → ¬ a)
      (stored keep ((fun r => r.1 ∧ r.2 = o) <$> run cut b A)) :=
    orderly_stored L _ (Order.Keeps.map ((ord b).mono fun _ _ h t e m a => h t m (a.2.trans e))) keep
  have split b : W.Pr (late L T (Prod.fst <$> F b)) = W.Pr (late L T ((fun r => r.1 ∧ r.2 = none) <$> F b)) +
      ∑ t, W.Pr (late L T ((fun r => r.1 ∧ r.2 = some t) <$> F b)) := by
    simp only [late_map]; rw [pr_split W _ Prod.fst Prod.snd, Fintype.sum_option]
  have none : W.Pr (late L T ((fun r => r.1 ∧ r.2 = none) <$> F false)) = W.Pr (late L T ((fun r => r.1 ∧ r.2 = none) <$> F true)) := by
    simp only [F, ← stored_map, fun b => twin_pr (late_twin L T (ordt b Option.none)) W]
    exact bits_stored L _ _ _ _ (by simp) cut keep _ _ A W
  have two (t : Fin N) : |W.Pr (late L T ((fun r => r.1 ∧ r.2 = some t) <$> F false)) - W.Pr (late L T ((fun r => r.1 ∧ r.2 = some t) <$> F true))| ≤
      ∑ b, |fresh L W t (teller L T true t ((fun r => r.1 ∧ r.2 = some t) <$> F b))| := by
    have o b := (ordt b (some t)).mono fun a m h => h t rfl
    have e := bits_stored L true t True (some t) (by simp [asking, plan, source]) cut keep (tested T) (T.start, []) A W
    simp only [F, ← stored_map, fun b => twin_pr (late_twin L T (o b)) W, fun b => fresh_play L T true t (o b), Fintype.sum_bool]
    rw [switch L t (o false), switch L t (o true), ← e, add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_comm _ _).le _)
  have sum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s := Finset.univ) fun t _ => two t)
  have a := one false
  have b := one true
  simp only [stored_map, n, Functor.map_map] at a b
  have a' := split false
  have b' := split true
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Fintype.sum_bool, Bool.false_eq_true, false_imp_iff, and_true,
    forall_const] at sum a b ⊢
  rw [abs_le] at sum a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2, sum.1, sum.2]
end Vrf.Transparency.Post
