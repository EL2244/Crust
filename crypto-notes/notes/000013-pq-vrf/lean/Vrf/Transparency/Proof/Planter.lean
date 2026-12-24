import Vrf.Transparency.Proof.Sown
import Vrf.Transparency.Proof.Generation
/-! # One generation with planted labels: before the start, and the whole reduction -/
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
noncomputable section
namespace Vrf.Transparency.Alternating
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Function Vrf.Transparency.Random Fintype
open scoped ENNReal
variable {X Z Key S F α ω : Type} {V : Z → Type} [Field F] [Fintype F] [Fintype Key] [Nonempty Key] [Fintype S]
  [Nonempty S] (E : Key → Equiv.Perm F) (ν : (z : Z) → PMF (V z)) (j m : ℕ)

attribute [-instance] instDecidableEqSum
theorem serve_begun (D : Teller (KeyHash S F) (X ⊕ F) F F (Pub S F) V α) (b : Begun S F × Rows X F) :
    D.serve (plantHost j m) (.inr b) = (fun r => (r.1, .inr (b.1, r.2))) <$> D.serve b.1.answer b.2 :=
  (serve_abs (fun t => Sum.inr (b.1, t)) (fun c _ => by cases c <;> rfl) D b.2).symm
theorem serve_begins (c : Tell (Sown X Z S F) (X ⊕ F)) (hc : ∀ x, c ≠ .pass x) (k : _ → Teller (KeyHash S F) (X ⊕ F) F F (Pub S F) V α)
    (l : List S) (T : List ((X ⊕ F) × F)) : (Prog.ask c k).serve (plantHost j m) (.inl (l, T)) = begin j m l T >>= fun b => (Prog.ask c k).serve (plantHost j m) (.inr b) := by
  cases c
  · exact absurd rfl (hc _)
  all_goals simp only [Prog.ask_eq, serve_seq, serve_call, plantHost, bind_assoc]
variable (g : (c : Plant F m) → PMF (c.Reply (m + 1)))
/-- The chance that the reduction accepts. -/
def accepts (D : Teller (KeyHash S F) (X ⊕ F) F F (Pub S F) V Prop) (l : List S) (T : List ((X ⊕ F) × F))
    (t : (Tab (KeyHash S F) × Tab fun _ : X ⊕ F => F) × Tab V) : ℝ≥0∞ :=
  out (hashes keyLaw (own X F) ν) (((fun r => r.1 ∧ ∀ b, r.2 = .inr b → ¬ b.1.failed) <$>
    D.serve (plantHost j m) (.inl (l, T))).via (plants m g)) t ind
theorem accepts_begins (c) (hc : ∀ x, c ≠ .pass x) (k : _ → Teller (KeyHash S F) (X ⊕ F) F F (Pub S F) V Prop) (l T K W) :
    accepts ν j m g (.ask c k) l T ((K, column T), W) = mean (unif S) fun s =>
      if s ∈ l ∨ Clash T then 0 else mean (g _) (after ν j m (.ask c k) g W l T K s) := by
  simp only [accepts, serve_begins j m c hc, begin_eq, bind_assoc, pure_bind, serve_begun, _root_.map_bind, via_bind, via_sample,
    via_call, plants, out_sample, Functor.map_map, via_map, via_serve, out_map]
  refine mean_congr _ fun s _ => ?_
  split_ifs with h
  · simp [begun, h, out]
  · refine mean_congr _ fun w _ => ?_
    rw [after, ← out_serve, out_map]; simp [begun, h]
/-- A bound on the chance of failure, with `q` hashes of keys and `r` hashes of inputs to come. -/
def risk (l : List S) (T : List ((X ⊕ F) × F)) (q r : ℕ) : ℝ≥0∞ :=
  (l.length + q : ℕ) / card S + if Clash T then 1 else ((r * m : ℕ) : ℝ≥0∞) / card F
abbrev keyed' : Tell (Sown X Z S F) (X ⊕ F) → Bool := (· matches .pass (.inl (.inl _)))
theorem step (c : Sown X Z S F) {l : List S} {T : List ((X ⊕ F) × F)} {K} (W : Tab V) (tidy : Tidy l T K) {q r : ℕ}
    (len : T.length + r ≤ m) (hq : (keyed' (.pass c)).toNat ≤ q) (hr : (marked (.pass c)).toNat ≤ r)
    (new : ∀ u, c = .inl (.inr (.inr u)) → .inr u ∈ T.map (·.1) ∨ ∀ x, .inl x ∈ T.map (·.1) → ∃ v ≠ u, (.inl x, v) ∈ T) :
    (∀ a ∈ (hashes keyLaw (own X F) ν c ((K, column T), W)).support, a.2.1.2 = column (seen c a.1 T) ∧
      Tidy (seeds c l) (seen c a.1 T) a.2.1.1 ∧ (seen c a.1 T).length + (r - (marked (.pass c)).toNat) ≤ m) ∧
    mean (hashes keyLaw (own X F) ν c ((K, column T), W)) (fun a => risk m (seeds c l) (seen c a.1 T) (q - (keyed' (.pass c)).toNat)
      (r - (marked (.pass c)).toNat)) ≤ risk m l T q r := by
  rcases c with (c | x) | z
  · have e : (seeds (X := X ⊕ F) (Z := Z) (.inl (.inl c)) l).length + (q - 1) = l.length + q := by
      cases c <;> simp [seeds] at hq ⊢ <;> omega
    refine ⟨fun a ha => ?_, mean_le _ fun a _ => by simp [risk, seen, e]⟩
    obtain ⟨a, ha', rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    refine ⟨rfl, ⟨tidy.same, tidy.own, fun b s n => ?_⟩, len⟩
    have f := tidy.fresh b s fun h => n (by cases c <;> simp [seeds, h])
    rcases e : K c with _ | v
    · simp only [ro_none _ e, PMF.mem_support_map_iff] at ha'
      obtain ⟨v, -, rfl⟩ := ha'
      refine ⟨(update_of_ne ?_ ..).trans f.1, fun c' => (update_of_ne ?_ ..).trans (f.2 c')⟩ <;> rintro rfl <;> simp [seeds] at n
    · simp only [ro_some _ e, PMF.mem_support_pure_iff] at ha'; subst ha'; exact f
  swap
  · refine ⟨fun a ha => ?_, mean_le _ fun a _ => by simp [risk, seen, seeds]⟩
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    exact ⟨rfl, tidy, len⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r from hr)
  have old v (h : (x, v) ∈ T ∨ column T x = none) (o : ∀ u, x = .inr u → v = u) : Tidy l ((x, v) :: T) K := by
    refine ⟨List.forall_mem_cons.2 ⟨by simp [column_cons], fun a ha => ?_⟩, fun u w h => ?_, tidy.fresh⟩
    · rw [column_cons]; by_cases e : a.1 = x
      · subst e; rw [update_self, ← tidy.same a ha]
        exact h.elim (fun h => (tidy.same _ h).symm) fun h => nomatch h.symm.trans (tidy.same a ha)
      · rw [update_of_ne e]; exact tidy.same a ha
    · rcases List.mem_cons.1 h with h | h
      · cases h; exact o u rfl
      · exact tidy.own u w h
  have clash v (h : Clash ((x, v) :: T)) : Clash T ∨ ∃ a ∈ T, a.1 ≠ x ∧ a.2 = v := by
    simp only [Clash, List.mem_cons] at h
    obtain ⟨a, rfl | ha, b, rfl | hb, ne, e⟩ := h
    exacts [absurd rfl ne, .inr ⟨b, hb, ne.symm, e.symm⟩, .inr ⟨a, ha, ne, e⟩, .inl ⟨a, ha, b, hb, ne, e⟩]
  have le (p : PMF F) (h : ¬ Clash T → mean p (fun v => ind (∃ a ∈ T, a.1 ≠ x ∧ a.2 = v)) ≤ m / card F) :
      mean p (fun v => risk m l ((x, v) :: T) q r) ≤ risk m l T q (r + 1) := by
    simp only [risk, add_comm ((l.length + q : ℕ) / _ : ℝ≥0∞), mean_add_const]; gcongr
    split_ifs with b
    · obtain ⟨a, ha, b, hb, e⟩ := b
      exact mean_le _ fun v _ => (if_pos (show Clash _ from ⟨a, .tail _ ha, b, .tail _ hb, e⟩)).le
    · refine (mean_mono _ fun v _ => ?_).trans ((mean_add_const _ _ ((r * m : ℕ) / card F)).trans_le
        ((add_le_add_left (h b) _).trans_eq (by rw [← ENNReal.add_div]; congr 1; push_cast; ring)))
      split_ifs with c
      · rw [ind_pos ((clash v c).resolve_left b)]; exact le_self_add
      · exact le_add_self
  simp only [hashes, mean_map, seen, seeds, keyed', marked, Bool.toNat_false, Bool.toNat_true, Nat.sub_zero, Nat.add_sub_cancel,
    List.length_cons, PMF.mem_support_map_iff]
  rcases e : column T x with _ | v
  · simp only [ro_none _ e, mean_map, PMF.mem_support_map_iff]
    refine ⟨?_, le _ fun b => ?_⟩
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨(column_cons ..).symm, old v (.inr e) (by rintro u rfl; simpa using hv), by omega⟩
    rcases x with x | u
    · refine (mean_ind_mono _ fun v _ ⟨a, ha, _, e⟩ => ?_).trans (mean_unif_set ((T.map (·.2)).toFinset : Set F) m ?_)
      · rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (List.toFinset_card_le _).trans (by simp; omega)
      · exact List.mem_toFinset.2 (e ▸ List.mem_map_of_mem ha)
    · refine (mean_pure ..).trans_le ((ind_neg ?_).trans_le zero_le)
      rintro ⟨⟨y | y, _⟩, ha, ne, rfl⟩
      · rcases new _ rfl with h | h
        · obtain ⟨a, h, e'⟩ := List.mem_map.1 h; cases e.symm.trans (e' ▸ tidy.same a h)
        · obtain ⟨v, ne, h⟩ := h y (List.mem_map_of_mem ha)
          exact ne (Option.some.inj ((tidy.same _ h).symm.trans (tidy.same _ ha)))
      · exact ne (congrArg _ (tidy.own _ _ ha).symm)
  · have h := mem_of_column e
    simp only [ro_some _ e, PMF.mem_support_pure_iff]
    refine ⟨?_, by simpa using le (.pure v) fun b =>
      (mean_pure ..).trans_le ((ind_neg fun ⟨a, ha, ne, e⟩ => b ⟨a, ha, _, h, ne, e⟩).trans_le zero_le)⟩
    · rintro _ ⟨_, rfl, rfl⟩
      exact ⟨((column_cons ..).trans (update_eq_self_iff.2 e.symm)).symm, old v (.inl h) (by rintro u rfl; exact tidy.own _ _ h), by omega⟩

/-- Up to the start the reduction passes all calls on, and from there it agrees with the world unless it fails. -/
theorem phase {k : (c : Tell (Sown X Z S F) (X ⊕ F)) → ω → Prog (Sown X Z S F) _ (c.Reply (Hashes (KeyHash S F) (X ⊕ F) F V) F (Pub S F) × ω)}
    {w : ω} (pass : ∀ c, k (.pass c) w = (·, w) <$> call c)
    (start : ∀ D l T K W, Tidy l T K → T.length ≤ m → Law.Calls marked D m → Law.Calls (strange T) D 0 →
      Starts (out (hashes keyLaw (own X F) ν) (Prod.fst <$> D.serve k w) ((K, column T), W) ind)
        (fun s => mean (g _) (after ν j m D g W l T K s)) l T)
    (D : Teller (KeyHash S F) (X ⊕ F) F F (Pub S F) V Prop) : ∀ l T K W q r, Tidy l T K → T.length + r ≤ m → Early D T →
      Law.Calls keyed' D q → Law.Calls marked D r →
      accepts ν j m g D l T ((K, column T), W) ≤ out (hashes keyLaw (own X F) ν) (Prod.fst <$> D.serve k w) ((K, column T), W) ind ∧
      out (hashes keyLaw (own X F) ν) (Prod.fst <$> D.serve k w) ((K, column T), W) ind ≤
        accepts ν j m g D l T ((K, column T), W) + risk m l T q r := by
  induction D with
  | ret a => intros; simp [accepts, Prog.serve, ← Prog.pure_eq]
  | draw p f ih =>
    intro l T K W q r tidy len ea cq cr
    simp only [accepts, Prog.draw_eq, serve_seq, serve_sample, bind_map_left, _root_.map_bind, via_bind, via_sample, out_sample] at ih ⊢
    rw [← mean_add_const]
    exact ⟨mean_mono _ fun b hb => (ih b l T K W q r tidy len (ea b) (cq b hb) (cr b hb)).1,
      mean_mono _ fun b hb => (ih b l T K W q r tidy len (ea b) (cq b hb) (cr b hb)).2⟩
  | ask c f ih =>
    intro l T K W q r tidy len ea cq cr
    by_cases hc : ∀ x, c ≠ .pass x
    · obtain ⟨G, le, e, agree⟩ := start (.ask c f) l T K W tidy (by omega) (calls_mono cr (by omega))
        (by cases c; exact absurd rfl (hc _); all_goals (rw [Early] at ea; convert ea; exact fun x _ e _ => hc x e))
      rw [accepts_begins ν j m g c hc, e]
      refine ⟨mean_mono _ fun s _ => ?_, (mean_le_add_bad _ (B := fun s => s ∈ l ∨ Clash T) le fun s _ n => ?_).trans
        (add_le_add_right ((mean_ind_or_le ..).trans (add_le_add ?_ ?_)) _)⟩
      · split_ifs with n; exacts [zero_le, (agree s n).le]
      · rw [if_neg n]; exact (agree s n).ge
      · refine (mean_ind_mono _ fun _ _ h => List.mem_toFinset.2 h).trans (mean_unif_set (l.toFinset : Set S) _ ?_)
        rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (List.toFinset_card_le _).trans (Nat.le_add_right ..)
      · rw [mean_const]; split_ifs with h; exacts [ind_le_one _, (ind_neg h).trans_le zero_le]
    obtain ⟨c, rfl⟩ : ∃ x, c = .pass x := by_contra fun n => hc fun x e => n ⟨x, e⟩
    obtain ⟨keep, le⟩ := step ν m c W tidy len cq.1 cr.1 ea.1
    simp only [accepts, Prog.ask_eq, serve_seq, serve_call, pass, plantHost, bind_map_left, _root_.map_bind, via_bind, via_call, plants,
      out_call] at ih ⊢
    have := fun a ha => by
      have := ih a.1 _ _ a.2.1.1 a.2.2 _ _ (keep a ha).2.1 (keep a ha).2.2 (ea.2 a.1) (cq.2 a.1) (cr.2 a.1)
      rw [← (keep a ha).1] at this; exact this
    exact ⟨mean_mono _ fun a ha => (this a ha).1, (mean_mono _ fun a ha => (this a ha).2).trans
      ((mean_add ..).trans_le (add_le_add_right le _))⟩
theorem host_spends (c : Tell (Sown X Z S F) (X ⊕ F)) (t) (n : ℕ) :
    Law.Spends Sum.isRight (plantHost (V := V) j m c t) (n + t.isLeft.toNat) (fun r k => n + r.2.isLeft.toNat ≤ k) ∧
    Law.Spends Sum.isLeft (plantHost (V := V) j m c t) (n + (c matches .pass _).toNat) fun _ k => n ≤ k := by
  rcases t with t | t <;> rcases c with (((c | c) | x) | c) | _ | x <;> simp only [plantHost, Begun.answer, begin_eq] <;> (try split) <;>
    simp [Law.Spends, call, sample, Prog.map_eq, Prog.pure_eq, Prog.bind_eq, Prog.bind]
theorem calls_none {Q : Type} {R : Q → Type} (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem freshPlanted : FreshPlanted := by
  intro X Z Key S F V _ _ _ _ _ _ E ν j m D
  refine ⟨fun h ea cq cm => ?_, calls_map _ (calls_serve (·.isLeft.toNat) (fun c t n => (host_spends j m c t n).1) _ (calls_none D)),
    fun n c => calls_map _ (calls_serve (fun _ => 0) (fun c t n => (host_spends j m c t n).2) _ c)⟩
  have tidy : Tidy (X := X) (S := S) (F := F) [] [] fun _ => none := ⟨nofun, nofun, fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩
  have r := phase ν j m (·.real E (m + 1)) (fun _ => rfl) (fun D l T K W a b c d => start_real E ν j m D _ W a b c d) D [] [] _
    (fun _ => none) h m tidy (by simp) ea cq cm
  have i := phase ν j m (fun _ => unif _) (fun _ => rfl) (fun D l T K W a b c d => start_ideal E ν j m D _ W a b c d) D [] [] _
    (fun _ => none) h m tidy (by simp) ea cq cm
  have e : (risk m ([] : List S) ([] : List ((X ⊕ F) × F)) h m).toReal = h / card S + m ^ 2 / card F := by
    simp [risk, Clash, ENNReal.toReal_add, ENNReal.div_eq_top, ENNReal.mul_eq_top, sq]
  have top : risk m ([] : List S) ([] : List ((X ⊕ F) × F)) h m ≠ ⊤ := by simp [risk, Clash, ENNReal.div_eq_top, ENNReal.mul_eq_top]
  have fin g (t) : accepts ν j m g D [] [] t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (out_le_one ..)
  have fin' (p : Prog _ (Hashes (KeyHash S F) (X ⊕ F) F V) Prop) t : out (hashes keyLaw (own X F) ν) p t ind ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (out_le_one ..)
  have pl : planted (sown ν) E (planter j m D) = (accepts ν j m (·.real E (m + 1)) D [] [] ((fun _ => none, column []), fun _ => none)).toReal -
      (accepts ν j m (fun _ => unif _) D [] [] ((fun _ => none, column []), fun _ => none)).toReal := by
    simp only [planted, sown, pr_world, accepts, planter]
    congr 4 <;> (funext c; cases c <;> rfl)
  rw [pl, Labelling.fresh_hosts, ← e, abs_le]
  simp only [sown, pr_world]
  have := ENNReal.toReal_mono (fin' _ _) r.1
  have := ENNReal.toReal_mono (fin' _ _) i.1
  have := toReal_le_add (fin _ _) top r.2
  have := toReal_le_add (fin _ _) top i.2
  constructor <;> (erw [show (column [] : Tab fun _ : X ⊕ F => F) = fun _ => none from rfl] at *; linarith)
end Vrf.Transparency.Alternating

namespace Vrf.Transparency.Ideal
open Classical Common Vrf.Core Fintype
theorem calls_fixing {B Q α : Type} {A : Q → Type} (P : Equiv.Perm B) {o : Q → Bool} {o' : (Bool × B) ⊕ Q → Bool}
    (e : ∀ c, o' (.inr c) = o c) {D : Prog ((Bool × B) ⊕ Q) (Two (fun _ => B) A) α} : ∀ {n}, Law.Calls o' D n → Law.Calls o (fixing P D) n := by
  induction D with
  | ret a => intros; trivial
  | draw l k ih => exact fun h b hb => ih b (h b hb)
  | ask x k ih =>
    intro n h
    cases x
    · exact calls_mono (ih _ (h.2 _)) (Nat.sub_le ..)
    · exact ⟨e _ ▸ h.1, fun r => e _ ▸ ih r (h.2 r)⟩
theorem ideally_near {B : Type} [Fintype B] {f g : Equiv.Perm B → ℝ} {ε : ℝ} (h : ∀ P, |f P - g P| ≤ ε) :
    |ideally f| ≤ |ideally g| + ε := by
  have : |ideally f - ideally g| ≤ ε := by
    simp only [ideally, ← Finset.sum_div, ← sub_div, ← Finset.sum_sub_distrib, abs_div, Nat.abs_cast]
    rw [div_le_iff₀ (by exact_mod_cast card_pos)]
    exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun P _ => h P).trans_eq (by simp [mul_comm]))
  linarith [abs_sub_abs_le_abs_sub (ideally f) (ideally g)]
end Vrf.Transparency.Ideal
