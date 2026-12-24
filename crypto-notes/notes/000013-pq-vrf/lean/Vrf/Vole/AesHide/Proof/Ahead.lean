import Vrf.Vole.AesHide.Proof.KeepNew
import Vrf.Vole.AesHide.Proof.Crowd
import Vrf.Vole.AesHide.Proof.Weigh
/-! # The potential does not grow in the mean -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} [Fintype (Pt P)] {G α : Type} {RG : G → Type} {E : Env G RG} {t ν N n r : ℕ} {last : ℝ≥0∞} {two : Bool}

/-- Under a salt that is new, the keys of a proof are uniform. -/
theorem crowd_new {l : List (Made P)} (few : ¬ Crowded ν l) {D : Log (V P)} (s : P.St) :
    upon (μB P two) tab D (fun ω => ind (¬ Seen D (ω.1 (.salt s))) * crowdPlus ν r l fun j => ω.2.2 (ω.1 (.salt s)) (num (addr P j))) ≤
      crowdAhead ν (r + 1) l * upon (μB P two) tab D fun _ => 1 := by
  refine (upon_ask (g := tab) (.inl (.salt s)) D fun (σ : Dg) ω =>
    ind (¬ Seen D σ) * crowdPlus ν r l fun j => ω.2.2 σ (num (addr P j))).trans_le ?_
  rw [upon_ask (.inl (.salt s)) D fun _ _ => 1, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun (σ : Dg) => ?_
  rw [upon_mul]
  by_cases h : Seen D σ
  · rw [ind_neg (not_not.2 h), zero_mul]; exact zero_le
  rw [ind_pos h, one_mul]
  refine upon_crowdPlus few _ fun k => ?_
  refine (upon_mono fun ω _ => (ind_mono fun ⟨j, hj⟩ => ⟨j, mem_univ j, hj⟩).trans (ind_exists_mem_le univ _)).trans ?_
  rw [upon_sum]
  refine (sum_le_sum fun j _ => key_leB (fun e he x hx => ?_) _ k).trans_eq ?_
  · rcases List.mem_cons.1 he with rfl | he
    · cases hx
    · obtain ⟨z, v⟩ := e; subst hx; exact h ⟨_, he, .head _⟩
  · rw [sum_const, nsmul_eq_mul, card_univ, card_Slot, div_eq_mul_inv, mul_assoc]
variable (St : Steps) (ok : P.Ok) (ex : P.G.Exact) (fl : Flat P two)
include St ok ex fl
/-- A new proof. -/
theorem new_le {u : State P E.σ} {D : Log (V P)} (good : Good u D) (few : ¬ Crowded ν u.ms) (live : ¬ u.b.stale) {s w}
    (new : u.made.find? (fun y => decide (y.1 = s)) = none) (hN : D.length + 2 * nvHide P ≤ N)
    (F : Option (Proof (ops P)) × State P E.σ → Log (V P) → Ω P → ℝ≥0∞) (F1 : ∀ y D ω, F y D ω ≤ 1)
    (hF : ∀ y D', (y.2.b.stale ∨ Good y.2 D' ∧ y.2.ms.length = u.ms.length + 1 ∧ D'.length ≤ D.length + 3 * nvHide P) →
      upon (μB P two) tab D' (F y D') ≤ upon (μB P two) tab D' fun _ => potential ν last N r y.2 D') :
    upon (μB P two) tab D (fun ω => mean ((run (tab ω) (fake s w) D).bind fun x =>
      run (tab ω) ((u.add s x.1).check t s w (x.1.map Made.π)) x.2) fun y => F y.1 y.2 ω) ≤
      potential ν last N (r + 1) u D * upon (μB P two) tab D fun _ => 1 := by
  let Fine (y : Option (Proof (ops P)) × State P E.σ) (D' : Log (V P)) :=
    y.2.b.stale ∨ Good y.2 D' ∧ y.2.ms.length = u.ms.length + 1 ∧ D'.length ≤ D.length + 3 * nvHide P
  let p := fake s w >>= fun m => (u.add s m).check t s w (m.map Made.π)
  have a := upon_run (μ := μB P two) (g := tab) p D (F := fun y ω => F y.1 y.2 ω)
    (F' := fun y _ => if Fine y.1 y.2 then min 1 (potential ν last N r y.1.2 y.2) else 1) fun y _ _ _ => by
      split
      · rcases le_total 1 (potential ν last N r y.1.2 y.2) with h | h
        · rw [min_eq_left h]; exact upon_mono fun ω _ => F1 ..
        · rw [min_eq_right h]; exact hF _ _ ‹_›
      · exact upon_mono fun ω _ => F1 ..
  simp only [p, run, lawWith_seq] at a
  refine a.trans ?_
  let C := (u.ms.map Made.clash).sum + last + r * stepErr P ν N
  let A (ω : Ω P) := ind (¬ Seen D (ω.1 (.salt s))) * crowdPlus ν r u.ms fun j => ω.2.2 (ω.1 (.salt s)) (num (addr P j))
  have b (ω : Ω P) (pin : Pinned two ω) : (mean ((run (tab ω) (fake s w) D).bind fun x =>
      run (tab ω) ((u.add s x.1).check t s w (x.1.map Made.π)) x.2)
      fun y => if Fine y.1 y.2 then min 1 (potential ν last N r y.1.2 y.2) else 1) ≤
      (mean (run (tab ω) (fake s w) D) fun x => ind (Lucky (HitB two) D x.2)) + (A ω + (C +
        (.ofReal (faker P).stuck + 148 ^ 2 / 2 ^ 129 + 2 * ν * keys P / 2 ^ 128 + N / 2 ^ 256))) := by
    have le1 (y : (Option (Proof (ops P)) × State P E.σ) × Log (V P)) :
        (if Fine y.1 y.2 then min 1 (potential ν last N r y.1.2 y.2) else 1) ≤ 1 := by split; exacts [min_le_left .., le_rfl]
    rw [mean_bind, run_fake, run_fake]
    calc _ ≤ mean (unif (Drawn P)) fun x => (((faker P).found x.1).elim (ind (Lucky (HitB two) D D)) fun y =>
            ind (Lucky (HitB two) D (trace (tab ω) (rest s w x y.1 y.2) ++ D))) + (A ω + (C + (ind ((faker P).found x.1 = none) +
            (((faker P).found x.1).elim 0 fun y => (made ω s w x y.1 y.2).clash) +
            (((faker P).found x.1).elim 0 fun y => ind (∃ m' ∈ u.ms, Meets (made ω s w x y.1 y.2) m')) +
            ind (∃ e ∈ D, ∃ h β, e.1 = .inl (.second h x.2.2.2.2.2.1 β))))) := by
          refine mean_mono _ fun x _ => ?_
          rcases f : (faker P).found x.1 with _ | ⟨i, c⟩
          · refine (mean_le_one _ le1).trans ?_
            rw [ind_pos rfl]
            exact le_add_left (le_add_left (le_add_left (le_add_right (le_add_right le_self_add))))
          simp only [Option.elim_some, Option.map_some]
          refine mean_le _ fun y hy => ?_
          by_cases h1 : Lucky (HitB two) D (trace (tab ω) (rest s w x i c) ++ D)
          · rw [ind_pos h1]; exact (le1 y).trans le_self_add
          by_cases h2 : ∃ e ∈ D, ∃ h β, e.1 = .inl (.second h x.2.2.2.2.2.1 β)
          · rw [ind_pos h2]; exact (le1 y).trans (le_add_left (le_add_left (le_add_left le_add_self)))
          by_cases h3 : ∃ m' ∈ u.ms, Meets (made ω s w x i c) m'
          · rw [ind_pos h3]; exact (le1 y).trans (le_add_left (le_add_left (le_add_left (le_add_right le_add_self))))
          by_cases h4 : y.1.2.b.stale
          · rw [if_pos (.inl h4), potential, if_pos h4]; exact (min_le_right ..).trans zero_le
          obtain ⟨g, ms, len⟩ := keep_new ok pin good new f h1 h2 h3 y hy h4
          have ns : s ∉ u.b.salted := fun x => h4 ((check_stale _ _ _ _ _ _ _ y hy).2 (.inr ⟨x, (new_salt good new).1⟩))
          rw [if_pos (.inr ⟨g, by rw [ms]; rfl, len⟩), potential, if_neg h4, if_pos g, ms, crowdAhead_cons]
          refine (min_le_right ..).trans (le_add_left ?_)
          have e : A ω = crowdPlus ν r u.ms (made ω s w x i c).key := by
            rw [funext (made_key ω s w x i c)]; exact (congrArg (· * _) (ind_pos (unseen_salt good new ns h1))).trans (one_mul _)
          rw [e, ind_neg h2, ind_neg h3, ind_neg (by simp), List.map_cons, List.sum_cons]
          exact le_of_eq (by simp only [C]; ring)
      _ ≤ _ := by
          simp only [mean_add, mean_const]
          gcongr
          · rw [mean_unif_prod]; simp only [mean_const]
            rw [Faker.stuck, mean_ind]; exact (ENNReal.ofReal_toReal ((mean_ind _ _).symm.trans_ne (mean_ind_ne_top _ _))).ge
          · rw [mean_unif_prod]
            refine mean_le _ fun p _ => ?_
            dsimp only
            rcases (faker P).found p with _ | y
            · exact (mean_const ..).trans_le zero_le
            · exact clash_le St ok ex p y.1 y.2
          · rw [mean_unif_prod]
            refine mean_le _ fun p _ => ?_
            dsimp only
            rcases (faker P).found p with _ | y
            · exact (mean_const ..).trans_le zero_le
            · exact meet_le ω s w p y.1 y.2 ex few fun m hm => (good.valid m hm).1.keys
          · rw [mean_unif_prod]
            refine mean_le _ fun p _ => (alpha_le D).trans ?_
            gcongr; omega
  refine (upon_mono' fun ω h => b ω (pinned_μB fl ω h)).trans ?_
  rw [upon_add, upon_add, upon_const]
  refine (add_le_add (upon_lucky (fun e B h => linked_of_hit e B h.2) (fun z B h => hit_leB z B h) _ D (calls_fake_linked s w) (calls_fake s w) hN)
    (add_le_add_left (crowd_new few s) _)).trans ?_
  rw [← add_mul, ← add_mul, potential, if_neg live, if_pos good]
  refine mul_le_mul_left (le_of_eq ?_) _
  simp only [C, stepErr, div_eq_mul_inv]
  push_cast; ring
theorem ahead_le (ℓ : State P E.σ → Log (V P) → ℝ≥0∞) (l1 : ∀ u D, ℓ u D ≤ 1) (l0 : ∀ u D, u.b.stale → ℓ u D = 0)
    (fin : ∀ u D, Good u D → ¬ Crowded ν u.ms → D.length ≤ N → u.ms.length ≤ n → ℓ u D ≤ (u.ms.map Made.clash).sum + last)
    (B : Adv P RG α) {u : State P E.σ} {D : Log (V P)} {q r : ℕ} (fits : B.Fits q r)
    (ok' : u.b.stale ∨ Good u D ∧ u.ms.length + r ≤ n ∧ D.length + q + r * (3 * nvHide P) ≤ N) :
    upon (μB P two) tab D (fun ω => mean (run (tab ω) (B.serve (step E (2 * ν)) u) D) fun y => ℓ y.1.2 y.2) ≤
      upon (μB P two) tab D fun _ => potential ν last N r u D := by
  induction B generalizing u D q r with
  | ret a =>
    refine upon_mono fun ω _ => (mean_pure ..).trans_le ?_
    by_cases st : u.b.stale
    · rw [l0 _ _ st]; exact zero_le
    obtain ⟨g, a, b⟩ := ok'.resolve_left st
    rw [potential, if_neg st, if_pos g]
    by_cases cr : Crowded ν u.ms
    · exact (l1 ..).trans (le_add_right (le_add_right (le_add_right (one_le_crowdAhead cr))))
    · exact (fin u D g cr (by omega) (by omega)).trans (le_add_right (by rw [add_assoc]; exact le_add_self))
  | draw l k ih =>
    refine (upon_congr fun ω _ => mean_bind ..).trans_le ?_
    rw [upon_mean l D fun b ω => mean (run (tab ω) ((k b).serve (step E (2 * ν)) u) D) fun y => ℓ y.1.2 y.2]
    exact mean_le _ fun b hb => ih b ⟨fits.1 b hb, fits.2 b hb⟩ ok'
  | ask c k ih =>
    refine (upon_congr fun ω _ => mean_lawWith_seq _ _ (step E (2 * ν) c u) _ D).trans_le ?_
    have same {q' r'} (hk : ∀ v, Asker.Fits (k v) q' r') (hr : r' ≤ r)
        (h : ∀ ω, ∀ y ∈ (run (tab ω) (step E (2 * ν) c u) D).support, (u.b.stale ∧ y.1.2.b.stale) ∨ ¬ u.b.stale ∧ Good u D ∧
          Good y.1.2 y.2 ∧ y.1.2.made = u.made ∧ u.ms.length + r' ≤ n ∧ y.2.length + q' + r' * (3 * nvHide P) ≤ N) :
        upon (μB P two) tab D (fun ω => mean (run (tab ω) (step E (2 * ν) c u) D) fun y =>
          mean (run (tab ω) ((k y.1.1).serve (step E (2 * ν)) y.1.2) y.2) fun y => ℓ y.1.2 y.2) ≤
        upon (μB P two) tab D fun _ => potential ν last N r u D := by
      refine (upon_run _ D (F' := fun _ _ => potential ν last N r u D) fun y ω _ hy => ?_).trans_eq (by simp only [mean_const])
      rcases h ω y hy with ⟨a, b⟩ | ⟨a, g, g', e, b, b'⟩
      · exact (ih _ (hk _) (.inl b)).trans (upon_mono fun _ _ => by rw [potential, if_pos b]; exact zero_le)
      · have e' : y.1.2.ms = u.ms := by rw [State.ms, e]; rfl
        refine (ih _ (hk _) (.inr ⟨g', e' ▸ b, b'⟩)).trans (upon_mono fun _ _ => ?_)
        rw [potential, potential, if_neg a, if_pos g, if_pos g', e']
        split
        · exact zero_le
        · gcongr; exact crowdAhead_mono hr
    by_cases st : u.b.stale
    · exact same (fun v => ⟨fits.1.2 v, fits.2.2 v⟩) (Nat.sub_le ..) fun ω y hy => .inl ⟨st, stale_step E _ _ u D c y hy st⟩
    obtain ⟨g, a, b⟩ := ok'.resolve_left st
    cases c with
    | other x => exact same (fun v => ⟨fits.1.2 v, fits.2.2 v⟩) le_rfl fun ω y hy => by
                   obtain ⟨g', e, l⟩ := keep_other E _ _ g x y hy; exact .inr ⟨st, g, g', e, a, by simp; omega⟩
    | hash z =>
      have : 1 ≤ q := fits.1.1
      exact same (q' := q - 1) (fun v => ⟨fits.1.2 v, fits.2.2 v⟩) le_rfl fun ω y hy => by
        obtain ⟨g', e, l⟩ := keep_hash E _ _ g z y hy; exact .inr ⟨st, g, g', e, a, by simp; omega⟩
    | prove s w =>
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel fits.2.1).symm⟩
      have hk (v) : Asker.Fits (k v) q r := ⟨fits.1.2 v, fits.2.2 v⟩
      rw [add_mul, one_mul] at b
      by_cases ad : (system P (2 * ν)).Admits u.b.L s w
      swap
      · refine same hk (Nat.le_succ _) fun ω y hy => ?_
        rw [keep_refused E _ _ u D ad] at hy
        obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
        exact .inr ⟨st, g, g, rfl, by omega, by simp; omega⟩
      rcases f : u.made.find? (fun y => decide (y.1 = s)) with _ | y
      swap
      · refine same hk (Nat.le_succ _) fun ω y hy => ?_
        obtain ⟨g', e, l⟩ := keep_again E _ _ g ad f y hy
        exact .inr ⟨st, g, g', e, by omega, by omega⟩
      by_cases cr : Crowded ν u.ms
      · refine upon_mono fun ω _ => (mean_le_one _ fun _ => mean_le_one _ fun _ => l1 ..).trans ?_
        rw [potential, if_neg st, if_pos g]
        exact le_add_right (le_add_right (le_add_right (one_le_crowdAhead cr)))
      simp only [step_new E _ _ u D ad f]
      rw [upon_const]
      exact new_le St ok ex fl g cr st f (by omega) (fun y D' ω => mean (run (tab ω) ((k y.1).serve (step E (2 * ν)) y.2) D')
        fun y => ℓ y.1.2 y.2) (fun _ _ _ => mean_le_one _ fun _ => l1 ..) fun y D' h =>
        ih _ (hk _) (h.imp_right fun h => ⟨h.1, by omega, by omega⟩)
end Vrf.Vole.Cipher
