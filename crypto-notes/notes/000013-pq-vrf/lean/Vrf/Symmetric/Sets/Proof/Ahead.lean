import Vrf.Symmetric.Sets.Proof.New
import Vrf.Math.UnifHom
/-! # The potential does not grow in the mean -/
noncomputable section
namespace Vrf.Symmetric.Sets
open Common hiding Agrees
open Classical Nizk Vole Vole.Cipher Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {F : Sets} [Fintype (Pt F)] {G α : Type} {RG : G → Type} {E : Env G RG} {κ v ν N n r : ℕ} {ρ : ℝ} {last : ℝ≥0∞}

/-- What is lost at each new proof, and the potential with r proofs to come. -/
def stepErr (κ ν N : ℕ) (ρ : ℝ) : ℝ≥0∞ := .ofReal ρ + 148 ^ 2 / 2 ^ 129 + 2 * ν * κ / 2 ^ 128 + 9 * N / 2 ^ 256
def potential (κ ν N : ℕ) (ρ : ℝ) (last : ℝ≥0∞) (r : ℕ) (l : List (Item F)) : ℝ≥0∞ :=
  crowdAhead κ ν r l + ((l.map (·.2.1.clash)).sum + last + r * stepErr κ ν N ρ)
def linked : Z F → Bool | .inl (.salt ..) | .inl (.first ..) | .inl (.second ..) | .inl (.third ..) => true | _ => false
omit [Fintype (Pt F)] in
theorem calls_fake {o : Z F → Bool} {k} (a : F.I) (s w) (h : ∀ x i c, Law.Calls (o ∘ spot a) (rest s w x i c) k) : Law.Calls o (fake a s w) k := by
  unfold fake
  generalize unif (Draw a) = l, (faker (F.P a)).found = f
  refine Hop.calls_le (n := 0) (m := k) (Hop.calls_sample _) (fun x => ?_) (by omega)
  split
  exacts [trivial, Law.calls_map.2 (calls_on a (h ..))]
omit [Fintype (Pt F)] in
theorem stuck_le {a : F.I} (onto : Surjective (F.trim a)) :
    mean (unif Wide) (fun p => ind ((faker (F.P a)).found (narrow a p) = none)) = .ofReal (faker (F.P a)).stuck := by
  have e (φ : Plan (F.P a) → ℝ≥0∞) : mean (unif Wide) (fun p => φ (narrow a p)) = mean (unif (Plan (F.P a))) φ := by
    rw [mean_unif_prod, mean_unif_prod]
    refine mean_congr _ fun π _ => ?_
    have := Math.unif_map_hom ((F.trim a).compLeft (Fin (2 ^ 32))) (Surjective.comp_left onto)
    exact (mean_map _ _ fun c => φ (π, c)).symm.trans (congrArg (mean · _) this)
  refine (e fun p => ind ((faker (F.P a)).found p = none)).trans ?_
  rw [Faker.stuck, mean_ind]; exact (ENNReal.ofReal_toReal ((mean_ind _ _).symm.trans_ne (mean_ind_ne_top _ _))).symm
theorem crowd_new {l : List (Item F)} (few : ¬ Crowded ν l) {D : Log (V F)} (a : F.I) (hk : keys (F.P a) ≤ κ) (s : F.St) :
    upon (μ F) tab D (fun ω => ind (¬ Seen D (ω.1 (.salt a s))) * crowdPlus κ ν r l fun j => ω.2.2 (ω.1 (.salt a s)) (num (addr (F.P a) j))) ≤
      crowdAhead κ ν (r + 1) l * upon (μ F) tab D fun _ => 1 := by
  refine (upon_ask (g := tab) (.inl (.salt a s)) D fun (σ : Dg) ω =>
    ind (¬ Seen D σ) * crowdPlus κ ν r l fun j => ω.2.2 σ (num (addr (F.P a) j))).trans_le ?_
  rw [upon_ask (.inl (.salt a s)) D fun _ _ => 1, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun (σ : Dg) => ?_
  rw [upon_mul]
  by_cases h : Seen D σ
  · rw [ind_neg (not_not.2 h), zero_mul]; exact zero_le
  rw [ind_pos h, one_mul]
  refine upon_crowdPlus few _ fun k => ?_
  refine (upon_mono fun ω _ => (ind_mono fun ⟨j, hj⟩ => ⟨j, mem_univ j, hj⟩).trans (ind_exists_mem_le univ _)).trans ?_
  rw [upon_sum]
  refine (sum_le_sum fun j _ => key_le (fun e he x hx => ?_) _ k).trans ?_
  · rcases List.mem_cons.1 he with rfl | he
    · cases hx
    · obtain ⟨z, v⟩ := e; subst hx; exact h ⟨_, he, .head _⟩
  · rw [sum_const, nsmul_eq_mul, card_univ, card_Slot, div_eq_mul_inv, mul_assoc]; gcongr
variable (ok : F.Ok κ v ρ)
include ok
/-- One new proof. -/
theorem new_le {u : Core F} {D : Log (V F)} (good : Good u D) (a : F.I) {s w} (new : ∀ e ∈ D, e.1 ≠ .inl (.salt a s)) (hw : (s, w) ∈ u.L)
    (hN : D.length + 2 * v ≤ N) (Φ : Option (One a) × Log (V F) → Ω F → ℝ≥0∞) (Φ1 : ∀ y ω, Φ y ω ≤ 1)
    (hΦ : ∀ m D', Good (u.push ⟨a, m⟩) D' → m.1.s = s → D'.length ≤ D.length + 2 * v →
      (∀ e ∈ D', ∀ b, e.1 = .inl (.salt b s) → a = b ∨ e ∈ D) →
      upon (μ F) tab D' (Φ (some m, D')) ≤ upon (μ F) tab D' fun _ => potential κ ν N ρ last r (⟨a, m⟩ :: u.ms)) :
    upon (μ F) tab D (fun ω => mean (run (tab ω) (fake a s w) D) (Φ · ω)) ≤
      upon (μ F) tab D fun _ => potential κ ν N ρ last (r + 1) u.ms := by
  by_cases few : Crowded ν u.ms
  · exact upon_mono fun ω _ => (mean_le_one _ fun _ => Φ1 ..).trans (le_add_right (one_le_crowdAhead few))
  let B (y : Option (One a) × Log (V F)) : ℝ≥0∞ := y.1.elim 1 fun m => if Good (u.push ⟨a, m⟩) y.2 ∧ m.1.s = s ∧ y.2.length ≤ D.length + 2 * v ∧
    ∀ e ∈ y.2, ∀ b, e.1 = .inl (.salt b s) → a = b ∨ e ∈ D then min 1 (potential κ ν N ρ last r (⟨a, m⟩ :: u.ms)) else 1
  have le1 (y) : B y ≤ 1 := by obtain ⟨_ | m, _⟩ := y; exacts [le_rfl, by simp only [B, Option.elim_some]; split; exacts [min_le_left .., le_rfl]]
  refine (upon_run (μ := μ F) (g := tab) _ D (F' := fun y _ => B y) fun x _ _ _ => ?_).trans ?_
  · obtain ⟨_ | m, D'⟩ := x
    · exact upon_mono fun ω _ => Φ1 ..
    simp only [B, Option.elim_some]
    split
    · next h =>
      rcases le_total 1 (potential κ ν N ρ last r (⟨a, m⟩ :: u.ms)) with q | q
      · rw [min_eq_left q]; exact upon_mono fun ω _ => Φ1 ..
      · rw [min_eq_right q]; exact hΦ m D' h.1 h.2.1 h.2.2.1 h.2.2.2
    · exact upon_mono fun ω _ => Φ1 ..
  let C := (u.ms.map (·.2.1.clash)).sum + last + r * stepErr κ ν N ρ
  let A (ω : Ω F) := ind (¬ Seen D (ω.1 (.salt a s))) * crowdPlus κ ν r u.ms fun j => ω.2.2 (ω.1 (.salt a s)) (num (addr (F.P a) j))
  have b (ω : Ω F) : mean (run (tab ω) (fake a s w) D) B ≤ (mean (run (tab ω) (fake a s w) D) fun x => ind (Lucky Hit D x.2)) +
      (A ω + (C + (.ofReal ρ + 148 ^ 2 / 2 ^ 129 + 2 * ν * κ / 2 ^ 128 + N / 2 ^ 256))) := by
    rw [run_fake, run_fake]
    calc _ ≤ mean (unif (Draw a)) fun x => (((faker _).found x.cut.1).elim (ind (Lucky Hit D D)) fun y =>
            ind (Lucky Hit D (calls ω s w x y.1 y.2 ++ D))) + (A ω + (C + (ind ((faker (F.P a)).found x.cut.1 = none) +
            (((faker _).found x.cut.1).elim 0 fun y => (item ω s w x y.1 y.2).2.1.clash) +
            (((faker _).found x.cut.1).elim 0 fun y => ind (∃ m' ∈ u.ms, Meets (item ω s w x y.1 y.2) m')) +
            ind (∃ e ∈ D, ∃ h β, e.1 = .inl (.second h x.alpha β))))) := by
          refine mean_mono _ fun x _ => ?_
          rcases f : (faker (F.P a)).found x.cut.1 with _ | ⟨i, c⟩
          · rw [ind_pos rfl]
            exact le_add_left (le_add_left (le_add_left (le_add_right (le_add_right le_self_add))))
          simp only [Option.elim_some]
          by_cases h1 : Lucky Hit D (calls ω s w x i c ++ D)
          · rw [ind_pos h1]; exact (le1 _).trans le_self_add
          by_cases h2 : ∃ e ∈ D, ∃ h β, e.1 = .inl (.second h x.alpha β)
          · rw [ind_pos h2]; exact (le1 _).trans (le_add_left (le_add_left (le_add_left le_add_self)))
          by_cases h3 : ∃ m' ∈ u.ms, Meets (item ω s w x i c) m'
          · rw [ind_pos h3]; exact (le1 _).trans (le_add_left (le_add_left (le_add_left (le_add_right le_add_self))))
          obtain ⟨sσ, g, sl⟩ := keep_new (ok.ok a) good new hw f h1 h2 h3
          have len := length_trace (tab ω) (calls_on (o := fun _ => true) a (cost_rest_any (P := F.P a) s w x.cut i c).2.law)
          refine (if_pos ⟨g, rfl, by have := ok.calls a; rw [List.length_append]; omega,
            fun e he b q => (List.mem_append.1 he).imp_left fun he => sl e he b s q⟩).trans_le ((min_le_right ..).trans (le_add_left ?_))
          have e : A ω = crowdPlus κ ν r u.ms (item ω s w x i c).2.1.key := by
            rw [funext (made_key (proj a ω) s w x.cut i c)]; exact (congrArg (· * _) (ind_pos sσ)).trans (one_mul _)
          rw [potential, crowdAhead_cons, e, ind_neg h2, ind_neg h3, ind_neg (by simp), List.map_cons, List.sum_cons]
          exact le_of_eq (by simp only [C]; ring)
      _ ≤ _ := by
          simp only [mean_add, mean_const]
          gcongr
          · rw [mean_unif_prod]; simp only [Draw.cut, mean_const]
            exact (stuck_le (ok.onto a)).trans_le (ENNReal.ofReal_le_ofReal (ok.stuck a))
          · rw [mean_unif_prod]
            refine mean_le _ fun p _ => ?_
            dsimp only [Draw.cut]
            rcases (faker (F.P a)).found (narrow a p) with _ | y
            · exact (mean_const ..).trans_le zero_le
            · exact clash_le steps (ok.ok a) (ok.exact a) _ y.1 y.2
          · rw [mean_unif_prod]
            refine mean_le _ fun p _ => ?_
            dsimp only [Draw.cut]
            rcases (faker (F.P a)).found (narrow a p) with _ | y
            · exact (mean_const ..).trans_le zero_le
            · exact meet_le ω s w (ok.exact a) (ok.keys a) p y.1 y.2 few fun m hm => (good.valid m hm).1.keys
          · rw [mean_unif_prod]
            refine mean_le _ fun p _ => (alpha_le p D).trans ?_
            gcongr; omega
  refine (upon_mono fun ω _ => b ω).trans ?_
  rw [upon_add, upon_add, upon_const, upon_const _ (potential ..)]
  refine (add_le_add (upon_lucky (o := linked) (m := 4) (fun e _ c => ?_) (fun z B h => hit_le z B h) _ D
    (calls_fake a s w fun x i c => ?_) (calls_fake a s w fun x i c => Law.calls_mono (cost_rest_any (P := F.P a) s w x i c).2.law
      (Nat.mul_le_mul_left 2 (ok.calls a))) hN) (add_le_add_left (crowd_new few a (ok.keys a) s) _)).trans ?_
  · obtain ⟨-, d, h, -⟩ := c
    rcases e with ⟨z | z, y⟩; (cases z <;> first | rfl | cases h); cases h
  · refine (congrArg (Law.Calls · _ 4) (funext fun z => ?_)).mp (cost_rest_linked (P := F.P a) s w x i c).2.law
    rcases z with z | z; (cases z <;> rfl); rfl
  rw [← add_mul, ← add_mul, potential]
  refine mul_le_mul_left (le_of_eq ?_) _
  simp only [C, stepErr, div_eq_mul_inv]
  push_cast; ring
/-- The proofs for a list of sets. -/
theorem loop_le {s w} (l : List F.I) (nd : l.Nodup) {u : Core F} {D : Log (V F)} (good : Good u D)
    (new : ∀ a ∈ l, ∀ e ∈ D, e.1 ≠ .inl (.salt a s)) (hw : (s, w) ∈ u.L) (hN : D.length + l.length * (2 * v) ≤ N)
    (Φ : Lot F × Log (V F) → Ω F → ℝ≥0∞) (Φ1 : ∀ y ω, Φ y ω ≤ 1)
    (hΦ : ∀ (y : Lot F) D', Good { u with ms := y.items ++ u.ms, pend := y.items ++ u.pend } D' → y.map (·.1) = l → (¬ ∃ x ∈ y, x.2 = none) →
      (∀ m ∈ y.items, m.2.1.s = s) → y.items.length = l.length → D'.length ≤ D.length + l.length * (2 * v) →
      upon (μ F) tab D' (Φ (y, D')) ≤ upon (μ F) tab D' fun _ => potential κ ν N ρ last r (y.items ++ u.ms)) :
    upon (μ F) tab D (fun ω => mean (run (tab ω) (fakes s w l) D) (Φ · ω)) ≤
      upon (μ F) tab D fun _ => potential κ ν N ρ last (r + l.length) u.ms := by
  induction l generalizing u D Φ with
  | nil => exact (upon_congr fun ω _ => mean_pure ..).trans_le (hΦ [] D good rfl (by simp) (by simp [Lot.items]) rfl (Nat.le_add_right ..))
  | cons a l ih =>
    rw [List.length_cons, add_mul, one_mul] at hN
    have e (ω : Ω F) : mean (run (tab ω) (fakes s w (a :: l)) D) (Φ · ω) = mean (run (tab ω) (fake a s w) D) fun x =>
        mean (run (tab ω) (fakes s w l) x.2) fun y => Φ (⟨a, x.1⟩ :: y.1, y.2) ω := by
      simp only [fakes, List.mapM_cons, run, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_pure]
    simp only [e]
    refine new_le ok (r := r + l.length) good a (new a (.head _)) hw (by omega) _ (fun _ _ => mean_le_one _ fun _ => Φ1 ..) fun m D' g ms len sl => ?_
    have it (y : Lot F) : Lot.items (⟨a, some m⟩ :: y) = y.items ++ [⟨a, m⟩] := List.reverse_cons
    refine ih (List.nodup_cons.1 nd).2 g (fun b hb e he q => (sl e he b q).elim (fun c => (List.nodup_cons.1 nd).1 (c ▸ hb))
      fun c => new b (.tail _ hb) e c q) hw (by omega) (fun y ω => Φ (⟨a, some m⟩ :: y.1, y.2) ω) (fun _ _ => Φ1 ..) fun y D'' g' a₁ a₂ a₃ a₄ a₅ => ?_
    have := hΦ (⟨a, some m⟩ :: y) D'' (by rw [it, List.append_assoc, List.append_assoc]; exact g') (congrArg (a :: ·) a₁) (by simpa using a₂)
      (by rw [it]; exact List.forall_mem_append.2 ⟨a₃, List.forall_mem_singleton.2 ms⟩) (by rw [it]; simp [a₄]) (by rw [List.length_cons, add_mul]; omega)
    rwa [it, List.append_assoc] at this
theorem ahead_le (ℓ : State F E.σ → Log (V F) → ℝ≥0∞) (l1 : ∀ u D, ℓ u D ≤ 1) (l0 : ∀ u D, u.b.stale → ℓ u D = 0)
    (fin : ∀ u D, Fine u D → ¬ Crowded ν u.ms → D.length ≤ N → u.ms.length ≤ n → ℓ u D ≤ (u.ms.map (·.2.1.clash)).sum + last)
    (B : Asker RG (V F) F.St F.Wit F.Proofs α) {u : State F E.σ} {D : Log (V F)} {q r : ℕ} (fits : B.Fits q r)
    (ok' : u.b.stale ∨ Fine u D ∧ u.ms.length + r * card F.I ≤ n ∧ D.length + q + r * (card F.I * (3 * v)) ≤ N) :
    upon (μ F) tab D (fun ω => mean (run (tab ω) (B.serve (step E) u) D) fun y => ℓ y.1.2 y.2) ≤
      upon (μ F) tab D fun _ => potential κ ν N ρ last (r * card F.I) u.ms := by
  induction B generalizing u D q r with
  | ret a =>
    refine upon_mono fun ω _ => (mean_pure ..).trans_le ?_
    by_cases st : u.b.stale
    · rw [l0 _ _ st]; exact zero_le
    obtain ⟨g, a, b⟩ := ok'.resolve_left st
    by_cases cr : Crowded ν u.ms
    · exact (l1 ..).trans (le_add_right (one_le_crowdAhead cr))
    · exact (fin u D g cr (by omega) (by omega)).trans (le_add_left le_self_add)
  | draw l k ih =>
    refine (upon_congr fun ω _ => mean_bind ..).trans_le ?_
    rw [upon_mean l D fun b ω => mean (run (tab ω) ((k b).serve (step E) u) D) fun y => ℓ y.1.2 y.2]
    exact mean_le _ fun b hb => ih b ⟨fits.1 b hb, fits.2 b hb⟩ ok'
  | ask c k ih =>
    by_cases st : u.b.stale
    · refine upon_mono fun ω _ => mean_le _ fun y hy => (l0 _ _ ?_).le.trans zero_le
      exact lawWith_serve_inv (Inv := fun s _ => s.b.stale) (fun c s _ h r hr => stale_step _ E c r hr h) _ st y hy
    obtain ⟨g, a, b⟩ := ok'.resolve_left st
    refine (upon_congr fun ω _ => mean_lawWith_seq _ _ (step E c u) _ D).trans_le ?_
    have same {p : Prog (Z F) (V F) (Reply F RG c × State F E.σ)} {D₀ l q' r' r''} (hk : ∀ v, Asker.Fits (k v) q' r') (hr : r' ≤ r'')
        (h : ∀ ω, Agrees (tab ω) D₀ → ∀ y ∈ (run (tab ω) p D₀).support, y.1.2.ms = l ∧ (y.1.2.b.stale ∨
          Fine y.1.2 y.2 ∧ l.length + r' * card F.I ≤ n ∧ y.2.length + q' + r' * (card F.I * (3 * v)) ≤ N)) :
        upon (μ F) tab D₀ (fun ω => mean (run (tab ω) p D₀) fun y =>
          mean (run (tab ω) ((k y.1.1).serve (step E) y.1.2) y.2) fun y => ℓ y.1.2 y.2) ≤
        upon (μ F) tab D₀ fun _ => potential κ ν N ρ last (r'' * card F.I) l := by
      refine (upon_run _ D₀ (F' := fun _ _ => potential κ ν N ρ last (r'' * card F.I) l) fun y ω ag hy => ?_).trans_eq (by simp only [mean_const])
      obtain ⟨rfl, h⟩ := h ω ag y hy
      refine (ih _ (hk _) h).trans (upon_mono fun _ _ => ?_)
      unfold potential; gcongr; exact crowdAhead_mono (Nat.mul_le_mul_right _ hr)
    have ms {u' : State F E.σ} (e : u'.made = u.made) : u'.ms = u.ms := congrArg (List.flatMap _) e
    cases c with
    | other x => exact same (fun v => ⟨fits.1.2 v, fits.2.2 v⟩) le_rfl fun ω _ y hy => by
                   obtain ⟨g', e, l⟩ := keep_other _ E g x y hy; exact ⟨ms e, .inr ⟨g', a, by simp; omega⟩⟩
    | hash z =>
      have : 1 ≤ q := fits.1.1
      exact same (q' := q - 1) (fun v => ⟨fits.1.2 v, fits.2.2 v⟩) le_rfl fun ω _ y hy => by
        obtain ⟨g', e, l⟩ := keep_hash _ E g z y hy; exact ⟨ms e, .inr ⟨g', a, by simp; omega⟩⟩
    | prove s w =>
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel fits.2.1).symm⟩
      have hk (v) : Asker.Fits (k v) q r := ⟨fits.1.2 v, fits.2.2 v⟩
      rw [add_mul, one_mul] at a b
      have tr : card F.I * (3 * v) = card F.I * (2 * v) + card F.I * v := by ring
      have g₁ : Good { u.core with L := (s, w) :: u.b.L } D := g.good.state rfl (fun _ => id) (fun _ => .tail _) fun _ => id
      rw [step]
      split
      swap
      · exact same hk (Nat.le_succ _) fun ω _ y hy => by
          obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact ⟨rfl, .inr ⟨g, by omega, by simp; omega⟩⟩
      split
      · next y f =>
        obtain rfl : y.1 = s := of_decide_eq_true (List.find?_some (p := fun y : F.St × Lot F => decide (y.1 = s)) f)
        refine same hk (Nat.le_succ _) fun ω ag x hx => ?_
        obtain ⟨g', l⟩ := keep_audit _ ok u w (List.mem_of_find?_eq_some f) ag (pend := []) nofun g₁ g.whole g.named g.proved x hx
        exact ⟨ms (audit_b _ _ _ _ _ _ x hx).2, .inr ⟨g', by omega, by omega⟩⟩
      next f =>
      have fresh : ¬ ∃ y ∈ u.made, y.1 = s := fun ⟨y, hy, e⟩ => by simpa [e] using List.find?_eq_none.1 f y hy
      simp only [mean_lawWith_seq]
      by_cases ns : s ∈ u.b.salted
      · refine upon_mono fun ω _ => mean_le _ fun x _ => mean_le _ fun y hy => mean_le _ fun z hz => (l0 _ _ ?_).le.trans zero_le
        refine lawWith_serve_inv (Inv := fun s _ => s.b.stale) (fun c s _ h r hr => stale_step _ E c r hr h) _ ?_ z hz
        rw [(audit_b _ _ _ _ _ _ y hy).1]; exact .inr ⟨ns, fun p => fresh (g.proved s p)⟩
      have := loop_le ok (r := r * card F.I) (last := last) (ν := ν) (N := N) univ.toList (nodup_toList _) g₁ (fun a _ e he q => (g.good.salts e he a s q).elim ns
        fun ⟨m, hm, _, c⟩ => let ⟨y, hy, hm⟩ := List.mem_flatMap.1 hm; fresh ⟨y, hy, ((g.named y hy).2 m hm).symm.trans c⟩) (.head _)
        (by rw [length_toList, card_univ]; omega) (fun x ω => mean (run (tab ω) ((u.add s x.1).audit s w x.1.batch.proofs) x.2) fun y =>
          mean (run (tab ω) ((k y.1.1).serve (step E) y.1.2) y.2) fun y => ℓ y.1.2 y.2)
        (fun _ _ => mean_le_one _ fun _ => mean_le_one _ fun _ => l1 ..) fun y D' g' a₁ a₂ a₃ a₄ a₅ => same hk le_rfl fun ω ag x hx => ?_
      · rwa [length_toList, card_univ, ← add_one_mul] at this
      rw [length_toList, card_univ] at a₄ a₅
      obtain ⟨g'', l⟩ := keep_audit _ ok (u.add s y) w (y := (s, y)) (.head _) ag (pend := y.items ++ []) (by simp) g'
        (fun ⟨z, hz, c⟩ => (List.mem_cons.1 hz).elim (fun e => a₂ (by subst e; exact c)) fun hz => g.whole ⟨z, hz, c⟩)
        (List.forall_mem_cons.2 ⟨⟨a₁, a₃⟩, g.named⟩) (fun s p => (g.proved s p).imp fun _ h => ⟨.tail _ h.1, h.2⟩) x hx
      exact ⟨congrArg (List.flatMap _) (audit_b _ _ _ _ _ _ x hx).2, .inr ⟨g'', by rw [List.length_append]; dsimp only [State.core]; omega, by omega⟩⟩
end Vrf.Symmetric.Sets
