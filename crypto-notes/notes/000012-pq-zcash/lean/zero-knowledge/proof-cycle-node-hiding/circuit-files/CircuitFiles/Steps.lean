import CircuitFiles.Forms
/-! The last table is a fixed point of the steps; solved constraints hold; two runs agree where the check says so. -/
open Finset Classical
noncomputable section
namespace NodeHiding.Files.Plan
open TowerField RecursiveVerifier
local notation "ι" => algebraMap KK FF
variable (P : Plan) (S : Setup KK FF) (kl : ℕ → ℕ → List ℕ) (sel : ℕ → Bool) (E E' : Src → Tbl → FF) (wd wd' : ℕ → KK) (t t' : Tbl)

def Fix : Prop := ∀ m < P.steps.size, sel m → ∀ c, P.tm c = m + 1 → t c = P.stepVal S kl E wd (P.step m) t c
def Dep : Prop := ∀ s t t', (∀ c ∈ P.srcIns s, t c = t' c) → E s t = E s t'
variable {P S kl sel E E' wd wd' t t'}

theorem all_iff {f} : P.all f = true ↔ ∀ m < P.steps.size, f m = true := by simp [all]
theorem solve_congr {k o} (h : ∀ l ∈ forms k o, ev t l = ev t' l) : k.lhs t + ev t (rest k o) = k.lhs t' + ev t' (rest k o) := by
  rw [h _ (.head _), Con.lhs, Con.lhs, List.map_congr_left fun p m => by
    rw [h p.1 (.tail _ (List.mem_flatMap.mpr ⟨p, m, by simp⟩)), h p.2 (.tail _ (List.mem_flatMap.mpr ⟨p, m, by simp⟩))]]
theorem block_congr {u i} (h : ∀ c ∈ P.ins (.block u i), t c = t' c) :
    P.stepVal S kl E wd (.block u i) t = P.stepVal S kl E' wd' (.block u i) t' := by
  have : (P.fill i).run kl (bitAt S t u) = (P.fill i).run kl (bitAt S t' u) := by
    unfold Fill.run; congr 1; funext y; split_ifs with q
    · rw [bitAt, bitAt, h _ (List.mem_map_of_mem q)]
    · rfl
  simp only [stepVal, this]
theorem step_dep (d : P.Dep E) : ∀ st, (∀ c ∈ P.ins st, t c = t' c) → P.stepVal S kl E wd st t = P.stepVal S kl E wd st t'
  | .solve _ o, h => congrArg (put3 o) (solve_congr fun l m => ev_congr fun _ q => h _ (List.mem_flatMap.mpr ⟨l, m, q⟩))
  | .block _ _, h => block_congr h
  | .elt o s, h => congrArg (put3 o) (d s _ _ h)
  | .word _, _ => rfl
theorem fix_run (h : P.stepsOk = true) (d : P.Dep E) (t₀) :
    P.Fix S kl sel E wd (run P.tm sel (fun m => P.stepVal S kl E wd (P.step m)) t₀ P.steps.size) := fun m l s c e =>
  run_fix l s e fun _ _ a => step_dep d _ fun c q => a c
    (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (all_iff.mp h m l)).1 c q))

theorem by_some {c st} (h : P.by' c = some st) : ∃ m < P.steps.size, P.tm c = m + 1 ∧ P.step m = st := by
  unfold by' at h; split_ifs at h with q
  exact ⟨P.tm c - 1, by omega, by omega, Option.some.inj h⟩
theorem solve_val (h : P.stepsOk = true) (f : P.Fix S kl sel E wd t) {m k o} (l : m < P.steps.size) (s : sel m)
    (e : P.step m = .solve k o) : ev t (tri o) = k.lhs t + ev t (rest k o) ∧ k.Holds t := by
  have a := (Bool.and_eq_true_iff.mp (all_iff.mp h m l)).2
  simp only [e, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, List.isPerm_iff] at a
  obtain ⟨⟨⟨a, n⟩, p⟩, b⟩ := a
  have v : ∀ c ∈ o, t c = put3 o (k.lhs t + ev t (rest k o)) c := fun c q => by rw [f m l s c (a c q), e]; rfl
  have r : ev t (tri o) = k.lhs t + ev t (rest k o) := by
    rcases b with b | ⟨b, u⟩
    · exact ev_put3 b n v
    · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp b
      obtain ⟨x, hx⟩ : ∃ x, k.lhs t + ev t (rest k [c]) = ι x := by
        obtain ⟨y, hy⟩ := pure_ev (t := t) (u _ (.head _))
        have : ∀ ps : List (Lc × Lc), (∀ l ∈ ps.flatMap fun p => [p.1, p.2], pure l = true) →
            ∃ x, (ps.map fun p => ev t p.1 * ev t p.2).sum = ι x := fun ps => by
          induction ps with
          | nil => exact fun _ => ⟨0, by simp⟩
          | cons p ps ih =>
            intro h
            obtain ⟨a, ha⟩ := pure_ev (t := t) (h p.1 (by simp))
            obtain ⟨b, hb⟩ := pure_ev (t := t) (h p.2 (by simp))
            obtain ⟨x, hx⟩ := ih fun l q => h l (by rw [List.flatMap_cons]; exact List.mem_append_right _ q)
            exact ⟨a * b + x, by simp [ha, hb, hx]⟩
        obtain ⟨x, hx⟩ := this k.ps fun l q => u l (.tail _ q)
        exact ⟨x + y, by rw [Con.lhs, hx, hy, map_add]⟩
      have := pack x 0 0 0
      rw [hx] at v ⊢
      simp only [map_zero, mul_zero, add_zero] at this
      have e : t c = x := by rw [v c (.head _), put3, List.idxOf_cons_self]; exact this
      simp [tri, iF, iK_zero, iK_one, e]
  refine ⟨r, ?_⟩
  have := ev_perm (t := t) (List.filter_append_perm (fun e => decide (e.1 ∈ o)) k.c)
  rw [Con.Holds, ← this, ev_app, ev_perm p, r, add_assoc, show List.filter _ k.c = rest k o by simp [rest],
    CharTwo.add_self_eq_zero, add_zero]
theorem solved_holds (h : P.stepsOk = true) (f : P.Fix S kl (fun _ => true) E wd t) {k} (s : P.solved k = true) : k.Holds t := by
  obtain ⟨c, -, q⟩ := List.any_eq_true.mp s
  split at q; swap; · cases q
  next k' o e =>
  obtain ⟨m, l, -, e⟩ := by_some e
  exact of_decide_eq_true q ▸ (solve_val h f l rfl e).2
theorem wrote_val (f : P.Fix S kl (fun _ => true) E wd t) {l s} (h : P.wrote l s = true) : ev t (tri l) = E s t := by
  simp only [wrote, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ev_put3 h.1.1 h.1.2 fun c q => ?_
  obtain ⟨m, a, b, e⟩ := by_some (h.2 c q)
  rw [f m a rfl c b, e]; rfl

theorem agree {r gr lab env sel'} (f : P.Fix S kl sel E wd t) (f' : P.Fix S kl sel' E' wd' t')
    (ok : ∀ m, lab m = true → m < P.steps.size ∧ sel m ∧ sel' m ∧ P.agrees r gr lab env m = true)
    (he : env = true → P.Dep E ∧ ∀ s, (∀ e, s ≠ .pad e) → E s = E' s)
    (p : ∀ c, t c + t' c = t (r c) + t' (r c)) (g : ∀ c, gr c = true → t c = t' c) :
    ∀ m c, P.good gr lab m c = true → t c = t' c := by
  intro m
  induction m with
  | zero => intro c h; simp only [good, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.elim (g c) (by omega)
  | succ m ih =>
    intro c h
    simp only [good, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨⟨a, b⟩, l⟩; · exact g c h
    by_cases q : P.tm c ≤ m; · exact ih c (by simp [good, a, q, l])
    have e : P.tm c = m + 1 := by omega
    obtain ⟨n, s, s', k⟩ := ok m (by simpa [e] using l)
    have via : ∀ c, P.good gr lab m (r c) = true → t c = t' c := fun c h => by
      rw [← CharTwo.add_eq_zero, p, ih _ h, CharTwo.add_self_eq_zero]
    rw [f m n s c e, f' m n s' c e]
    unfold agrees at k
    generalize P.step m = st at k
    rcases st with ⟨k', o⟩ | ⟨u, i⟩ | ⟨o, x⟩ | i
    · exact congrArg (put3 o · c) (solve_congr fun l q => formOk_ev (List.all_eq_true.mp k l q) p ih)
    · exact congrFun (block_congr fun c q => via c (List.all_eq_true.mp k c q)) c
    · have : (∀ e, x ≠ .pad e) ∧ env = true ∧ ∀ c ∈ P.srcIns x, P.good gr lab m (r c) = true := by
        rcases x with _ | _ | _ <;> simp_all
      simp only [stepVal]
      rw [← (he this.2.1).2 x this.1, (he this.2.1).1 x t t' fun c q => via c (this.2.2 c q)]
    · cases k
theorem shows_eq {r gr env goal} (h : P.shows r gr env goal = true) (f : P.Fix S kl (fun _ => true) E wd t)
    (f' : P.Fix S kl (fun _ => true) E' wd' t') (he : env = true → P.Dep E ∧ ∀ s, (∀ e, s ≠ .pad e) → E s = E' s)
    (p : ∀ c, t c + t' c = t (r c) + t' (r c)) (g : ∀ c, gr c = true → t c = t' c) : ∀ c ∈ goal, t c = t' c := by
  simp only [shows, Bool.and_eq_true, all_iff, List.all_eq_true] at h
  refine fun c q => agree f f' (fun m l => ?_) he p g _ c (h.2 c q)
  have n : m < P.steps.size := of_decide_eq_true (Bool.and_eq_true_iff.mp l).1
  exact ⟨n, rfl, rfl, by have := h.1 m n; rwa [l] at this⟩
end NodeHiding.Files.Plan
