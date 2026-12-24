import CircuitFiles.Check
/-! Runs of steps, forms and the three words of an element. -/
open Finset Classical
noncomputable section
namespace NodeHiding.Files
open TowerField RecursiveVerifier
local notation "ι" => algebraMap KK FF

section run
variable {V : Type} {tm : ℕ → ℕ} {sel : ℕ → Bool} {f : ℕ → (ℕ → V) → ℕ → V} {t : ℕ → V}
theorem run_succ (n c) : run tm sel f t (n + 1) c = if tm c = n + 1 ∧ sel n then f n (run tm sel f t n) c else run tm sel f t n c := rfl
theorem run_keep {c} : ∀ n, (∀ m < n, ¬ (tm c = m + 1 ∧ sel m)) → run tm sel f t n c = t c
  | 0, _ => rfl
  | n + 1, h => by rw [run_succ, if_neg (h n (by omega)), run_keep n fun m l => h m (by omega)]
theorem run_late {c n} (h : tm c ≤ n) {m} (l : n ≤ m) : run tm sel f t m c = run tm sel f t n c := by
  induction l with
  | refl => rfl
  | step l ih => rw [run_succ, if_neg (fun e => by have : n ≤ _ := l; omega), ih]
/-- the last table is a fixed point of each step that reads only earlier places -/
theorem run_fix {N m c} (l : m < N) (s : sel m) (e : tm c = m + 1)
    (d : ∀ t t', (∀ c, tm c ≤ m → t c = t' c) → f m t = f m t') : run tm sel f t N c = f m (run tm sel f t N) c := by
  rw [run_late e.le l, run_succ, if_pos ⟨e, s⟩, d _ _ fun c h => (run_late h l.le).symm]
end run

instance : CharP FF 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero f2
theorem iF_kT (a) : iF (kT a) = ι (iK a) := by simp [iF, kT, iK_zero, oF]
theorem iK1 : iK 1 = 1 := iK_one
variable {t t' : Tbl} {l l' : Lc}
@[simp] theorem ev_nil : ev t [] = 0 := rfl
@[simp] theorem ev_cons (e) : ev t (e :: l) = iF e.2 * ι (t e.1) + ev t l := by simp [ev]
@[simp] theorem ev_app : ev t (l ++ l') = ev t l + ev t l' := by simp [ev]
theorem ev_congr (h : ∀ c ∈ cols l, t c = t' c) : ev t l = ev t' l :=
  congrArg List.sum (List.map_congr_left fun e m => by rw [h _ (List.mem_map_of_mem m)])
theorem ev_add : ev (t + t') l = ev t l + ev t' l := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [ev_cons, ih, Pi.add_apply, map_add]; ring
theorem ev_perm (h : l.Perm l') : ev t l = ev t l' := (h.map _).sum_eq
theorem ev_coef (s : Finset ℕ) (h : ∀ e ∈ l, e.1 ∈ s) : ev t l = ∑ c ∈ s, iF (coef l c) * ι (t c) := by
  induction l with
  | nil => simp [coef, iF_zero]
  | cons e l ih =>
    have : ∀ c, iF (coef (e :: l) c) = (if e.1 = c then iF e.2 else 0) + iF (coef l c) := fun c => by
      by_cases q : e.1 = c <;> simp [coef, q, iF_add]
    simp only [ev_cons, ih fun x m => h x (.tail _ m), this, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq,
      h e (.head _), if_true]
theorem on_zero {g} (h : on g l = true) (z : ∀ c, g c = true → t c = 0) : ev t l = 0 := by
  rw [ev_coef (cols l).toFinset fun e m => List.mem_toFinset.mpr (List.mem_map_of_mem m)]
  refine sum_eq_zero fun c m => ?_
  obtain ⟨e, m', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h e m') with q | q
  · rw [z _ q, map_zero, mul_zero]
  · rw [of_decide_eq_true q, iF_zero, zero_mul]
theorem on_ev {g} (h : on g l = true) (z : ∀ c, g c = true → t c = t' c) : ev t l = ev t' l := by
  rw [← CharTwo.add_eq_zero, ← ev_add]
  exact on_zero h fun c q => by rw [Pi.add_apply, z c q, CharTwo.add_self_eq_zero]
theorem same_ev (h : same l l' = true) : ev t l = ev t l' := by
  rw [← CharTwo.add_eq_zero, ← ev_app]; exact on_zero h nofun
theorem formOk_ev {r g} (h : Plan.formOk r g l = true) (p : ∀ c, t c + t' c = t (r c) + t' (r c)) (z : ∀ c, g c = true → t c = t' c) :
    ev t l = ev t' l := by
  have : ev (t + t') l = ev (t + t') (l.map fun e => (r e.1, e.2)) := by
    rw [ev, ev, List.map_map]; exact congrArg _ (List.map_congr_left fun e _ => congrArg (iF e.2 * ι ·) (p e.1))
  rw [← CharTwo.add_eq_zero, ← ev_add, this, ev_add, on_ev h z, CharTwo.add_self_eq_zero]
theorem ev_scale (a) : ev t (l.map fun e => (e.1, fmul a e.2)) = iF a * ev t l := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, ev_cons, ih, iF_mul]; ring
theorem isMul_ev {k a b c} (h : isMul k a b c = true) : k.Holds t ↔ ev t a * ev t b = ev t c := by
  unfold isMul at h; split at h; swap; · cases h
  next p e =>
  simp only [Bool.and_eq_true] at h
  simp only [Con.Holds, Con.lhs, e, List.map, List.sum_cons, List.sum_nil, add_zero, same_ev h.1.1, same_ev h.1.2, same_ev h.2]

theorem bas_eq (i : Fin 3) : bas i = yF ^ (i : ℕ) := by simp [bas, yF]
theorem pack (a b c : KK) (i : Fin 3) : bas.repr (ι a + yF * ι b + yF ^ 2 * ι c) i = ![a, b, c] i := by
  have : ι a + yF * ι b + yF ^ 2 * ι c = a • bas 0 + b • bas 1 + c • bas 2 := by simp [bas_eq, Algebra.smul_def, mul_comm]
  rw [this]; fin_cases i <;> simp
theorem unpack (x : FF) : ι (bas.repr x 0) + yF * ι (bas.repr x 1) + yF ^ 2 * ι (bas.repr x 2) = x := by
  conv_rhs => rw [← bas.sum_repr x]
  simp [Fin.sum_univ_three, bas_eq, Algebra.smul_def, mul_comm]
theorem ev_tri (a b c) : ev t (tri [a, b, c]) = ι (t a) + yF * ι (t b) + yF ^ 2 * ι (t c) := by
  simp [tri, iF, iK_zero, iK_one, add_assoc]
theorem len3 {o : List ℕ} (h : o.length = 3) : ∃ a b c, o = [a, b, c] := List.length_eq_three.mp h
theorem ev_put3 {o : List ℕ} {x} (h : o.length = 3) (n : o.Nodup) (e : ∀ c ∈ o, t c = put3 o x c) : ev t (tri o) = x := by
  obtain ⟨a, b, c, rfl⟩ := len3 h
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at n
  rw [ev_tri, e a (by simp), e b (by simp), e c (by simp)]
  convert unpack x <;> simp [put3, nat, List.idxOf_cons, n.1.1, n.1.2, n.2.1]
theorem pure_ev (h : pure l = true) : ∃ a, ev t l = ι a := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons e l ih =>
    simp only [pure, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, q⟩ := ih h.2
    refine ⟨iK e.2.c0 * t e.1 + a, ?_⟩
    rw [ev_cons, q, map_add, map_mul, ← iF_kT]; congr 3; exact T.ext rfl h.1.1 h.1.2
theorem ev_comp : ev t l = ev t (comp T.c0 l) + yF * ev t (comp T.c1 l) + yF ^ 2 * ev t (comp T.c2 l) := by
  have c : ∀ (f : T → K) e (l : Lc), ev t (comp f (e :: l)) = ι (iK (f e.2)) * ι (t e.1) + ev t (comp f l) := fun f e l => by
    by_cases q : f e.2 = 0#64 <;> simp [comp, q, iF_kT, iK_zero]
  induction l with
  | nil => simp [comp]
  | cons e l ih => rw [c, c, c, ev_cons, ih, iF]; simp only [oF, ← AdjoinRoot.algebraMap_eq]; ring
theorem pure_comp (f) : pure (comp f l) = true := by simp [pure, comp, kT]
theorem parts_iff {k : Con} : (∀ p ∈ parts k, p.Holds t) ↔ k.Holds t := by
  have e : ∀ ps : List (Lc × Lc), ((ps.filter fun p => p.1 ≠ [] ∧ p.2 ≠ []).map fun p => ev t p.1 * ev t p.2).sum
      = (ps.map fun p => ev t p.1 * ev t p.2).sum := fun ps => by
    induction ps with
    | nil => rfl
    | cons p ps ih => by_cases a : p.1 = [] <;> by_cases b : p.2 = [] <;> simp_all
  unfold parts; dsimp only; split_ifs with h
  · have z : k.lhs t = 0 := by rw [Con.lhs, ← e, h]; rfl
    obtain ⟨a, ha⟩ := pure_ev (t := t) (pure_comp (l := k.c) T.c0)
    obtain ⟨b, hb⟩ := pure_ev (t := t) (pure_comp (l := k.c) T.c1)
    obtain ⟨c, hc⟩ := pure_ev (t := t) (pure_comp (l := k.c) T.c2)
    rw [Con.Holds, z, ev_comp]
    simp only [List.forall_mem_cons, Con.Holds, Con.lhs, List.map_nil, List.sum_nil, ha, hb, hc, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    refine ⟨fun ⟨x, y, z⟩ => by rw [← x, ← y, ← z]; simp, fun q => ?_⟩
    have u := pack a b c
    rw [← q, map_zero] at u
    rw [show a = 0 from (u 0).symm, show b = 0 from (u 1).symm, show c = 0 from (u 2).symm]; simp
  · simp only [List.mem_singleton, forall_eq, Con.Holds, Con.lhs, e]
end NodeHiding.Files
