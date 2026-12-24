import CircuitFiles.Steps
/-! The weights that the circuit computes are multilinear in the point and read no other draw. -/
open Finset Classical
noncomputable section
namespace NodeHiding.Files
open TowerField RecursiveVerifier
local notation "ι" => algebraMap KK FF

/-- affine in each entry, and constant in those outside μ -/
def Aff (μ : ℕ) (f : (ℕ → FF) → FF) : Prop :=
  ∀ e q, ∃ a b, (∀ x, f (Function.update q e x) = a + b * x) ∧ (μ.testBit e = false → b = 0)
variable {μ ν : ℕ} {f g : (ℕ → FF) → FF}
theorem Aff.const (a : FF) : Aff μ fun _ => a := fun _ _ => ⟨a, 0, by simp, fun _ => rfl⟩
theorem Aff.mono (h : Aff μ f) (l : μ ||| ν = ν) : Aff ν f := fun e q => by
  obtain ⟨a, b, x, y⟩ := h e q
  exact ⟨a, b, x, fun z => y (by rw [← l, Nat.testBit_or] at z; exact (Bool.or_eq_false_iff.mp z).1)⟩
theorem Aff.add (h : Aff μ f) (k : Aff μ g) : Aff μ fun q => f q + g q := fun e q => by
  obtain ⟨a, b, x, y⟩ := h e q
  obtain ⟨a', b', x', y'⟩ := k e q
  exact ⟨a + a', b + b', fun z => by simp only [x, x']; ring, fun z => by rw [y z, y' z, add_zero]⟩
theorem Aff.mul (h : Aff μ f) (k : Aff ν g) (d : μ &&& ν = 0) : Aff (μ ||| ν) fun q => f q * g q := fun e q => by
  obtain ⟨a, b, x, y⟩ := h e q
  obtain ⟨a', b', x', y'⟩ := k e q
  have : b * b' = 0 := by
    have := congrArg (·.testBit e) d
    simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at this
    rcases this with z | z <;> simp [y, y', z]
  refine ⟨a * a', a * b' + b * a', fun z => by simp only [x, x']; linear_combination z ^ 2 * this, fun z => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at z
  simp [y z.1, y' z.2]
theorem Aff.entry (e) : Aff (2 ^ e) fun q => q e := fun i q => by
  by_cases h : e = i
  · subst h; exact ⟨0, 1, by simp, by simp⟩
  · exact ⟨q e, 0, by simp [h], fun _ => rfl⟩
theorem Aff.ext_eq (h : Aff μ f) {n} (d : ∀ q q', (∀ e < n, q e = q' e) → f q = f q') (q) :
    f q = ext n q (fun b => f fun e => if b.testBit e then 1 else 0) 0 := by
  have k : ∀ e p, ext e q (fun b => f fun e => if b.testBit e then 1 else 0) p
      = f fun i => if i < e then q i else if p.testBit (i - e) then 1 else 0 := fun e => by
    induction e with
    | zero => intro p; simp [ext_zero]
    | succ e ih =>
      intro p
      obtain ⟨a, b, x, -⟩ := h e fun i => if i < e + 1 then q i else if p.testBit (i - (e + 1)) then 1 else 0
      have u : ∀ (c : Bool), (fun i => if i < e then q i else if (2 * p + c.toNat).testBit (i - e) then (1 : FF) else 0)
          = Function.update (fun i => if i < e + 1 then q i else if p.testBit (i - (e + 1)) then 1 else 0) e (if c then 1 else 0) :=
        fun c => funext fun i => by
          rcases lt_trichotomy i e with l | rfl | l
          · rw [Function.update_of_ne l.ne, if_pos l, if_pos (Nat.lt_succ_of_lt l)]
          · cases c <;> simp [Nat.testBit_zero]
          · rw [Function.update_of_ne l.ne', if_neg l.not_gt, if_neg (show ¬ i < e + 1 by omega), show i - e = (i - (e + 1)) + 1 by omega,
              Nat.testBit_succ, show (2 * p + c.toNat) / 2 = p by cases c <;> simp <;> omega]
      have z := x (q e)
      rw [Function.update_eq_self_iff.mpr (by simp)] at z
      rw [ext_succ, ih, ih, show 2 * p = 2 * p + false.toNat from rfl, u, show 2 * p + false.toNat + 1 = 2 * p + true.toNat from rfl,
        u, x, x, z]
      simp only [Bool.false_eq_true, if_false, if_true]
      linear_combination (q e * a) * two0 (F := FF)
  rw [k]; exact d _ _ fun e l => by rw [if_pos l]

namespace Plan
variable {P : Plan} {S : Setup KK FF} {kl : ℕ → ℕ → List ℕ} {w t : Tbl}
theorem pad_some {c e j} (h : P.pad c = some (e, j)) : e < P.n ∧ c ∈ P.pi e ∧ j = (P.pi e).idxOf c ∧ 0 < P.tm c ∧
    P.step (P.tm c - 1) = .elt (P.pi e) (.pad e) := by
  unfold pad at h; split at h; swap; · cases h
  next l e' q =>
  split_ifs at h with a
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨a, b, rfl, d⟩ := a
  exact ⟨b, d, rfl, a, q⟩
theorem fold_at (h : P.foldOk = true) {e} (l : e < P.n) : P.wrote (P.pi e) (.pad e) = true ∧ (P.ch e).length = 3 ∧ ∀ c ∈ P.ch e, P.still c = true := by
  simp only [foldOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have := h.2 e l; tauto
theorem pad_of (h : P.foldOk = true) {e c} (l : e < P.n) (m : c ∈ P.pi e) : P.pad c = some (e, (P.pi e).idxOf c) := by
  have a := (fold_at h l).1
  simp only [wrote, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at a
  obtain ⟨n, -, b, q⟩ := by_some (a.2 c m)
  simp [pad, b, q, l, m]
theorem three (h : P.foldOk = true) {e} (l : e < P.n) : ∃ a b c a' b' c', P.pi e = [a, b, c] ∧ P.ch e = [a', b', c'] ∧
    P.pad a = some (e, 0) ∧ P.pad b = some (e, 1) ∧ P.pad c = some (e, 2) ∧ P.ren a = a' ∧ P.ren b = b' ∧ P.ren c = c' := by
  have k := fold_at h l
  simp only [wrote, Bool.and_eq_true, decide_eq_true_eq] at k
  obtain ⟨a, b, c, p⟩ := len3 k.1.1.1
  obtain ⟨a', b', c', q⟩ := len3 k.2.1
  have n := k.1.1.2
  have u := fun x m => pad_of h l (c := x) m
  simp only [p, List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at n u
  have x := u a (by simp); have y := u b (by simp); have z := u c (by simp)
  simp [List.idxOf_cons, n.1.1, n.1.2, n.2.1] at x y z
  exact ⟨a, b, c, a', b', c', p, q, x, y, z, by simp [ren, x, q], by simp [ren, y, q], by simp [ren, z, q]⟩
/-- the words of the point -/
theorem point_word (h : P.foldOk = true) {c e j} (p : P.pad c = some (e, j)) : nat (bas.repr (P.point t e)) j = t c + t (P.ren c) := by
  obtain ⟨l, m, -⟩ := pad_some p
  obtain ⟨a, b, d, a', b', d', u, v, x, y, z, x', y', z'⟩ := three h l
  have : P.point t e = ι (t a + t a') + yF * ι (t b + t b') + yF ^ 2 * ι (t d + t d') := by
    simp only [point, pt, u, v, ev_app, ev_tri, map_add]; ring
  rw [u] at m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · obtain rfl : j = 0 := by simpa [x] using p.symm
    rw [x', this]; exact pack _ _ _ 0
  · obtain rfl : j = 1 := by simpa [y] using p.symm
    rw [y', this]; exact pack _ _ _ 1
  · obtain rfl : j = 2 := by simpa [z] using p.symm
    rw [z', this]; exact pack _ _ _ 2
theorem ren_still (h : P.foldOk = true) {c e j} (p : P.pad c = some (e, j)) : P.still (P.ren c) = true := by
  obtain ⟨l, m, -⟩ := pad_some p
  obtain ⟨a, b, d, a', b', d', u, v, -, -, -, x', y', z'⟩ := three h l
  refine (fold_at h l).2.2 _ ?_
  rw [u] at m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl <;> simp [*]

theorem masked (h : P.weightsOk = true) {m μ} (e : P.mask m = some μ) : m < P.steps.size ∧ ∃ k o, P.step m = .solve k o ∧ o.length = 3 ∧
    (∀ l ∈ forms k o, P.linear m l = true ∧ P.deg m l ||| μ = μ) ∧ (∀ p ∈ k.ps, P.deg m p.1 &&& P.deg m p.2 = 0) ∧
    P.agrees P.ren (fun c => P.tm c == 0) (fun m => (P.mask m).isSome) false m = true := by
  simp only [weightsOk, Bool.and_eq_true, decide_eq_true_eq, all_iff] at h
  have l : m < P.steps.size := by
    by_contra q; rw [mask, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at e; cases e
  have := h.1.2 m l
  rw [e] at this
  refine ⟨l, ?_⟩
  generalize P.step m = st at this ⊢
  rcases st with ⟨k, o⟩ | _ | _ | _ <;> simp only [Bool.false_eq_true] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
  exact ⟨k, o, rfl, this.1.1.1, this.1.1.2, this.1.2, this.2⟩
theorem at_still {c} (h : P.still c = true) (q) : P.atPoint S kl w q c = w c := by
  simp only [still, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rw [atPoint, run_keep _ fun m _ a => by rcases h.2 with z | z <;> simp_all, h.1]
theorem at_pad (h : P.weightsOk = true) {c e j} (p : P.pad c = some (e, j)) (q) :
    P.atPoint S kl w q c = nat (bas.repr (q e)) j + w (P.ren c) := by
  rw [atPoint, run_keep _ fun m _ a => ?_, p]
  obtain ⟨μ, z⟩ := Option.isSome_iff_exists.mp a.2
  obtain ⟨-, k, o, z, -⟩ := masked h z
  have := (pad_some p).2.2.2.2
  simp [a.1, z] at this
theorem at_fix (s : P.stepsOk = true) (q) : P.Fix S kl (fun m => (P.mask m).isSome) (fun _ _ => 0) 0 (P.atPoint S kl w q) :=
  fix_run s (fun _ _ _ _ => rfl) _

theorem lin_aff {m l} (h : P.linear m l = true) (a : ∀ c x, P.atom m c = some x → Aff x.2 fun q => ev (P.atPoint S kl w q) x.1) :
    Aff (P.deg m l) fun q => ev (P.atPoint S kl w q) l := by
  have b : ∀ x ∈ P.atoms m l, Aff x.2.2 fun q => ev (P.atPoint S kl w q) x.2.1 := fun x n => by
    obtain ⟨e, -, n'⟩ := List.mem_filterMap.mp n
    obtain ⟨y, z, rfl⟩ := Option.map_eq_some_iff.mp n'
    exact a _ _ z
  unfold linear at h; unfold deg
  generalize P.atoms m l = A at h b
  have c : Aff ((A.map (·.2.2)).foldr (· ||| ·) 0) fun q =>
      ev (P.atPoint S kl w q) (A.flatMap fun a => a.2.1.map fun e => (e.1, fmul a.1 e.2)) := by
    clear h
    induction A with
    | nil => exact .const 0
    | cons x A ih =>
      simp only [List.flatMap_cons, ev_app, ev_scale, List.map_cons, List.foldr_cons]
      refine .add (((Aff.const (μ := 0) _).mul (b x (.head _)) (by simp)).mono ?_) ((ih fun y n => b y (.tail _ n)).mono ?_)
      · simp [← Nat.or_assoc]
      · rw [Nat.or_comm, Nat.or_assoc, Nat.or_self]
  convert c.add (.const (ev w (l ++ A.flatMap fun a => a.2.1.map fun e => (e.1, fmul a.1 e.2)))) using 2 with q
  rw [← on_ev h fun c z => at_still z q, ev_app, add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
theorem atom_aff (s : P.stepsOk = true) (h : P.weightsOk = true) (f : P.foldOk = true) :
    ∀ m c x, P.atom m c = some x → Aff x.2 fun q => ev (P.atPoint S kl w q) x.1 := by
  intro m
  induction m using Nat.strong_induction_on with | _ m ih =>
  intro c x a
  unfold atom at a; split at a
  next e p =>
    cases a
    obtain ⟨a, b, d, a', b', d', u, -, x, y, z, -⟩ := three f (pad_some p).1
    convert (Aff.entry e).add (.const (ev (w ∘ P.ren) (tri (P.pi e)))) using 2 with q
    rw [← unpack (q e)]
    simp only [u, ev_tri, at_pad h x, at_pad h y, at_pad h z, map_add, Function.comp]
    simp only [nat, Nat.ofNat_pos, Nat.one_lt_ofNat, Nat.reduceLT, dif_pos, unpack]
    have := unpack (q e)
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    linear_combination this
  next k o μ _ b e =>
    split_ifs at a with r
    cases a
    obtain ⟨n, l, z, b⟩ := by_some b
    rw [z, Nat.add_sub_cancel] at e
    obtain ⟨-, k', o', b', -, u, v, -⟩ := masked h e
    rw [b] at b'; cases b'
    have g := fun l (q : l ∈ forms k o) => lin_aff (S := S) (kl := kl) (w := w) (u l q).1 (ih n (by omega))
    simp only [fun q => (solve_val s (at_fix (S := S) (kl := kl) (w := w) s q) l (by simp [e]) b).1]
    refine .add ?_ ((g _ (.head _)).mono (u _ (.head _)).2)
    have : ∀ ps : List (Lc × Lc), (∀ p ∈ ps, p ∈ k.ps) → Aff μ fun q => (ps.map fun p =>
        ev (P.atPoint S kl w q) p.1 * ev (P.atPoint S kl w q) p.2).sum := fun ps => by
      induction ps with
      | nil => exact fun _ => .const 0
      | cons p ps ih =>
        intro y
        have m1 : p.1 ∈ forms k o := .tail _ (List.mem_flatMap.mpr ⟨p, y p (.head _), by simp⟩)
        have m2 : p.2 ∈ forms k o := .tail _ (List.mem_flatMap.mpr ⟨p, y p (.head _), by simp⟩)
        simp only [List.map_cons, List.sum_cons]
        exact .add (((g _ m1).mul (g _ m2) (v p (y p (.head _)))).mono (by rw [Nat.or_assoc, (u _ m2).2, (u _ m1).2]))
          (ih fun p n => y p (.tail _ n))
    exact this _ fun _ n => n
  next => cases a

/-- On any table t that agrees with w outside the changed words and is a fixed point of the steps, the weight of claim i
is the multilinear extension of its values on Boolean points. -/
theorem weight_eq (s : P.stepsOk = true) (h : P.weightsOk = true) (f : P.foldOk = true) {E wd}
    (x : P.Fix S kl (fun _ => true) E wd t) (k : ∀ c, P.tm c = 0 → t c = w c) {i} (l : i < P.weight.ps.length) :
    ev t (P.weight.ps.getD i ([], [])).1 = ext P.n (P.point t) (P.weights S kl w i) 0 := by
  have m : P.weight.ps.getD i ([], []) ∈ P.weight.ps := by rw [List.getD_eq_getElem _ _ l]; exact List.getElem_mem l
  have a := h
  simp only [weightsOk, Bool.and_eq_true, List.all_eq_true] at a
  obtain ⟨a, b⟩ := a.2 _ m
  have p : ∀ c, t c + P.atPoint S kl w (P.point t) c = t (P.ren c) + P.atPoint S kl w (P.point t) (P.ren c) := fun c => by
    rcases e : P.pad c with _ | ⟨e', j⟩
    · simp [ren, e]
    · rw [at_pad h e, at_still (ren_still f e), point_word f e]
      linear_combination (t c) * two0 (F := KK)
  have g : ∀ c, (P.tm c == 0) = true → t c = P.atPoint S kl w (P.point t) c := fun c z => by
    have z := beq_iff_eq.mp z
    rw [k c z, at_still]
    rcases e : P.pad c with _ | ⟨e', j⟩
    · simp [still, e, z]
    · have := (pad_some e).2.2.2.1; omega
  rw [formOk_ev b p (agree (env := false) x (at_fix s _) (fun m z => ?_) nofun p g _)]
  · refine (lin_aff a (atom_aff s h f _)).ext_eq (fun q q' z => ?_) _
    unfold atPoint; congr 2; funext c
    rcases e : P.pad c with _ | ⟨e', j⟩
    · rfl
    · simp only [z e' (pad_some e).1]
  · obtain ⟨μ, y⟩ := Option.isSome_iff_exists.mp z
    obtain ⟨u, -, -, -, -, -, -, v⟩ := masked h y
    exact ⟨u, rfl, z, v⟩
end Plan
end NodeHiding.Files
