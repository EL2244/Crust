import MaskedHiding.QuantumExtractionTools
import MaskedHiding.SeededMaskHops
/-! call counts: birthday bound, reductions, Sim -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law Adv
variable {Pt Pd Val α β Rq Rc Out Z Y In Dg : Type}

def Cl (π : Val → Z) (H : Pt → Val) (S : Pt → Prop) : Prop := ∃ x x', S x ∧ S x' ∧ x ≠ x' ∧ π (H x) = π (H x')

theorem birthday_aux [Finite Pt] [Finite Val] [Nonempty Val] (π : Val → Z) {p : ℝ} (p0 : 0 ≤ p)
    (hp : ∀ z, ((unif Val).Pr fun y => π y = z) ≤ p) {c : ℕ} {F : (Pt → Val) → Law (α × List Pt)}
    (h : OAlg c F) : ∀ (S : List Pt) (g : Pt → Val),
    ((unif (Pt → Val)).E fun H => (F fun x => if x ∈ S then g x else H x).Pr fun r =>
      Cl π (fun x => if x ∈ S then g x else H x) fun x => x ∈ S ∨ x ∈ r.2)
    ≤ (if Cl π g (· ∈ S) then 1 else 0) + (c * S.length + c ^ 2 / 2) * p := by
  induction h with
  | done c a =>
    intro S g
    refine E_le _ fun H => le_add_of_le_of_nonneg ?_ (by positivity)
    simp only [Pr, E_ret, List.not_mem_nil, or_false]
    split_ifs with u v
    · exact le_rfl
    · obtain ⟨x, x', a, b, n, e⟩ := u
      exact (v ⟨x, x', a, b, n, by simpa [a, b] using e⟩).elim
    · norm_num
    · exact le_rfl
  | coin c μ k _ ih =>
    intro S g
    simp only [Pr, E_bind] at ih ⊢
    rw [E_comm]; exact E_le _ fun b => ih b S g
  | call c x k _ ih =>
    intro S g
    have n0 : (0:ℝ) ≤ S.length := by positivity
    have c0 : (0:ℝ) ≤ c := by positivity
    by_cases m : x ∈ S
    · refine le_trans (le_of_eq (E_congr _ fun H => ?_)) ((ih (g x) S g).trans ?_)
      · simp only [Pr, E_map, if_pos m]
        refine E_congr _ fun r => ?_
        congr 3; funext z; simp only [List.mem_cons, eq_iff_iff]
        constructor
        · rintro (a | rfl | a) <;> tauto
        · tauto
      · push_cast; nlinarith [mul_nonneg n0 p0, mul_nonneg c0 p0]
    · rw [E_updS x]
      refine le_trans (E_mono _ fun y => le_trans (le_of_eq (E_congr _ fun H => ?_))
        (ih y (x :: S) (Function.update g x y))) ?_
      · have e : (fun z => if z ∈ S then g z else Function.update H x y z)
            = fun z => if z ∈ x :: S then Function.update g x y z else H z := by
          funext z; by_cases u : z = x
          · subst u; simp [m]
          · simp [u]
        simp only [Pr, E_map, if_neg m, Function.update_self, e]
        refine E_congr _ fun r => ?_
        congr 3; funext z; simp only [List.mem_cons, eq_iff_iff]; tauto
      · rw [E_add, E_const]
        have a : ((unif Val).E fun y => if Cl π (Function.update g x y) (· ∈ x :: S) then (1:ℝ) else 0)
            ≤ (if Cl π g (· ∈ S) then 1 else 0) + S.length * p := by
          split_ifs with u
          · exact le_add_of_le_of_nonneg (E_le _ fun y => by split_ifs <;> norm_num) (by positivity)
          · rw [zero_add]
            refine le_trans (Pr_mono _ fun y _ ⟨z, z', a, b, n, e⟩ => ?_)
              (Pr_list (unif Val) (fun z y => π y = π (g z)) (fun z => hp _) S)
            by_cases c1 : z = x <;> by_cases c2 : z' = x
            · exact (n (c1.trans c2.symm)).elim
            · exact ⟨z', by simpa [c2] using b, by simpa [c1, c2] using e⟩
            · exact ⟨z, by simpa [c1] using a, by simpa [c1, c2] using e.symm⟩
            · exact (u ⟨z, z', by simpa [c1] using a, by simpa [c2] using b, n, by simpa [c1, c2] using e⟩).elim
        push_cast [List.length_cons]; nlinarith

theorem birthday [Finite Pt] [Finite Val] [Nonempty Val] (π : Val → Z) {p : ℝ} (p0 : 0 ≤ p)
    (hp : ∀ z, ((unif Val).Pr fun y => π y = z) ≤ p) {c : ℕ} {F : (Pt → Val) → Law (α × List Pt)}
    (h : OAlg c F) : ((unif (Pt → Val)).E fun H => (F H).Pr fun r => Cl π H (· ∈ r.2)) ≤ c ^ 2 / 2 * p := by
  obtain ⟨g⟩ : Nonempty (Pt → Val) := inferInstance
  simpa [Cl] using birthday_aux π p0 hp h [] g

theorem tree_alg (D : Adv Pt Val Empty Empty Out) : ∀ c, D.Calls c →
    OAlg c fun H => ret ((), D.called H Empty.elim) := by
  induction D with
  | done o => intro c _; exact .done _ _
  | req q => exact q.elim
  | call x k ih =>
    intro c h
    have := (OAlg.call _ x _ fun y => ih y _ (h.2 y)).mono c (by have := h.1; omega)
    convert this using 2 with H
    exact ext_E fun f => by simp [called]

theorem asked_nil (C : ℕ) (h : Pt → Val) (a : Rq → Rc) (A : Adv Pt Val Rq Rc Out) :
    ∀ c, C < c → A.Early C c → A.asked h a = [] := by
  induction A with
  | done o => intros; rfl
  | call x k ih => intro c l e; exact ih _ _ (by omega) (e _)
  | req q k ih => intro c l e; have := e.1; omega

theorem game_alg (ρ : Pt → Pd ⊕ Val) (a : Rq → Rc) (D : Rq → Adv Pd Val Empty Empty Dg) {c : ℕ}
    (hD : ∀ q, (D q).Calls c) (C : ℕ) (A : Adv Pt Val Rq Rc Out) : ∀ c0 n, A.Early C c0 → A.Reqs n →
    ∃ l : (Pd → Val) → List Pd, OAlg (C - c0 + n * c) (fun H => ret ((), l H)) ∧
      ∀ H, ∀ q ∈ A.asked (fun x => Sum.elim H id (ρ x)) a, ∀ x ∈ (D q).called H Empty.elim, x ∈ l H := by
  induction A with
  | done o => intro c0 n _ _; exact ⟨fun _ => [], .done _ _, by simp [asked]⟩
  | call x k ih =>
    intro c0 n e b
    by_cases z : C < c0 + 1
    · exact ⟨fun _ => [], .done _ _, fun H q m => by
        simp only [asked] at m; rw [asked_nil C _ _ _ _ z (e _)] at m; cases m⟩
    choose l hl using fun y => ih y _ n (e y) (b y)
    cases u : ρ x with
    | inl x' =>
      refine ⟨fun H => x' :: l (H x') H, ?_, fun H q m w mw => List.mem_cons_of_mem _
        ((hl _).2 H q (by simpa only [asked, u, Sum.elim_inl] using m) w mw)⟩
      have := (OAlg.call _ x' _ fun y => (hl y).1).mono (C - c0 + n * c) (by omega)
      convert this using 2 with H
      exact ext_E fun f => by simp
    | inr y => exact ⟨l y, (hl y).1.mono _ (by omega), fun H q m =>
        (hl _).2 H q (by simpa only [asked, u, Sum.elim_inr, id] using m)⟩
  | req q k ih =>
    intro c0 n e b
    obtain ⟨l, hl⟩ := ih (a q) c0 _ (e.2 _) (b.2 _)
    refine ⟨fun H => (D q).called H Empty.elim ++ l H, ?_, fun H q' m w mw => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := b.1; omega⟩
      have := ((tree_alg _ c (hD q)).seq fun _ => hl.1).mono (C - c0 + (n + 1) * c)
        (by simp only [Nat.add_sub_cancel, Nat.add_mul]; omega)
      convert this using 2 with H
      exact ext_E fun f => by simp
    · simp only [asked, List.mem_cons, List.mem_append] at m ⊢
      rcases m with rfl | m
      · exact Or.inl mw
      · exact Or.inr (hl.2 H q' m w mw)

def Comp (c : ℕ) (f : (Pt → Val) → Law α) : Prop := ∃ F, Computes c F f

theorem Comp.mono {c c' : ℕ} {f : (Pt → Val) → Law α} (h : Comp c f) (le : c ≤ c') : Comp c' f :=
  h.imp fun _ h => ⟨h.1.mono _ le, h.2⟩
theorem Comp.pure (c : ℕ) (a : α) : Comp c fun _ : Pt → Val => ret a :=
  ⟨_, .done c a, fun _ => ext_E fun f => by simp⟩
theorem Comp.coin {c : ℕ} (μ : Law β) {f : β → (Pt → Val) → Law α} (h : ∀ b, Comp c (f b)) :
    Comp c fun H => μ.bind fun b => f b H := by
  choose F hF using h
  exact ⟨_, .coin c μ F fun b => (hF b).1, fun H => ext_E fun g => by simp only [← (hF _).2, E_map, E_bind]⟩
theorem Comp.call {c : ℕ} (x : Pt) {f : Val → (Pt → Val) → Law α} (h : ∀ y, Comp c (f y)) :
    Comp (c + 1) fun H => f (H x) H := by
  choose F hF using h
  exact ⟨_, .call c x F fun b => (hF b).1, fun H => by rw [Reproofs.map_map]; exact (hF _).2 H⟩
theorem Comp.seq {c c' : ℕ} {g : (Pt → Val) → β} (hg : Comp c fun H => ret (g H))
    {f : β → (Pt → Val) → Law α} (h : ∀ b, Comp c' (f b)) : Comp (c' + c) fun H => f (g H) H := by
  choose F hF using h
  obtain ⟨G, hG⟩ := hg
  refine ⟨_, hG.1.seq fun b => (hF b).1, fun H => ext_E fun u => ?_⟩
  have := congrArg (fun μ => Law.E μ fun b => (f b H).E u) (hG.2 H)
  simp only [E_map, E_ret] at this
  rw [← this]
  simp only [← (hF _).2, E_map, E_bind]
theorem Comp.list [Nonempty Val] (l : List Pt) : ∀ f : (Pt → Val) → Law α,
    (∀ H H', (∀ p ∈ l, H p = H' p) → f H = f H') → Comp l.length f := by
  induction l with
  | nil =>
    intro f h
    obtain ⟨H0⟩ : Nonempty (Pt → Val) := inferInstance
    convert Comp.coin (f H0) fun a => Comp.pure (Pt := Pt) (Val := Val) 0 a using 2 with H
    rw [h H H0 (by simp)]; exact (map_id' _).symm
  | cons x l ih =>
    intro f h
    have := Comp.call x fun y => ih (fun H => f (Function.update H x y)) fun H H' e => h _ _ fun p m => by
        by_cases c : p = x
        · simp [c]
        · simp [c, e p (by simpa [c] using m)]
    simpa only [Function.update_eq_self, List.length_cons] using this
theorem Comp.all [Nonempty Val] {J : Type} [Fintype J] {c : ℕ} {g : J → (Pt → Val) → β}
    (h : ∀ j, Comp c fun H => ret (g j H)) : Comp (Fintype.card J * c) fun H => ret fun j => g j H := by
  obtain ⟨H0⟩ : Nonempty (Pt → Val) := inferInstance
  have key : ∀ l : List J, Comp (l.length * c) fun H => ret fun j => if j ∈ l then g j H else g j H0 := by
    intro l
    induction l with
    | nil => simpa using Comp.pure 0 fun j => g j H0
    | cons j l ih =>
      have := (ih.seq fun t => (h j).seq fun b => Comp.pure 0 (Function.update t j b)).mono
        (c' := (j :: l).length * c) (by simp [Nat.add_mul]; omega)
      convert this using 3 with H
      funext i; by_cases e : i = j
      · subst e; simp
      · simp [e]
  simpa using key univ.toList

theorem Comp.via {Pt' Val' : Type} (i : Pt → Pt') (g : Val' → Val) {c : ℕ} {f : (Pt → Val) → Law α} (h : Comp c f) :
    Comp c fun E : Pt' → Val' => f fun p => g (E (i p)) := by
  obtain ⟨F, hF, e⟩ := h
  obtain rfl : f = fun H => (F H).map Prod.fst := funext fun H => (e H).symm
  clear e
  induction hF with
  | done c a => convert Comp.pure (Pt := Pt') (Val := Val') c a using 2; exact ext_E fun f => by simp
  | call c x k _ ih =>
    convert Comp.call (i x) fun y => ih (g y) using 2
    exact Reproofs.map_map _ _ _
  | coin c μ k _ ih =>
    convert Comp.coin μ ih using 2
    exact ext_E fun f => by simp only [E_map, E_bind]

theorem red_comp (h : Pt → Val) (ρ : Rq → Pd ⊕ Y) (ans : Rq → Y → Rc) (A : Adv Pt Val Rq Rc Out) :
    ∀ n, A.Reqs n → Comp n fun H : Pd → Y => ret (A.eval h fun q => ans q (Sum.elim H id (ρ q))) := by
  induction A with
  | done o => intro n _; exact Comp.pure _ _
  | call x k ih => intro n b; exact ih _ n (b _)
  | req q k ih =>
    intro n b
    have := b.1
    simp only [eval]
    cases ρ q with
    | inl x => exact (Comp.call x fun y => ih (ans q y) _ (b.2 _)).mono (by omega)
    | inr y => exact (ih (ans q y) _ (b.2 _)).mono (by omega)

theorem loop_comp {τ An : Type} (F : (Pt → Val) → τ → List An → τ × Option An)
    (ok : (Pt → Val) → List An → Prop) {c : ℕ → ℕ} {c' : ℕ}
    (h : ∀ t as, Comp (c as.length) fun H => ret (F H t as)) (h' : ∀ as, Comp c' fun H => ret (ok H as)) :
    ∀ k t as, Comp (∑ i ∈ range k, (c (as.length + i) + c')) fun H => ret (loop (F H) (ok H) k t as)
  | 0, t, as => Comp.pure _ _
  | k + 1, t, as => by
    refine ((h t as).seq (c' := ∑ i ∈ range k, (c (as.length + 1 + i) + c') + c')
      (f := fun r H => ret (r.2.elim (r.1, as, none) fun a =>
        if ok H (a :: as) then loop (F H) (ok H) k r.1 (a :: as) else (r.1, as, some a))) fun r => ?_).mono ?_
    · rcases r with ⟨t', _ | a⟩
      · exact Comp.pure _ _
      · simp only [Option.elim_some]
        refine (h' (a :: as)).seq (f := fun b H => ret (if b then loop (F H) (ok H) k t' (a :: as)
          else (t', as, some a))) fun b => ?_
        split_ifs
        · exact loop_comp F ok h h' k t' (a :: as)
        · exact Comp.pure _ _
    · rw [sum_range_succ']
      simp only [add_assoc, add_comm 1, add_zero]
      omega

section sim
variable {X P0 Pf Nn Sn St Wd : Type} [LinearOrder Nn]

section
variable {W Ω Msg J A V : Type} [AddCommGroup A] [AddCommGroup V] (I : Iop W Ω Msg Val Nn Sn St J A V)

/-- I with the relation, the provers' messages and columns, the nonce rule and the early tests of I' -/
def Iop.over (I' : Iop W Ω Msg Val Nn Sn St J A V) : Iop W Ω Msg Val Nn Sn St J A V :=
  {I with R := I'.R, P := I'.P, Ps := fun y => {I'.Ps y with mask := (I.Ps y).mask}, pass := I'.pass, go := I'.go}

theorem search_congr (as : List (Nn × Val)) {l l' : Nn → Val}
    (h : ∀ ν, I.cap as.length ν → l ν = l' ν) : I.search as l = I.search as l' := by
  unfold Iop.search
  have e : (fun ν => I.cap as.length ν ∧ I.pass (as.map Prod.snd) (l ν))
      = fun ν => I.cap as.length ν ∧ I.pass (as.map Prod.snd) (l' ν) :=
    funext fun ν => propext (and_congr_right fun c => by rw [h ν c])
  rw [e]; unfold first
  split_ifs with u
  · simp only [Option.map_some, h _ u.choose_spec.1.1]
  · rfl

def stepL (H : Pts P0 St Wd Sn Nn → Val) (y : Val)
    (t : (St × Wd × Sn → Option (Nn × Val)) × List ((St × Wd × Sn) × Nn)) (as : List (Nn × Val))
    (p : St × Wd × Sn) : ((St × Wd × Sn → Option (Nn × Val)) × List ((St × Wd × Sn) × Nn)) × Option (Nn × Val) :=
  let r := I.simG y t.1 as p fun ν => H (.inr (p, ν))
  ((r.1, (r.2.map fun a => (p, a.1)).toList ++ t.2), r.2)

theorem line_comp [Nonempty Val] (y t as p) (l : List Nn) (hl : ∀ ν, I.cap as.length ν → ν ∈ l) :
    Comp l.length fun H : Pts P0 St Wd Sn Nn → Val => ret (stepL I H y t as p) := by
  refine (Comp.list (l.map fun ν => Sum.inr (p, ν)) _ fun H H' e => ?_).mono (by simp)
  have e' := fun ν c => e _ (List.mem_map_of_mem (hl ν c))
  simp only [stepL, Iop.simG, search_congr I as e']
  rw [search_congr I as (l := vw (t.1 p) fun ν => H (.inr (p, ν)))
    (l' := vw (t.1 p) fun ν => H' (.inr (p, ν))) fun ν c => by
    unfold vw; cases t.1 p <;> simp [Function.update_apply, e' ν c]]
end

variable {W Ω Msg J A V Z : X → Type} [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)]
  (I : (P0 → Val) → ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)

theorem sim_comp [Finite Val] [Nonempty Val] (x : X) (I₀ : Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
    {ch ci ca co cd : ℕ} {w : ℕ → ℕ} (hI : ∀ H0, I H0 x = I₀.over (I H0 x))
    (hh : ∀ j a, Comp ch fun H : Pts P0 St Wd Sn Nn → Val => ret ((K (fun p => H (.inl p)) x).h j a))
    (hi : Comp ci fun H : Pts P0 St Wd Sn Nn → Val => ret (K (fun p => H (.inl p)) x).init)
    (ha : ∀ T d ms o, Comp ca fun H : Pts P0 St Wd Sn Nn → Val => ret ((K (fun p => H (.inl p)) x).ab T d ms o))
    (ho : ∀ r, Comp co fun H : Pts P0 St Wd Sn Nn → Val => ret ((K (fun p => H (.inl p)) x).out r))
    (hd : ∀ y ω cs, Comp cd fun H : Pts P0 St Wd Sn Nn → Val => let I' := I (fun p => H (.inl p)) x
      ret ((I'.Ps y).col ω, (I'.Ps y).view ω cs, I'.pass cs, I'.go cs))
    (hw : ∀ i, ∃ l : List Nn, l.length ≤ w i ∧ ∀ ν, I₀.cap i ν → ν ∈ l) (s) :
    Comp (co + ∑ i ∈ range I₀.n, (w i + ca + 2 * cd) + ci + Fintype.card (J x) * ch + 2 * cd)
      fun H => simL (I fun p => H (.inl p)) K H s x := by
  let I' := fun H : Pts P0 St Wd Sn Nn → Val => I₀.over (I (fun p => H (.inl p)) x)
  let vs := fun (H : Pts P0 St Wd Sn Nn → Val) y ω => ((I (fun p => H (.inl p)) x).Ps y).view ω
  have lp : ∀ y ω T d (sh : List (Msg x) → J x → Option (V x)) ini,
      Comp (∑ i ∈ range I₀.n, ((w (0 + i) + ca + cd) + (0 + cd))) fun H : Pts P0 St Wd Sn Nn → Val =>
        ret (loop (fun t as => stepL (I' H) H y t as
        (as.head?.elim ini fun a => I₀.nxt a.2, (K (fun p => H (.inl p)) x).ab T d (vs H y ω (as.map Prod.snd))
          (sh (vs H y ω (as.map Prod.snd))), I₀.num as.length))
          (fun as => (I (fun p => H (.inl p)) x).go (as.map Prod.snd)) I₀.n s.1 []) := by
    intro y ω T d sh ini
    refine loop_comp (c := fun i => w i + ca + cd) _ _ (fun t as => ?_)
      (fun as => (hd y ω (as.map Prod.snd)).seq fun v => Comp.pure 0 v.2.2.2) I₀.n s.1 []
    obtain ⟨l, le, hl⟩ := hw as.length
    exact (hd y ω (as.map Prod.snd)).seq fun v => (ha T d v.2.1 (sh v.2.1)).seq fun wd =>
      (line_comp {I₀ with pass := fun _ => v.2.2.1} y t as
        (as.head?.elim ini fun a => I₀.nxt a.2, wd, I₀.num as.length) l hl).mono le
  have ex : ∀ y ω T d (sh : List (Msg x) → J x → Option (V x)),
      Comp (0 + co + cd + (∑ i ∈ range I₀.n, ((w (0 + i) + ca + cd) + (0 + cd))) + ci)
        fun H : Pts P0 St Wd Sn Nn → Val =>
        ret (exe (I' H) (K (fun p => H (.inl p)) x) (vs H y ω) T d sh (stepL (I' H) H y) s.1) := by
    intro y ω T d sh
    exact hi.seq fun ini => (lp y ω T d sh ini).seq fun r => (hd y ω (r.2.1.map Prod.snd)).seq fun v =>
      (ho (T, d, v.2.1, r.2.1, r.2.2, sh v.2.1)).seq fun o => Comp.pure 0 (o, r.1)
  have := Comp.coin I₀.star fun y => Comp.coin I₀.key fun T => Comp.coin (I₀.Ps y).mask fun ω =>
    Comp.coin (Law.pi fun _ : J x => I₀.salt) fun sl => (hd y ω []).seq fun v =>
    (Comp.all fun j => hh j (v.1 j + T (sl j), sl j)).seq fun d =>
      (ex y ω T d fun ms j => (I₀.opens ms j).map fun _ => sl j).seq
        fun a => Comp.pure 0 (a.1, a.2, x :: s.2)
  refine Comp.mono ?_ (show 0 + (0 + co + cd + (∑ i ∈ range I₀.n, ((w (0 + i) + ca + cd) + (0 + cd))) + ci)
    + Fintype.card (J x) * ch + cd ≤ _ by simp only [zero_add, two_mul, add_assoc]; omega)
  convert this using 2 with H
  unfold simL
  rw [hI]
  refine ext_E fun f => ?_
  simp only [attempt, E_bind, E_map, E_ret]
  rfl
end sim
end MaskedHiding
