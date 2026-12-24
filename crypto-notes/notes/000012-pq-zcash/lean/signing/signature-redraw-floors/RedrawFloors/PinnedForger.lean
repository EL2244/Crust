import RedrawFloors.PinningRuleBound
/-! The forger. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

def lisD (r : X → Option Y) : List (X × Y) := (univ.filter fun p : X × Y => r p.1 = some p.2).toList
lemma mem_lisD {r : X → Option Y} {x y} : (x, y) ∈ lisD r ↔ r x = some y := by simp [lisD]

def rejD (x : X) (p : Y → Prop) (k : Y → ℕ → Late X Y M S) : ℕ → Late X Y M S
  | 0 => .giveup
  | n + 1 => .sample x fun y => if p y then k y n else rejD x p k n
lemma rejD_calls (x : X) (p : Y → Prop) {k : Y → ℕ → Late X Y M S} {b : ℕ}
    (hk : ∀ y n, (k y n).Calls (n + b)) : ∀ n, (rejD x p k n).Calls (n + b)
  | 0 => trivial
  | n + 1 => ⟨by omega, fun y => by
      rw [show n + 1 + b - 1 = n + b by omega]
      dsimp only
      split_ifs
      · exact hk y n
      · exact rejD_calls x p hk n⟩

lemma pinset_sub (rule : List (X × Y) → X → Y → Prop) (Z : Finset X) (f : X → Y) {x : X} :
    ∀ (xs : List X) (p : List (X × Y)), x ∈ pinset rule Z f xs p → x ∈ xs ∧ x ∉ Z
  | [], _, h => by simp [pinset] at h
  | z :: xs, p, h => by
      rcases mem_union.1 h with h | h
      · split_ifs at h with H
        · rw [mem_singleton.1 h]; exact ⟨by simp, H.1⟩
        · simp at h
      · exact ⟨List.mem_cons_of_mem _ (pinset_sub rule Z f xs _ h).1, (pinset_sub rule Z f xs _ h).2⟩

section win
variable (μ : X → Law Y) (G : ℝ) (goal : (X → Option Y) → Prop)
/-- From the table r of real cells the goal is reached by planting at most k cells, each time from
a set of values of mass at least 1/G. -/
def WD : ℕ → (X → Option Y) → Prop
  | 0, r => goal r
  | k + 1, r => WD k r ∨ ∃ x, 1 ≤ G * (μ x).E fun y => ind (WD k (Function.update r x (some y)))

def plantD (kont : (X → Option Y) → Late X Y M S) : ℕ → (X → Option Y) → ℕ → Late X Y M S
  | 0, r, _ => kont r
  | k + 1, r, n =>
      if h : ∃ x, 1 ≤ G * (μ x).E fun y => ind (WD μ G goal k (Function.update r x (some y))) then
        rejD h.choose (fun y => WD μ G goal k (Function.update r h.choose (some y)))
          (fun y n' => plantD kont k (Function.update r h.choose (some y)) n') n
      else plantD kont k r n
lemma plantD_calls {kont : (X → Option Y) → Late X Y M S} {b : ℕ} (hk : ∀ r, (kont r).Calls b) :
    ∀ k r n, (plantD μ G goal kont k r n).Calls (n + b)
  | 0, _, _ => (hk _).mono (by omega)
  | k + 1, r, n => by
      unfold plantD
      split_ifs
      · exact rejD_calls _ _ (fun _ _ => plantD_calls hk k _ _) n
      · exact plantD_calls hk k _ _

lemma WD_zero {r} (h : goal r) : ∀ k, WD μ G goal k r
  | 0 => h
  | k + 1 => Or.inl (WD_zero h k)

variable (k : ℕ) (r0 : X → Option Y)
def ruD : List (X × Y) → X → Option Y
  | [] => r0
  | a :: p => if WD μ G goal (k - p.length - 1) (Function.update (ruD p) a.1 (some a.2)) then ruD p
      else Function.update (ruD p) a.1 (some a.2)
def RuleD (p : List (X × Y)) (x : X) (y : Y) : Prop :=
  (¬ WD μ G goal (k - p.length) (ruD μ G goal k r0 p) ∧ p.length < k) ∧
    WD μ G goal (k - p.length - 1) (Function.update (ruD μ G goal k r0 p) x (some y))

lemma RuleD_mass (hG : 0 < G) (p x) : ((μ x).E fun y => ind (RuleD μ G goal k r0 p x y)) ≤ G⁻¹ := by
  by_cases h : ¬ WD μ G goal (k - p.length) (ruD μ G goal k r0 p) ∧ p.length < k
  · have h1 := h.1
    rw [show k - p.length = (k - p.length - 1) + 1 by have := h.2; omega, WD, not_or, not_exists] at h1
    have h2 := not_le.1 (h1.2 x)
    refine (Law.E_mono _ fun y => ind_mono And.right).trans ?_
    rw [← one_div, le_div_iff₀' hG]; exact h2.le
  · exact Law.E_le _ fun y => by rw [ind_neg fun H : RuleD μ G goal k r0 p x y => h H.1]; positivity

variable {μ G goal k r0}
lemma ruD_lose (h : ¬ WD μ G goal k r0) : ∀ p : List (X × Y), p.length ≤ k →
    ¬ WD μ G goal (k - p.length) (ruD μ G goal k r0 p)
  | [], _ => h
  | a :: p, hp => by
      simp only [List.length_cons] at hp
      have ih := ruD_lose h p (by omega)
      rw [show k - (a :: p).length = k - p.length - 1 by simp; omega, ruD]
      split_ifs with H
      · rw [show k - p.length = (k - p.length - 1) + 1 by omega] at ih
        exact fun H' => ih (Or.inl H')
      · exact H
lemma ruD_keep {f : X → Y} {x : X} {p} (h : ruD μ G goal k r0 p x = some (f x)) :
    ∀ u : List (X × Y), (∀ a ∈ u, a.2 = f a.1) → ruD μ G goal k r0 (u ++ p) x = some (f x)
  | [], _ => h
  | a :: u, hu => by
      have ih := ruD_keep h u fun b hb => hu b (by simp [hb])
      rw [List.cons_append, ruD]
      split_ifs
      · exact ih
      · by_cases e : x = a.1
        · rw [e, Function.update_self, hu a (by simp)]
        · rw [Function.update_of_ne e, ih]
lemma ruD_real (h : ¬ WD μ G goal k r0) (f : X → Y) (Z : Finset X) (P : List (X × Y)) {x : X}
    (hZ : x ∉ Z) : ∀ (xs : List X) (p : List (X × Y)), xs.length + (p ++ P).length ≤ k → x ∈ xs →
    x ∉ p.map Prod.fst → x ∉ pinset (fun p => RuleD μ G goal k r0 (p ++ P)) Z f xs p →
    ruD μ G goal k r0 ((xs.map fun z => (z, f z)).reverse ++ (p ++ P)) x = some (f x)
  | [], _, _, hx, _, _ => by simp at hx
  | z :: xs, p, hl, hx, hp, hn => by
      simp only [pinset, mem_union, not_or] at hn
      simp only [List.length_cons] at hl
      rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      by_cases e : x = z
      · subst e
        refine ruD_keep ?_ _ fun a ha => ?_
        · rw [ruD, if_neg, Function.update_self]
          intro H
          exact hn.1 (by rw [if_pos ⟨hZ, hp, ⟨ruD_lose h _ (by omega), by omega⟩, H⟩]; simp)
        · simp only [List.mem_reverse, List.mem_map] at ha
          obtain ⟨b, -, rfl⟩ := ha; rfl
      · exact ruD_real h f Z P hZ xs ((z, f z) :: p) (by simp only [List.cons_append, List.length_cons]; omega)
          ((List.mem_cons.1 hx).resolve_left e) (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨e, hp⟩) hn.2
end win

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

lemma win_rejD (pk : PK) (ms : List M) (x : X) (p : Y → Prop) (k : Y → ℕ → Late X Y M S)
    {lam G e : ℝ} (hl : 0 ≤ lam)
    (hG : 1 ≤ G) (he : 0 ≤ e) (hp : 1 ≤ G * (sc.μ x).E fun y => ind (p y)) (Inv : (X → Y) → Prop)
    (hI : ∀ f y, Inv f → Inv (Function.update f x y)) : ∀ n : ℕ,
    (∀ f y (n' : ℕ), n' ≤ n → Inv f → p y →
      lam * (n' + 1 - e) ≤ sc.winLate pk ms (k y n') (Function.update f x y)) →
    ∀ f, Inv f → lam * (n + 1 - (e + G)) ≤ sc.winLate pk ms (rejD x p k n) f
  | 0, _, _, _ => by
      simp only [rejD, winLate]
      exact mul_nonpos_of_nonneg_of_nonpos hl (by push_cast; linarith)
  | n + 1, H, f, hf => by
      simp only [rejD, winLate]
      refine le_trans (b := (sc.μ x).E fun y => lam * (n + 1 - (e + G)) + lam * G * ind (p y)) ?_
        (Law.E_mono _ fun y => ?_)
      · rw [Law.E_add, Law.E_const, Law.E_mul]
        have := mul_le_mul_of_nonneg_left hp hl
        push_cast; linarith
      · split_ifs with h
        · have := H f y n (by omega) hf h
          rw [ind_pos h]; linarith
        · have := win_rejD pk ms x p k hl hG he hp Inv hI n
            (fun f y n' h => H f y n' (by omega)) _ (hI f y hf)
          rw [ind_neg h]; linarith

lemma win_plantD (pk : PK) (ms : List M) {G lam : ℝ} (goal : (X → Option Y) → Prop)
    (kont : (X → Option Y) → Late X Y M S) (hl : 0 ≤ lam) (hG : 1 ≤ G) (N : ℕ)
    (hk : ∀ r f, goal r → (∀ x y, r x = some y → f x = y) →
      lam * (N + 1) ≤ sc.winLate pk ms (kont r) f) :
    ∀ (k : ℕ) r (n : ℕ) f, WD sc.μ G goal k r → n ≤ N → (∀ x y, r x = some y → f x = y) →
      lam * (n + 1 - k * G) ≤ sc.winLate pk ms (plantD sc.μ G goal kont k r n) f
  | 0, r, n, f, hw, hn, hf => by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hl) (hk r f hw hf)
      have : (n : ℝ) ≤ N := by exact_mod_cast hn
      simp; linarith
  | k + 1, r, n, f, hw, hn, hf => by
      unfold plantD
      split_ifs with h
      · have := sc.win_rejD pk ms h.choose _
          (fun y n' => plantD sc.μ G goal kont k (Function.update r h.choose (some y)) n') hl hG
          (e := k * G) (by positivity) h.choose_spec
          (fun f => ∀ x y, x ≠ h.choose → r x = some y → f x = y)
          (fun f y H x z h1 h2 => by rw [Function.update_of_ne h1]; exact H x z h1 h2) n
          (fun f y n' h1 h2 h3 => win_plantD pk ms goal kont hl hG N hk k _ n' _ h3 (by omega)
            fun x z hx => by
              by_cases e : x = h.choose
              · rw [e, Function.update_self] at hx ⊢; exact Option.some.inj hx
              · rw [Function.update_of_ne e] at hx ⊢; exact h2 x z e hx) f fun x y _ => hf x y
        refine le_trans (le_of_eq ?_) this
        push_cast; ring
      · refine le_trans (mul_le_mul_of_nonneg_left ?_ hl)
          (win_plantD pk ms goal kont hl hG N hk k r n f (hw.resolve_right h) hn hf)
        push_cast; nlinarith

lemma win_finD {ε : ℝ} (K : ℕ) (pk : PK) (ms : List M) (tr : List (X × Y)) (f : X → Y)
    (hw : ∃ w, sc.Wit ε pk tr w) (hε1 : ε ≤ 1) (hN : (ms.length : ℝ) / Fintype.card M ≤ ε / 2)
    (hf : ∀ x y, (x, y) ∈ tr → f x = y) :
    1 - Real.exp (-(K * ε / 2)) ≤ sc.winLate pk ms (sc.fin ε K pk ms tr) f := by
  rw [fin, dif_pos hw]
  have hs := sc.pr_signed ms
  refine le_trans ?_ (sc.win_tries _ _ _ _ _ (ε / 2) (by linarith) ?_ K f fun x y _ hm => hf x y hm)
  · have h1 : 1 - ε / 2 ≤ Real.exp (-(ε / 2)) := by
      have := Real.add_one_le_exp (-(ε / 2)); linarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 K
    rw [← Real.exp_nat_mul] at h2
    rw [show -(K * ε / 2) = K * -(ε / 2) by ring]
    linarith
  · have h0 : ε ≤ _ := hw.choose_spec
    refine le_trans (b := sc.rho.E fun ρ => ((Law.pi sc.μ).E fun f' =>
      ind (Good hw.choose.2 tr ((sc.tryT hw.choose.1 pk ρ).run (over hw.choose.2 f'))))
          - ind (ρ.1 ∈ ms)) ?_ (Law.E_mono _ fun ρ => ?_)
    · rw [Law.E_sub]; linarith
    · by_cases hm : ρ.1 ∈ ms
      · rw [ind_pos hm]
        exact le_trans (sub_nonpos.2 (Law.E_le _ fun _ => ind_le_one _))
          (Law.E_nonneg _ fun _ => ind_nonneg _)
      · rw [ind_neg hm, sub_zero]
        exact Law.E_mono _ fun _ => ind_mono fun H => ⟨H, hm⟩

def goalD (ε : ℝ) (pk : PK) (r : X → Option Y) : Prop := ∃ w, sc.Wit ε pk (lisD r) w
def rtD (K : (X → Option Y) × Finset X) : X → Option Y := fun x => if x ∈ K.2 then K.1 x else none
def WinD (G ε : ℝ) (k : ℕ) (r0 : R0) (f : X → Y) (l : List (M × R)) : Prop :=
  WD sc.μ G (sc.goalD ε (sc.pk r0 f)) k (rtD (sc.Kn r0 f l))

lemma forgeD {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) {G ε : ℝ} (hG : 1 ≤ G) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (n k N K : ℕ) (hM : 2 * n / ε ≤ Fintype.card M) (hN : 4 * (k * G) ≤ N + 1) :
    ∃ A : PK → Early X Y M S, (∀ pk, (A pk).Calls n (n * v + (N + K * (qS + v)))) ∧
      3 / 4 * (1 - Real.exp (-(K * ε / 2))) * (sc.EE n fun r f l => ind (sc.WinD G ε k r f l))
        ≤ sc.adv A := by
  let fn : PK → List M → List (X × Y) → Late X Y M S := fun pk ms tr =>
    if h : ∃ r : X → Option Y, (∀ x y, r x = some y → (x, y) ∈ tr) ∧ WD sc.μ G (sc.goalD ε pk) k r then
      plantD sc.μ G (sc.goalD ε pk) (fun r => sc.fin ε K pk ms (lisD r)) k h.choose N
    else .giveup
  refine ⟨fun pk => sc.phase1 pk (fn pk) n [] [], fun pk => sc.phase1_calls hb pk _ _
    (fun ms tr => ?_) n [] [], ?_⟩
  · simp only [fn]; split_ifs
    · refine plantD_calls _ _ _ (fun r => ?_) _ _ _
      unfold fin; split_ifs
      · exact sc.tries_calls hb _ _ _ _ _ K
      · trivial
    · trivial
  rw [← EE_mul]
  refine sc.EW_mono fun r0 f => ?_
  refine le_trans ?_ (ge_of_eq (sc.win_phase1 r0 f (fn (sc.pk r0 f)) n []))
  refine Law.iid_mono' _ n [] fun l hl => ?_
  rw [List.append_nil]
  beta_reduce
  by_cases h : sc.WinD G ε k r0 f l
  swap
  · rw [ind_neg h, mul_zero]; exact sc.winLate_nonneg _ _ _ _
  have hw : ∃ r : X → Option Y, (∀ x y, r x = some y → (x, y) ∈ sc.Tr r0 f l) ∧
      WD sc.μ G (sc.goalD ε (sc.pk r0 f)) k r := ⟨_, fun x y hx => by
    rw [mem_Tr]
    by_cases h1 : x ∈ sc.Core r0 f l <;> by_cases h2 : x ∈ sc.Seen r0 f l <;>
      simp [rtD, Kn, h1, h2] at hx
    exact ⟨h2, hx⟩, h⟩
  simp only [fn, dif_pos hw]
  set s := 1 - Real.exp (-(K * ε / 2)) with hs
  have s0 : 0 ≤ s := sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have hcard : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  refine le_trans ?_ (sc.win_plantD _ _ (lam := s / (N + 1)) _ _ (by positivity) hG N
    (fun r g h1 h2 => ?_) k _ N f hw.choose_spec.2 le_rfl
    fun x y hx => ((sc.mem_Tr r0 f x y l).1 (hw.choose_spec.1 x y hx)).2)
  · rw [ind_pos h, div_mul_eq_mul_div s, le_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_mul_cancel₀ _ (by positivity)]
    refine sc.win_finD K _ _ _ g h1 hε1 ?_ fun x y hx => h2 x y (mem_lisD.1 hx)
    rw [List.length_map, hl, div_le_iff₀ hcard]
    rw [div_le_iff₀ hε] at hM
    linarith

def PtD (r0 : R0) (f : X → Y) : List (M × R) → List (X × Y)
  | [] => []
  | ρ :: l => ((sc.Qc r0 f ρ f).map fun z => (z, f z)).reverse ++ PtD r0 f l
lemma PtD_app (r0 f l1) : ∀ l2, sc.PtD r0 f (l2 ++ l1) = sc.PtD r0 f l2 ++ sc.PtD r0 f l1
  | [] => rfl
  | _ :: l2 => by simp [PtD, PtD_app r0 f l1 l2]
lemma PtD_val (r0 f) : ∀ l, ∀ a ∈ sc.PtD r0 f l, a.2 = f a.1
  | [], _, h => by simp [PtD] at h
  | _ :: l, a, h => by
      simp only [PtD, List.mem_append, List.mem_reverse, List.mem_map] at h
      rcases h with ⟨b, -, rfl⟩ | h
      · rfl
      · exact PtD_val r0 f l a h
lemma PtD_len {Q0 qS v q : ℕ} (hb : sc.Bounds Q0 qS v) (hq : qS + v ≤ q) (r0 f) :
    ∀ l, (sc.PtD r0 f l).length ≤ l.length * q
  | [] => by simp [PtD]
  | ρ :: l => by
      have := PtD_len hb hq r0 f l
      have := sc.d_Qc_len hb hq r0 f ρ f
      simp only [PtD, List.length_append, List.length_reverse, List.length_map, List.length_cons,
        add_mul]; omega
lemma PtD_hist (r0) : ∀ l, sc.OfHist r0 l fun f => sc.PtD r0 f l
  | [] => fun _ _ _ => rfl
  | ρ :: l => fun f g H => by
      have h1 := (PtD_hist r0 l).append sc [ρ] f g H
      simp only at h1
      simp only [PtD, h1, sc.Qc_self H (List.mem_cons_self ..)]
      rw [List.map_congr_left fun z hz => by rw [H z (d_D_cons.2 (Or.inr hz))]]

def ruleD (G ε : ℝ) (k : ℕ) (r0 : R0) (K : (X → Option Y) × Finset X) (l1 : List (M × R))
    (f : X → Y) (_ : M × R) : List (X × Y) → X → Y → Prop :=
  fun p => RuleD sc.μ G (sc.goalD ε (sc.pk r0 f)) k (rtD K) (p ++ sc.PtD r0 f l1)
def BiD (G ε : ℝ) (k : ℕ) (r0 : R0) (f : X → Y) (l1 : List (M × R)) (ρ : M × R) (l : List (M × R)) :=
  pinset (sc.ruleD G ε k r0 (sc.Kn r0 f l) l1 f ρ) (sc.Core r0 f l) f (sc.Qc r0 f ρ f) []
def BD (G ε : ℝ) (k : ℕ) (r0 : R0) (f : X → Y) (l : List (M × R)) : Finset X :=
  univ.filter fun x => ∃ l2 ρ l1, l = l2 ++ ρ :: l1 ∧ x ∈ sc.BiD G ε k r0 f l1 ρ l
def BadD (G ε : ℝ) (k : ℕ) (r0 : R0) (f : X → Y) (l : List (M × R)) : Finset X :=
  (sc.Core r0 f l \ sc.Seen r0 f l) ∪ sc.BD G ε k r0 f l

lemma lose_beta {G ε : ℝ} {k : ℕ} {r0 f l} (hk : (sc.PtD r0 f l).length ≤ k)
    (h : ¬ sc.WinD G ε k r0 f l) {l'} (hl' : l' <:+ l) :
    sc.betaStar r0 f l' (sc.BadD G ε k r0 f l) ≤ ε := by
  have real : ∀ x ∈ sc.D r0 f l, x ∉ sc.BadD G ε k r0 f l → ruD sc.μ G (sc.goalD ε (sc.pk r0 f)) k
      (rtD (sc.Kn r0 f l)) (sc.PtD r0 f l) x = some (f x) := by
    intro x hx hb
    simp only [BadD, mem_union, not_or, mem_sdiff, not_and, not_not] at hb
    by_cases hc : x ∈ sc.Core r0 f l
    · have := ruD_keep (μ := sc.μ) (G := G) (goal := sc.goalD ε (sc.pk r0 f)) (k := k)
        (r0 := rtD (sc.Kn r0 f l)) (f := f) (x := x) (p := [])
        (by simp [ruD, rtD, Kn, hc, hb.1 hc]) _ (sc.PtD_val r0 f l)
      rwa [List.append_nil] at this
    · obtain ⟨ρ, h1, h2⟩ := List.countP_pos_iff.1
        ((d_D.1 hx).resolve_left fun H => hc (d_Core.2 (Or.inl H)))
      obtain ⟨l2, l1, e⟩ := List.append_of_mem h1
      have e2 : sc.PtD r0 f l = sc.PtD r0 f l2 ++ sc.PtD r0 f (ρ :: l1) := by rw [e, PtD_app]
      rw [e2] at hk ⊢
      refine ruD_keep ?_ _ (sc.PtD_val r0 f l2)
      refine ruD_real h f _ (sc.PtD r0 f l1) hc _ [] ?_ (by simpa using h2) (by simp)
        fun H => hb.2 (mem_filter.2 ⟨mem_univ _, l2, ρ, l1, e, H⟩)
      simp only [PtD, List.length_append, List.length_reverse, List.length_map, List.length_nil] at hk ⊢
      omega
  by_contra hb
  refine ruD_lose h _ hk (WD_zero _ _ _ ⟨(sc.sk r0 f, fun x =>
    if x ∈ sc.D r0 f l' then some (f x) else none), (not_le.1 hb).le.trans ?_⟩ _)
  refine Law.E_mono _ fun ρ => Law.E_mono _ fun f' => ind_mono fun H => ?_
  have e : over (fun x => if x ∈ sc.D r0 f l' then some (f x) else none) f'
      = sc.fresh r0 f l' f' := by
    funext x; simp only [over, fresh]; split_ifs <;> rfl
  simp only [e, tryT, Q.run_bind, Q.run_traceK, Good]
  refine ⟨H.1, fun x hx y hy => ?_⟩
  split_ifs at hy with hD
  obtain ⟨l2, rfl⟩ := hl'
  rw [mem_lisD, ← hy]
  exact real x (sc.D_sub r0 f l' l2 hD) fun hB =>
    disjoint_left.1 H.2 (List.mem_toFinset.2 hx) (mem_inter.2 ⟨hB, hD⟩)

lemma sumLog_ge {H : ℝ} (hH : 0 ≤ H) (r0 f) (Bad : Finset X) (w : Prop) : ∀ l : List (M × R),
    (¬ w → ∀ l', l' <:+ l → sc.betaStar r0 f l' Bad ≤ Real.exp (-H)) →
    H * bsum (fun ρ _ => ind (sc.Acc r0 f ρ f)) l.length l
      ≤ sc.sumLog (Real.exp (-H)) r0 f Bad l + l.length * H * ind w
  | [], _ => by simp [bsum, sumLog]
  | ρ :: l, h => by
      have ih := sumLog_ge hH r0 f Bad w l fun hw l' h' => h hw l' (h'.trans (List.suffix_cons _ _))
      simp only [List.length_cons, bsum, sumLog]
      push_cast
      have i0 := ind_nonneg (sc.Acc r0 f ρ f)
      have i1 := ind_le_one (sc.Acc r0 f ρ f)
      by_cases hw : w
      · have : 0 ≤ Real.log (1 / max (sc.betaStar r0 f l Bad) (Real.exp (-H))) :=
          Real.log_nonneg (one_le_one_div (lt_max_of_lt_right (Real.exp_pos _))
            (max_le (Law.E_le _ fun _ => Law.E_le _ fun _ => ind_le_one _)
              (Real.exp_le_one_iff.2 (by linarith))))
        rw [ind_pos hw] at ih ⊢
        nlinarith
      · rw [max_eq_right (h hw l (List.suffix_cons _ _)), one_div, Real.log_inv, Real.log_exp]
        rw [ind_neg hw] at ih ⊢
        linarith

lemma BD_cost (G ε : ℝ) (k : ℕ) (r0 f l) (φ : ℕ → ℝ) (hφ : ∀ t, 0 ≤ φ t) :
    ∑ x ∈ sc.BD G ε k r0 f l, φ (sc.tm r0 f l x) ≤ ssum (fun l2 ρ l1 =>
      φ (l1.length + 1) * (sc.BiD G ε k r0 f l1 ρ (l2 ++ ρ :: l1)).card) l := by
  have e : (fun l2 ρ l1 => φ (l1.length + 1) * (sc.BiD G ε k r0 f l1 ρ (l2 ++ ρ :: l1)).card)
      = fun l2 ρ (l1 : List (M × R)) =>
        ∑ x, ind (x ∈ sc.BiD G ε k r0 f l1 ρ (l2 ++ ρ :: l1)) * φ (l1.length + 1) := by
    funext l2 ρ l1; rw [d_sum_ind]; simp [mul_comm]
  rw [e, ssum_sum]
  refine le_trans (sum_le_sum fun x hx => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun x _ _ => ssum_nonneg _ _ fun _ _ _ => mul_nonneg (ind_nonneg _) (hφ _))
  obtain ⟨l2, ρ, l1, rfl, h⟩ := (mem_filter.1 hx).2
  refine le_trans (le_of_eq ?_) (le_ssum ρ l1 l2 _ fun _ _ _ => mul_nonneg (ind_nonneg _) (hφ _))
  obtain ⟨h1, h2⟩ := pinset_sub _ _ _ _ _ h
  rw [ind_pos h, one_mul, d_tm_app (d_D_cons.2 (Or.inr h1)), tm,
    if_neg fun H => h2 (d_Core_mid.2 (Or.inr ⟨h1, sc.D_sub r0 f l1 l2 H⟩))]

theorem forgerExplicit : sc.ForgerExplicit := by
  intro Q0 qS v q n d γ h u hb hq hq1 hn hd hγ hu hh hα hM
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hγ0 : 0 ≤ γ := by
    have := Real.log_nonneg hq'
    have := Real.log_pos one_lt_two
    by_contra H; nlinarith
  set G : ℝ := 2 ^ γ with hGd
  have hG : 1 ≤ G := Real.one_le_rpow one_le_two hγ0
  set ε := Real.exp (-(h + 1)) with hε
  set b := (3 * (sc.coreE n / n) * Real.log d + 3) / (γ * Real.log 2 - Real.log q)
  set K := ⌈2 * Real.exp (h + 1)⌉₊
  have φ0 : ∀ t, 0 ≤ Real.log (1 + u t) := fun t => Real.log_nonneg (by linarith [hu t])
  obtain ⟨A, hA, hw⟩ := sc.forgeD hb hG (Real.exp_pos (-(h + 1)))
    (Real.exp_le_one_iff.2 (by linarith)) n (n * q) ⌊4 * n * q * G⌋₊ K
    (by rw [Real.exp_neg, div_inv_eq_mul]; exact hM)
    (by have := Nat.lt_floor_add_one (4 * n * q * G); push_cast; linarith)
  refine ⟨A, _, ?_, hA, le_trans ?_ hw⟩
  · have h1 := Nat.floor_le (show 0 ≤ 4 * n * q * G by positivity)
    have h2 : ((K * (qS + v) : ℕ) : ℝ) ≤ K * q := by exact_mod_cast Nat.mul_le_mul_left K hq
    push_cast at h2 ⊢; linarith
  have hB : (sc.EE n fun r f l => ∑ x ∈ sc.BD G ε (n * q) r f l, Real.log (1 + u (sc.tm r f l x)))
      ≤ (∑ i ∈ Icc 1 n, Real.log (1 + u i)) * b := by
    refine (sc.EE_mono fun r f l _ => sc.BD_cost G ε (n * q) r f l _ φ0).trans ?_
    have e : ∑ i ∈ Icc 1 n, Real.log (1 + u i) = ∑ i ∈ range n, Real.log (1 + u (i + 1)) := by
      rw [range_eq_Ico, sum_Ico_add' (fun i => Real.log (1 + u i))]; rfl
    simp only [EE, EW, Law.ssum_E, Law.E_sum, e, sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hi := mem_range.1 hi
    have e1 : i + 1 + (n - 1 - i) = n := by omega
    have e2 : (i : ℝ) + 1 + (n - 1 - i : ℕ) = n := by exact_mod_cast e1
    have l9 := sc.rule_step_bound Q0 qS v q i (n - 1 - i) d γ (sc.ruleD G ε (n * q)) hb hq hq1 (e2 ▸ hd) hγ
      (fun r K l f g H => by
        have h0 := congrArg Prod.fst (sc.gen_hist r _ f g H)
        have h1 := sc.PtD_hist r l f g H
        simp only at h0 h1
        funext ρ p
        simp only [ruleD, pk, h0, h1])
      fun r K l f ρ p x => by
        rw [Real.rpow_neg zero_le_two]; exact RuleD_mass _ _ _ _ _ (by linarith) _ _
    rw [e1, e2] at l9
    refine le_trans ?_ (mul_le_mul_of_nonneg_left l9 (φ0 _))
    simp only [En, Law.tri_eq, EW, ← Law.E_mul]
    refine sc.EW_mono fun r f => ?_
    simp only [Law.tri, ← Law.iid_mul, ← Law.E_mul]
    refine Law.iid_mono' _ _ _ fun l1 h1 => ?_
    simp only [List.append_nil, h1]
    exact le_rfl
  have h3 := sc.ineqBadSet n u ε (sc.BadD G ε (n * q)) hu (Real.exp_pos _) fun r f l =>
    disjoint_left.2 fun x h1 h2 => by
      rcases mem_union.1 h1 with h1 | h1
      · exact (mem_sdiff.1 h1).2 (d_Re h2).2
      · obtain ⟨l2, ρ, l1, -, h⟩ := (mem_filter.1 h1).2
        exact (pinset_sub _ _ _ _ _ h).2 (d_Re h2).1
  rw [En_eq] at h3 hα
  have h4 := sc.EE_mono (n := n) (G := fun r f l => ∑ x ∈ sc.Re r f l, Real.log (1 / u (sc.tm r f l x))
        + ∑ x ∈ sc.Re r f l ∪ sc.BadD G ε (n * q) r f l, Real.log (1 + u (sc.tm r f l x)))
    (H := fun r f l => (∑ x ∈ sc.Re r f l, Real.log (1 / u (sc.tm r f l x))
        + ∑ x ∈ sc.Core r f l, Real.log (1 + u (sc.tm r f l x)))
        + ∑ x ∈ sc.BD G ε (n * q) r f l, Real.log (1 + u (sc.tm r f l x))) fun r f l _ => by
    have a := sum_le_sum_of_subset_of_nonneg (f := fun x => Real.log (1 + u (sc.tm r f l x)))
      (s := sc.Re r f l ∪ sc.BadD G ε (n * q) r f l) (t := sc.Core r f l ∪ sc.BD G ε (n * q) r f l)
      (union_subset (fun x hx => mem_union_left _ (d_Re hx).1) (union_subset_union_left sdiff_subset))
      fun _ _ _ => φ0 _
    have a1 := sum_union_inter (f := fun x => Real.log (1 + u (sc.tm r f l x)))
      (s₁ := sc.Core r f l) (s₂ := sc.BD G ε (n * q) r f l)
    have a2 : 0 ≤ ∑ x ∈ sc.Core r f l ∩ sc.BD G ε (n * q) r f l, Real.log (1 + u (sc.tm r f l x)) :=
      sum_nonneg fun _ _ => φ0 _
    linarith
  rw [EE_add _ _ _ fun r f l => ∑ x ∈ sc.BD G ε (n * q) r f l, Real.log (1 + u (sc.tm r f l x))] at h4
  have h5 := sc.EE_mono (n := n)
    (G := fun r f l => (h + 1) * bsum (fun ρ _ => ind (sc.Acc r f ρ f)) n l)
    (H := fun r f l => sc.sumLog ε r f (sc.BadD G ε (n * q) r f l) l
      + n * (h + 1) * ind (sc.WinD G ε (n * q) r f l)) fun r f l hl => by
    have := sc.sumLog_ge (H := h + 1) (by linarith) r f (sc.BadD G ε (n * q) r f l)
      (sc.WinD G ε (n * q) r f l) l fun hw l' h' => sc.lose_beta (hl ▸ sc.PtD_len hb hq r f l) hw h'
    rwa [hl] at this
  have h6 := sc.EE_bsum (fun r f ρ _ => ind (sc.Acc r f ρ f)) 0 sc.alpha n fun k _ => by
    rw [EE_world]; exact le_rfl
  rw [zero_add] at h6
  rw [EE_mul, EE_add, EE_mul] at h5
  set p := sc.EE n fun r f l => ind (sc.WinD G ε (n * q) r f l)
  have hp : sc.alpha / (h + 1) ≤ p := by
    rw [div_le_iff₀ (by linarith)]
    have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ h + 1 by linarith)
    rw [← le_sub_iff_add_le', div_le_iff₀ hn'] at hα
    refine le_of_mul_le_mul_left ?_ hn'
    linarith
  have a0 : 0 ≤ sc.alpha / (h + 1) := div_nonneg
    (Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => ind_nonneg _) (by linarith)
  have hK : 1 ≤ K * ε / 2 := by
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil (2 * Real.exp (h + 1))) (Real.exp_pos (-(h + 1))).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith
  have he : Real.exp (-(K * ε / 2)) ≤ 0.4 :=
    (Real.exp_le_exp.2 (neg_le_neg hK)).trans (by linarith [Real.exp_neg_one_lt_d9])
  exact mul_le_mul (by linarith) hp a0 (by linarith)
end Scheme
end PlainSigFloors
