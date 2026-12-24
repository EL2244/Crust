import RedrawFloors.RedrawBasics
/-! The explicit late-redraw forger. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}

section tree
variable {α β : Type}

def Q.bind : Q X Y α → (α → Q X Y β) → Q X Y β
  | .ret a, k => k a
  | .ask x k', k => .ask x fun y => (k' y).bind k

def Q.traceK : Q X Y α → (α → List X → β) → Q X Y β
  | .ret a, k => .ret (k a [])
  | .ask x k', k => .ask x fun y => (k' y).traceK fun a l => k a (x :: l)

lemma Q.run_bind (k : α → Q X Y β) (f : X → Y) : ∀ t : Q X Y α,
    (t.bind k).run f = (k (t.run f)).run f
  | .ret _ => rfl
  | .ask x k' => Q.run_bind k f (k' (f x))
lemma Q.calls_bind (k : α → Q X Y β) (f : X → Y) : ∀ t : Q X Y α,
    (t.bind k).calls f = t.calls f ++ (k (t.run f)).calls f
  | .ret _ => rfl
  | .ask x k' => by simp [Q.bind, Q.calls, Q.run, Q.calls_bind k f (k' (f x))]
lemma Q.run_traceK (f : X → Y) : ∀ (t : Q X Y α) (k : α → List X → β),
    (t.traceK k).run f = k (t.run f) (t.calls f)
  | .ret _, _ => rfl
  | .ask x k', _ => Q.run_traceK f (k' (f x)) _
lemma Q.calls_traceK (f : X → Y) : ∀ (t : Q X Y α) (k : α → List X → β),
    (t.traceK k).calls f = t.calls f
  | .ret _, _ => rfl
  | .ask x k', _ => by simp [Q.traceK, Q.calls, Q.calls_traceK f (k' (f x))]
lemma Q.Depth.mono : ∀ {t : Q X Y α} {a b : ℕ}, t.Depth a → a ≤ b → t.Depth b
  | .ret _, _, _, _, _ => trivial
  | .ask _ _, _, _, h, hab => ⟨h.1.trans hab, fun y => Q.Depth.mono (h.2 y) (by omega)⟩
lemma Q.Depth.bind {k : α → Q X Y β} {b : ℕ} (hk : ∀ r, (k r).Depth b) :
    ∀ {t : Q X Y α} {a : ℕ}, t.Depth a → (t.bind k).Depth (a + b)
  | .ret r, _, _ => (hk r).mono (by omega)
  | .ask _ _, a, h => ⟨by have := h.1; omega, fun y =>
      (Q.Depth.bind hk (h.2 y)).mono (by have := h.1; omega)⟩
lemma Q.Depth.traceK : ∀ {t : Q X Y α} {a : ℕ} (k : α → List X → β), t.Depth a →
    (t.traceK k).Depth a
  | .ret _, _, _, _ => trivial
  | .ask _ _, _, _, h => ⟨h.1, fun y => Q.Depth.traceK _ (h.2 y)⟩

lemma Late.Calls.mono : ∀ {t : Late X Y M S} {a b : ℕ}, t.Calls a → a ≤ b → t.Calls b
  | .giveup, _, _, _, _ => trivial
  | .out _ _, _, _, _, _ => trivial
  | .query _ _, _, _, h, hab => ⟨h.1.trans hab, fun y => Late.Calls.mono (h.2 y) (by omega)⟩
  | .sample _ _, _, _, h, hab => ⟨h.1.trans hab, fun y => Late.Calls.mono (h.2 y) (by omega)⟩
  | @Late.coin _ _ _ _ _ _ _ _, _, _, h, hab => fun ω => Late.Calls.mono (h ω) hab
lemma Early.Calls.mono : ∀ {t : Early X Y M S} {n a b : ℕ}, t.Calls n a → a ≤ b → t.Calls n b
  | .late _, _, _, _, h, hab => Late.Calls.mono h hab
  | .query _ _, _, _, _, h, hab => ⟨h.1.trans hab, fun y => Early.Calls.mono (h.2 y) (by omega)⟩
  | .sign _ _, _, _, _, h, hab => ⟨h.1, fun y => Early.Calls.mono (h.2 y) hab⟩
  | @Early.coin _ _ _ _ _ _ _ _, _, _, _, h, hab => fun ω => Early.Calls.mono (h ω) hab

/-- Run a tree with Query, and pass on the cells read with their values. -/
def qE : Q X Y α → (List (X × Y) → Early X Y M S) → Early X Y M S
  | .ret _, k => k []
  | .ask x k', k => .query x fun y => qE (k' y) fun tr => k ((x, y) :: tr)

lemma qE_calls {n b : ℕ} : ∀ {t : Q X Y α} {a : ℕ} {k : List (X × Y) → Early X Y M S},
    t.Depth a → (∀ r, (k r).Calls n b) → (qE t k).Calls n (a + b)
  | .ret _, _, _, _, hk => (hk _).mono (by omega)
  | .ask _ _, _, _, h, hk => ⟨by have := h.1; omega, fun y =>
      (qE_calls (h.2 y) fun _ => hk _).mono (by have := h.1; omega)⟩

/-- Run a tree on the table c, calling Sample at the first reading of any other cell. -/
def sim : Q X Y α → (X → Option Y) → (α → Late X Y M S) → Late X Y M S
  | .ret a, _, k => k a
  | .ask x k', c, k =>
      match c x with
      | some y => sim (k' y) c k
      | none => .sample x fun y => sim (k' y) (Function.update c x (some y)) k

lemma sim_calls {b : ℕ} {k : α → Late X Y M S} (hk : ∀ r, (k r).Calls b) :
    ∀ {t : Q X Y α} {a : ℕ} (c : X → Option Y), t.Depth a → (sim t c k).Calls (a + b)
  | .ret _, _, _, _ => (hk _).mono (by omega)
  | .ask x k', a, c, h => by
      have h1 := h.1
      unfold sim
      split
      · exact (sim_calls hk c (h.2 _)).mono (by omega)
      · exact ⟨by omega, fun y => (sim_calls hk _ (h.2 y)).mono (by omega)⟩

def over (c : X → Option Y) (f' : X → Y) : X → Y := fun x => (c x).getD (f' x)
end tree

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

lemma winLate_nonneg (pk : PK) (ms : List M) : ∀ (a : Late X Y M S) (f : X → Y),
    0 ≤ sc.winLate pk ms a f
  | .giveup, _ => le_refl _
  | .out _ _, _ => ind_nonneg _
  | .query x k, f => winLate_nonneg pk ms (k (f x)) f
  | .sample _ _, _ => Law.E_nonneg _ fun _ => winLate_nonneg pk ms _ _
  | @Late.coin _ _ _ _ _ _ _ _, _ => Law.E_nonneg _ fun _ => winLate_nonneg pk ms _ _

lemma win_qE {α : Type} (sk : SK) (pk : PK) (f : X → Y) (ms : List M) :
    ∀ (t : Q X Y α) (k : List (X × Y) → Early X Y M S),
    sc.winEarly sk pk f (qE t k) ms
      = sc.winEarly sk pk f (k ((t.calls f).map fun x => (x, f x))) ms
  | .ret _, _ => rfl
  | .ask x k', _ => win_qE sk pk f ms (k' (f x)) _

lemma win_sim {α : Type} (pk : PK) (ms : List M) (k : α → Late X Y M S) (φ : α → ℝ) :
    ∀ (t : Q X Y α) (c : X → Option Y) (f : X → Y),
    (∀ g f2 : X → Y, (∀ x y, c x = some y → g x = y) → (∀ x y, c x = some y → f2 x = f x) →
      (∀ x ∈ t.calls g, c x = none → f2 x = g x) → φ (t.run g) ≤ sc.winLate pk ms (k (t.run g)) f2) →
    (Law.pi sc.μ).E (fun f' => φ (t.run (over c f'))) ≤ sc.winLate pk ms (sim t c k) f
  | .ret a, c, f, H => by
      refine Law.E_le _ fun f' => ?_
      exact H (over c f') f (fun x y h => by simp [over, h]) (fun _ _ _ => rfl)
        (fun x hx => by simp [Q.calls] at hx)
  | .ask x k', c, f, H => by
      unfold sim
      split
      · rename_i y hy
        have e : ∀ f', over c f' x = y := fun f' => by simp [over, hy]
        simp only [Q.run, e]
        refine win_sim pk ms k φ (k' y) c f fun g f2 h1 h2 h3 => ?_
        have hg := h1 x y hy
        have := H g f2 h1 h2 (fun z hz hc => by
          simp only [Q.calls, hg, List.mem_cons] at hz
          rcases hz with rfl | hz
          · simp [hy] at hc
          · exact h3 z hz hc)
        simpa only [Q.run, hg] using this
      · rename_i hy
        rw [pi_update sc.μ x]
        refine Law.E_mono _ fun y => ?_
        have e : ∀ f', over c (Function.update f' x y) = over (Function.update c x (some y)) f' := by
          intro f'; funext z
          by_cases hz : z = x
          · subst hz; simp [over, hy]
          · simp [over, Function.update_of_ne hz]
        have e2 : ∀ f', over (Function.update c x (some y)) f' x = y := fun f' => by simp [over]
        simp only [Q.run, e, e2]
        refine win_sim pk ms k φ (k' y) _ _ fun g f2 h1 h2 h3 => ?_
        have hg : g x = y := h1 x y (by simp)
        have hne : ∀ z w, c z = some w → z ≠ x := fun z w h hz => by subst hz; simp [hy] at h
        have := H g f2 (fun z w h => h1 z w (by rw [Function.update_of_ne (hne z w h)]; exact h))
          (fun z w h => by
            have := h2 z w (by rw [Function.update_of_ne (hne z w h)]; exact h)
            rwa [Function.update_of_ne (hne z w h)] at this)
          (fun z hz hc => by
            by_cases hzx : z = x
            · subst hzx
              have := h2 z y (by simp)
              simpa [hg] using this
            · simp only [Q.calls, hg, List.mem_cons, hzx, false_or] at hz
              exact h3 z hz (by rw [Function.update_of_ne hzx]; exact hc))
        simpa only [Q.run, hg] using this

/-- One try: Sign with the imagined key, then Ver, traced. -/
def tryT (sk' : SK) (pk : PK) (ρ : M × R) : Q X Y (S × Bool × List X) :=
  (sc.Sign sk' ρ.1 ρ.2).bind fun s => (sc.Ver pk ρ.1 s).traceK fun b l => (s, b, l)

/-- Ver accepted, and each cell it read from the imagined table was seen with that value. -/
def Good (c : X → Option Y) (tr : List (X × Y)) (r : S × Bool × List X) : Prop :=
  r.2.1 = true ∧ ∀ x ∈ r.2.2, ∀ y, c x = some y → (x, y) ∈ tr

def tries (sk' : SK) (c : X → Option Y) (pk : PK) (ms : List M) (tr : List (X × Y)) :
    ℕ → Late X Y M S
  | 0 => .giveup
  | K + 1 => .coin (M × R) sc.rho fun ρ => sim (sc.tryT sk' pk ρ) c fun r =>
      if Good c tr r ∧ ρ.1 ∉ ms then .out ρ.1 r.1 else tries sk' c pk ms tr K

lemma tries_calls {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) (sk' : SK) (c : X → Option Y) (pk : PK)
    (ms : List M) (tr : List (X × Y)) : ∀ K, (sc.tries sk' c pk ms tr K).Calls (K * (qS + v))
  | 0 => trivial
  | K + 1 => fun ρ => by
      rw [show (K + 1) * (qS + v) = (qS + v) + K * (qS + v) by ring]
      refine sim_calls (fun r => ?_) c
        (Q.Depth.bind (fun s => Q.Depth.traceK _ (hb.ver _ _ _)) (hb.sign _ _ _))
      split_ifs
      · trivial
      · exact tries_calls hb sk' c pk ms tr K

lemma win_tries (sk' : SK) (c : X → Option Y) (pk : PK) (ms : List M) (tr : List (X × Y))
    (p : ℝ) (hp1 : p ≤ 1)
    (hp : p ≤ sc.rho.E fun ρ => (Law.pi sc.μ).E fun f' =>
      ind (Good c tr ((sc.tryT sk' pk ρ).run (over c f')) ∧ ρ.1 ∉ ms)) :
    ∀ (K : ℕ) (f : X → Y), (∀ x y, c x = some y → (x, y) ∈ tr → f x = y) →
      1 - (1 - p) ^ K ≤ sc.winLate pk ms (sc.tries sk' c pk ms tr K) f
  | 0, _, _ => by simp [tries, winLate]
  | K + 1, f, hf => by
      have hK : 0 ≤ (1 - p) ^ K := pow_nonneg (by linarith) _
      calc 1 - (1 - p) ^ (K + 1) = (1 - (1 - p) ^ K) + p * (1 - p) ^ K := by ring
        _ ≤ sc.rho.E fun ρ => (Law.pi sc.μ).E fun f' => (1 - (1 - p) ^ K) +
              ind (Good c tr ((sc.tryT sk' pk ρ).run (over c f')) ∧ ρ.1 ∉ ms) * (1 - p) ^ K := by
            simp only [Law.E_add, Law.E_const, Law.E_mul']
            have := mul_le_mul_of_nonneg_right hp hK
            linarith
        _ ≤ _ := by
            refine Law.E_mono _ fun ρ => ?_
            refine sc.win_sim pk ms _
              (fun r => (1 - (1 - p) ^ K) + ind (Good c tr r ∧ ρ.1 ∉ ms) * (1 - p) ^ K) _ c f
              fun g f2 h1 h2 h3 => ?_
            split_ifs with h
            · rw [ind_pos h]
              simp only [tryT, Q.run_bind, Q.run_traceK, Good, Q.calls_bind, Q.calls_traceK,
                List.mem_append] at h h3 ⊢
              have hc := Q.congr (sc.Ver pk ρ.1 ((sc.Sign sk' ρ.1 ρ.2).run g)) (f := g) (g := f2)
                fun x hx => by
                  cases hcx : c x with
                  | none => exact h3 x (Or.inr hx) hcx
                  | some y => rw [h2 x y hcx, h1 x y hcx, hf x y hcx (h.1.2 x hx y hcx)]
              simp only [winLate]
              rw [ind_pos ⟨h.2, hc.1.trans h.1.1⟩]
              linarith
            · rw [ind_neg h]
              have := win_tries sk' c pk ms tr p hp1 hp K f2 fun x y hx hm => by
                rw [h2 x y hx, hf x y hx hm]
              linarith

/-- An imagined key and table on which a try is good with probability at least ε. -/
def Wit (ε : ℝ) (pk : PK) (tr : List (X × Y)) (w : SK × (X → Option Y)) : Prop :=
  ε ≤ sc.rho.E fun ρ => (Law.pi sc.μ).E fun f' =>
      ind (Good w.2 tr ((sc.tryT w.1 pk ρ).run (over w.2 f')))

def fin (ε : ℝ) (K : ℕ) (pk : PK) (ms : List M) (tr : List (X × Y)) : Late X Y M S :=
  if h : ∃ w, sc.Wit ε pk tr w then sc.tries h.choose.1 h.choose.2 pk ms tr K else .giveup

def phase1 (pk : PK) (fn : List M → List (X × Y) → Late X Y M S) :
    ℕ → List M → List (X × Y) → Early X Y M S
  | 0, ms, tr => .late (fn ms tr)
  | n + 1, ms, tr => .coin M (Law.unif M) fun m => .sign m fun s =>
      qE (sc.Ver pk m s) fun tr' => phase1 pk fn n (m :: ms) (tr' ++ tr)

/-- The explicit late-redraw forger. -/
def forger (ε : ℝ) (N K : ℕ) (pk : PK) : Early X Y M S := sc.phase1 pk (sc.fin ε K pk) N [] []

lemma phase1_calls {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) (pk : PK)
    (fn : List M → List (X × Y) → Late X Y M S) (T : ℕ) (hf : ∀ ms tr, (fn ms tr).Calls T) :
    ∀ n ms tr, (sc.phase1 pk fn n ms tr).Calls n (n * v + T)
  | 0, ms, tr => by simpa [phase1, Early.Calls] using hf ms tr
  | n + 1, ms, tr => fun m => ⟨by omega, fun s => by
      rw [show (n + 1) * v + T = v + (n * v + T) by ring]
      exact qE_calls (hb.ver _ _ _) fun _ => phase1_calls hb pk fn T hf n _ _⟩

def Tr (r0 : R0) (f : X → Y) : List (M × R) → List (X × Y)
  | [] => []
  | ρ :: l => (((sc.verT r0 f ρ f).calls f).map fun x => (x, f x)) ++ Tr r0 f l

lemma mem_Tr (r0 : R0) (f : X → Y) (x : X) (y : Y) : ∀ l : List (M × R),
    (x, y) ∈ sc.Tr r0 f l ↔ x ∈ sc.Seen r0 f l ∧ f x = y
  | [] => by simp [Tr, Seen]
  | ρ :: l => by
      simp only [Tr, Seen, V, List.mem_append, mem_Tr r0 f x y l, List.mem_map, Prod.mk.injEq,
        mem_union, List.mem_toFinset]
      constructor
      · rintro (⟨z, hz, rfl, rfl⟩ | h)
        · exact ⟨Or.inr hz, rfl⟩
        · exact ⟨Or.inl h.1, h.2⟩
      · rintro ⟨h | h, h2⟩
        · exact Or.inr ⟨h, h2⟩
        · exact Or.inl ⟨x, h, rfl, h2⟩

lemma win_phase1 (r0 : R0) (f : X → Y) (fn : List M → List (X × Y) → Late X Y M S) :
    ∀ (n : ℕ) (l : List (M × R)),
    sc.winEarly (sc.sk r0 f) (sc.pk r0 f) f
        (sc.phase1 (sc.pk r0 f) fn n (l.map Prod.fst) (sc.Tr r0 f l)) (l.map Prod.fst)
      = sc.rho.iid n l fun l =>
        sc.winLate (sc.pk r0 f) (l.map Prod.fst) (fn (l.map Prod.fst) (sc.Tr r0 f l)) f
  | 0, _ => rfl
  | n + 1, l => by
      simp only [phase1, winEarly, Law.iid, win_qE]
      rw [rho, Law.E_prod]
      congr 1; funext m; congr 1; funext r
      exact win_phase1 r0 f fn n ((m, r) :: l)

lemma wit_of_Ev {ε : ℝ} {r0 : R0} {f : X → Y} {l : List (M × R)} (h : sc.Ev ε r0 f l) :
    ∃ w, sc.Wit ε (sc.pk r0 f) (sc.Tr r0 f l) w := by
  obtain ⟨l', ⟨l2, rfl⟩, -, h⟩ := h
  refine ⟨(sc.sk r0 f, fun x => if x ∈ sc.D r0 f l' then some (f x) else none), h.trans ?_⟩
  refine Law.E_mono _ fun ρ => Law.E_mono _ fun f' => ind_mono fun H => ?_
  have e : over (fun x => if x ∈ sc.D r0 f l' then some (f x) else none) f'
      = sc.fresh r0 f l' f' := by
    funext x; simp only [over, fresh]; split_ifs <;> rfl
  simp only [e, tryT, Q.run_bind, Q.run_traceK, Good]
  refine ⟨H.1, fun x hx y hy => ?_⟩
  split_ifs at hy with hD
  rw [mem_Tr]
  refine ⟨?_, Option.some.inj hy⟩
  by_cases hs : x ∈ sc.Seen r0 f l'
  · exact sc.Seen_sub r0 f l' l2 hs
  · exact H.2 (mem_inter.2 ⟨List.mem_toFinset.2 hx, mem_sdiff.2 ⟨hD, hs⟩⟩)

lemma pr_signed (ms : List M) :
    sc.rho.E (fun ρ => ind (ρ.1 ∈ ms)) ≤ ms.length / Fintype.card M := by
  rw [rho, Law.E_prod]
  simp only [Law.E_const]
  simp only [Law.E, Law.unif, ind, ← mul_sum]
  have : (univ.filter fun m => m ∈ ms).card ≤ ms.length := by
    have : (univ.filter fun m => m ∈ ms) = ms.toFinset := by ext; simp
    rw [this]; exact List.toFinset_card_le _
  have h2 : ((univ.filter fun m => m ∈ ms).card : ℝ) ≤ ms.length := by exact_mod_cast this
  rw [one_div, mul_comm, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← Finset.sum_boole] at h2
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h2
  by_cases h : i ∈ ms <;> simp [h]

theorem forger_phase : sc.EarlyForgerExists := by
  intro Q0 qS v N K ε hb hε hM
  refine ⟨sc.forger ε N K, fun k => sc.phase1_calls hb k _ _ (fun ms tr => ?_) N [] [], ?_⟩
  · unfold fin; split_ifs
    · exact sc.tries_calls hb _ _ _ _ _ K
    · trivial
  simp only [prEv, adv, EW, ← Law.E_mul']
  refine Law.E_mono _ fun r0 => Law.E_mono _ fun f => ?_
  have := sc.win_phase1 r0 f (sc.fin ε K (sc.pk r0 f)) N []
  refine le_trans ?_ (ge_of_eq this)
  rw [mul_comm, ← Law.iid_mul]
  refine Law.iid_mono' _ N [] fun l hl => ?_
  rw [List.append_nil]
  by_cases h : sc.Ev ε r0 f l
  swap
  · rw [ind_neg h, mul_zero]; exact sc.winLate_nonneg _ _ _ _
  have hw := sc.wit_of_Ev h
  have hε1 : ε ≤ 1 := by
    obtain ⟨l', -, -, h⟩ := h
    exact h.trans (sc.beta_le_one _ _ _ _)
  rw [ind_pos h, mul_one, fin, dif_pos hw]
  have hs := sc.pr_signed (l.map Prod.fst)
  have hcard : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  have hN : ((l.map Prod.fst).length : ℝ) / Fintype.card M ≤ ε / 2 := by
    rw [List.length_map, hl, div_le_iff₀ hcard]
    rw [div_le_iff₀ hε] at hM
    linarith
  refine le_trans ?_ (sc.win_tries _ _ _ _ _ (ε / 2) (by linarith) ?_ K f
    fun x y _ hm => ((sc.mem_Tr r0 f x y l).1 hm).2)
  · have h1 : 1 - ε / 2 ≤ Real.exp (-(ε / 2)) := by
      have := Real.add_one_le_exp (-(ε / 2)); linarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 K
    rw [← Real.exp_nat_mul] at h2
    rw [show -(K * ε / 2) = K * -(ε / 2) by ring]
    linarith
  · have h0 : ε ≤ _ := hw.choose_spec
    refine le_trans (b := sc.rho.E fun ρ => ((Law.pi sc.μ).E fun f' =>
      ind (Good hw.choose.2 (sc.Tr r0 f l)
        ((sc.tryT hw.choose.1 (sc.pk r0 f) ρ).run (over hw.choose.2 f'))))
          - ind (ρ.1 ∈ l.map Prod.fst)) ?_ (Law.E_mono _ fun ρ => ?_)
    · rw [Law.E_sub]; linarith
    · by_cases hm : ρ.1 ∈ l.map Prod.fst
      · rw [ind_pos hm]
        exact le_trans (sub_nonpos.2 (Law.E_le _ fun _ => ind_le_one _))
          (Law.E_nonneg _ fun _ => ind_nonneg _)
      · rw [ind_neg hm, sub_zero]
        exact Law.E_mono _ fun _ => ind_mono fun H => ⟨H, hm⟩

end Scheme
end PlainSigFloors
#print axioms PlainSigFloors.Scheme.forger_phase
