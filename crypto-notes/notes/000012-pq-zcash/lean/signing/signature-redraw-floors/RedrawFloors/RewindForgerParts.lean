import RedrawFloors.RewindStatements
import RedrawFloors.PinnedCellHits
/-! The parts of the forger. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S α β : Type}

def Q.traceV : Q X Y α → (List (X × Y) → β) → Q X Y β
  | .ret _, k => .ret (k [])
  | .ask x k', k => .ask x fun y => (k' y).traceV fun l => k ((x, y) :: l)
lemma Q.run_traceV (f : X → Y) : ∀ (t : Q X Y α) (k : List (X × Y) → β),
    (t.traceV k).run f = k ((t.calls f).map fun x => (x, f x))
  | .ret _, _ => rfl
  | .ask x k', _ => Q.run_traceV f (k' (f x)) _
lemma Q.calls_traceV (f : X → Y) : ∀ (t : Q X Y α) (k : List (X × Y) → β),
    (t.traceV k).calls f = t.calls f
  | .ret _, _ => rfl
  | .ask x k', _ => by simp [Q.traceV, Q.calls, Q.calls_traceV f (k' (f x))]
lemma Q.Depth.traceV : ∀ {t : Q X Y α} {a : ℕ} (k : List (X × Y) → β), t.Depth a →
    (t.traceV k).Depth a
  | .ret _, _, _, _ => trivial
  | .ask _ _, _, _, h => ⟨h.1, fun y => Q.Depth.traceV _ (h.2 y)⟩

lemma LateR.Calls.mono : ∀ {t : LateR X Y M S} {a b : ℕ}, t.Calls a → a ≤ b → t.Calls b
  | .giveup, _, _, _, _ => trivial
  | .out _ _, _, _, _, _ => trivial
  | .query _ _, _, _, h, hab => ⟨h.1.trans hab, fun y => LateR.Calls.mono (h.2 y) (by omega)⟩
  | .sample _ _, _, _, h, hab => ⟨h.1.trans hab, fun y => LateR.Calls.mono (h.2 y) (by omega)⟩
  | .rewind _ _ _, _, _, h, hab => ⟨h.1.trans hab, fun y => LateR.Calls.mono (h.2 y) (by omega)⟩
  | @LateR.coin _ _ _ _ _ _ _ _, _, _, h, hab => fun ω => LateR.Calls.mono (h ω) hab

/-- Run a tree with Query. -/
def qR : Q X Y α → (α → LateR X Y M S) → LateR X Y M S
  | .ret a, k => k a
  | .ask x k', k => .query x fun y => qR (k' y) k

lemma qR_calls {b : ℕ} {k : α → LateR X Y M S} (hk : ∀ r, (k r).Calls b) :
    ∀ {t : Q X Y α} {a : ℕ}, t.Depth a → (qR t k).Calls (a + b)
  | .ret _, _, _ => (hk _).mono (by omega)
  | .ask _ _, _, h => ⟨by have := h.1; omega, fun y =>
      (qR_calls hk (h.2 y)).mono (by have := h.1; omega)⟩

def simR : Q X Y α → (X → Option Y) → (α → LateR X Y M S) → LateR X Y M S
  | .ret a, _, k => k a
  | .ask x k', c, k =>
      match c x with
      | some y => simR (k' y) c k
      | none => .sample x fun y => simR (k' y) (Function.update c x (some y)) k

lemma simR_calls {b : ℕ} {k : α → LateR X Y M S} (hk : ∀ r, (k r).Calls b) :
    ∀ {t : Q X Y α} {a : ℕ} (c : X → Option Y), t.Depth a → (simR t c k).Calls (a + b)
  | .ret _, _, _, _ => (hk _).mono (by omega)
  | .ask x k', a, c, h => by
      have h1 := h.1
      unfold simR
      split
      · exact (simR_calls hk c (h.2 _)).mono (by omega)
      · exact ⟨by omega, fun y => (simR_calls hk _ (h.2 y)).mono (by omega)⟩

/-- Sample until the value is wanted, out of a budget. -/
def rej (x : X) (p : Y → Prop) (k : Y → ℕ → LateR X Y M S) : ℕ → LateR X Y M S
  | 0 => .giveup
  | n + 1 => .sample x fun y => if p y then k y n else rej x p k n

lemma rej_calls (x : X) (p : Y → Prop) {k : Y → ℕ → LateR X Y M S} {b : ℕ}
    (hk : ∀ y n, (k y n).Calls (n + b)) : ∀ n, (rej x p k n).Calls (n + b)
  | 0 => trivial
  | n + 1 => ⟨by omega, fun y => by
      rw [show n + 1 + b - 1 = n + b by omega]
      dsimp only
      split_ifs
      · exact hk y n
      · exact rej_calls x p hk n⟩

def rew : List (X × Y) → LateR X Y M S → LateR X Y M S
  | [], k => k
  | p :: l, k => .rewind p.1 p.2 fun _ => rew l k

lemma rew_calls {k : LateR X Y M S} {b : ℕ} (hk : k.Calls b) :
    ∀ l : List (X × Y), (rew l k).Calls (l.length + b)
  | [] => hk.mono (by omega)
  | _ :: l => ⟨by simp only [List.length_cons]; omega, fun _ =>
      (rew_calls hk l).mono (by simp only [List.length_cons]; omega)⟩

variable [Fintype X] [Fintype Y]

def plant (μ : X → Law Y) (G : ℝ) (goal : (X → Option Y) → Finset X → Prop)
    (kont : (X → Option Y) → Finset X → LateR X Y M S) :
    Q X Y α → (X → Option Y) → Finset X → ℕ → LateR X Y M S
  | .ret _, c, B, _ => kont c B
  | .ask x k, c, B, n =>
      match c x with
      | some y => plant μ G goal kont (k y) c B n
      | none =>
        if h : ∃ y, Win μ G goal (k y) (Function.update c x (some y)) (insert x B) then
          plant μ G goal kont (k h.choose) (Function.update c x (some h.choose)) (insert x B) n
        else rej x (fun y => Win μ G goal (k y) (Function.update c x (some y)) B)
          (fun y n => plant μ G goal kont (k y) (Function.update c x (some y)) B n) n

lemma plant_calls (μ : X → Law Y) (G : ℝ) (goal : (X → Option Y) → Finset X → Prop)
    {kont : (X → Option Y) → Finset X → LateR X Y M S} {b : ℕ} (hk : ∀ c B, (kont c B).Calls b) :
    ∀ (t : Q X Y α) c B n, (plant μ G goal kont t c B n).Calls (n + b)
  | .ret _, _, _, _ => (hk _ _).mono (by omega)
  | .ask x k, c, B, n => by
      unfold plant
      split
      · exact plant_calls μ G goal hk _ _ _ _
      · split_ifs
        · exact plant_calls μ G goal hk _ _ _ _
        · exact rej_calls _ _ (fun y n => plant_calls μ G goal hk _ _ _ _) n

def samp {κ : Type} [Fintype κ] (μ : X → Law Y) (π : κ → X) :
    List κ → ((κ → Y) → LateR X Y M S) → LateR X Y M S
  | [], k => .coin (κ → Y) (Law.pi fun p => μ (π p)) k
  | p :: l, k => .sample (π p) fun y => samp μ π l fun w => k (Function.update w p y)

lemma samp_calls {κ : Type} [Fintype κ] (μ : X → Law Y) (π : κ → X) {b : ℕ} :
    ∀ (l : List κ) {k : (κ → Y) → LateR X Y M S}, (∀ w, (k w).Calls b) →
      (samp μ π l k).Calls (l.length + b)
  | [], _, hk => fun w => (hk w).mono (by omega)
  | _ :: l, _, hk => ⟨by simp only [List.length_cons]; omega, fun _ =>
      (samp_calls μ π l fun _ => hk _).mono (by simp only [List.length_cons]; omega)⟩

/-- Redraw the cells of V outside I, n times each, and rewind to an accepted choice. -/
def finish (μ : X → Law Y) (V I : Finset X) (g : X → Y) (acc : (X → Y) → Prop) (n : ℕ)
    (m : M) (s : S) : LateR X Y M S :=
  samp μ (fun p : V × Fin n => (p.1 : X)) (univ.filter fun p : V × Fin n => (p.1 : X) ∉ I).toList
    fun w =>
      if h : ∃ c : V → Fin n, ∀ f2 : X → Y,
        (∀ x ∈ I, f2 x = g x) → (∀ i : V, (i : X) ∉ I → f2 i = w (i, c i)) → acc f2 then
        rew ((univ.filter fun i : V => (i : X) ∉ I).toList.map
          fun i : V => ((i : X), w (i, h.choose i)))
          (.out m s)
      else .giveup

lemma finish_calls (μ : X → Law Y) (V I : Finset X) (g : X → Y) (acc : (X → Y) → Prop) (n : ℕ)
    (m : M) (s : S) {v : ℕ} (hv : V.card ≤ v) :
    (finish μ V I g acc n m s).Calls (v * n + v) := by
  refine (samp_calls (b := v) μ _ _ fun w => ?_).mono ?_
  · split_ifs
    · refine (rew_calls (b := 0) (k := .out m s) trivial _).mono ?_
      have := card_le_univ (univ.filter fun i : V => (i : X) ∉ I)
      simp only [Fintype.card_coe] at this
      simp only [List.length_map, length_toList]; omega
    · trivial
  · have := card_le_univ (univ.filter fun p : V × Fin n => (p.1 : X) ∉ I)
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at this
    have := Nat.mul_le_mul_right n hv
    simp only [length_toList]; omega

variable [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pay : M → S → (X → Y) → ℝ} (ms : List M)

lemma winLateR_scale {pay' : M → S → (X → Y) → ℝ} {a : ℝ} (h : ∀ m s f, a * pay m s f ≤ pay' m s f) :
    ∀ (t : LateR X Y M S) f tab, a * sc.winLateR pay ms t f tab ≤ sc.winLateR pay' ms t f tab
  | .giveup, _, _ => by simp [winLateR]
  | .out _ _, _, _ => by
      simp only [winLateR]; split_ifs
      · simp
      · exact h _ _ _
  | .query x k, f, _ => winLateR_scale h (k (f x)) f _
  | .sample _ _, _, _ => by
      simp only [winLateR, ← Law.E_mul]; exact Law.E_mono _ fun _ => winLateR_scale h _ _ _
  | .rewind _ _ _, _, _ => by
      simp only [winLateR]; split_ifs <;> exact winLateR_scale h _ _ _
  | @LateR.coin _ _ _ _ _ _ _ _, _, _ => by
      simp only [winLateR, ← Law.E_mul]; exact Law.E_mono _ fun _ => winLateR_scale h _ _ _

lemma winLateR_nonneg (hp : ∀ m s f, 0 ≤ pay m s f) (t : LateR X Y M S) (f tab) :
    0 ≤ sc.winLateR pay ms t f tab := by
  simpa using sc.winLateR_scale ms (pay := pay) (a := 0) (by simpa using hp) t f tab

lemma win_qR (f : X → Y) (tab) (k : α → LateR X Y M S) : ∀ t : Q X Y α,
    sc.winLateR pay ms (qR t k) f tab = sc.winLateR pay ms (k (t.run f)) f tab
  | .ret _ => rfl
  | .ask x k' => win_qR f tab k (k' (f x))

lemma win_simR (k : α → LateR X Y M S) (φ : α → ℝ) :
    ∀ (t : Q X Y α) (c : X → Option Y) (f : X → Y) (tab),
    (∀ (g f2 : X → Y) (tab2), (∀ x y, c x = some y → g x = y) → (∀ x y, c x = some y → f2 x = f x) →
      (∀ x ∈ t.calls g, c x = none → f2 x = g x) →
        φ (t.run g) ≤ sc.winLateR pay ms (k (t.run g)) f2 tab2) →
    (Law.pi sc.μ).E (fun f' => φ (t.run (over c f'))) ≤ sc.winLateR pay ms (simR t c k) f tab
  | .ret a, c, f, tab, H => by
      refine Law.E_le _ fun f' => ?_
      exact H (over c f') f tab (fun x y h => by simp [over, h]) (fun _ _ _ => rfl)
        (fun x hx => by simp [Q.calls] at hx)
  | .ask x k', c, f, tab, H => by
      unfold simR
      split
      · rename_i y hy
        have e : ∀ f', over c f' x = y := fun f' => by simp [over, hy]
        simp only [Q.run, e]
        refine win_simR k φ (k' y) c f tab fun g f2 tab2 h1 h2 h3 => ?_
        have hg := h1 x y hy
        have := H g f2 tab2 h1 h2 (fun z hz hc => by
          simp only [Q.calls, hg, List.mem_cons] at hz
          rcases hz with rfl | hz
          · simp [hy] at hc
          · exact h3 z hz hc)
        simpa only [Q.run, hg] using this
      · rename_i hy
        rw [pi_update sc.μ x]
        refine Law.E_mono _ fun y => ?_
        have e2 : ∀ f', over (Function.update c x (some y)) f' x = y := fun f' => by simp [over]
        simp only [Q.run, over_update c hy, e2]
        refine win_simR k φ (k' y) _ _ _ fun g f2 tab2 h1 h2 h3 => ?_
        have hg : g x = y := h1 x y (by simp)
        have hne : ∀ z w, c z = some w → z ≠ x := fun z w h hz => by subst hz; simp [hy] at h
        have := H g f2 tab2
          (fun z w h => h1 z w (by rw [Function.update_of_ne (hne z w h)]; exact h))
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

lemma win_rej (x : X) (p : Y → Prop) (k : Y → ℕ → LateR X Y M S) {lam G e : ℝ} (hl : 0 ≤ lam)
    (hG : 1 ≤ G) (he : 0 ≤ e) (hp : 1 ≤ G * (sc.μ x).E fun y => ind (p y)) (Inv : (X → Y) → Prop)
    (hI : ∀ f y, Inv f → Inv (Function.update f x y)) : ∀ n : ℕ,
    (∀ f tab y (n' : ℕ), n' ≤ n → Inv f → p y →
      lam * (n' + 1 - e) ≤ sc.winLateR pay ms (k y n') (Function.update f x y) tab) →
    ∀ f tab, Inv f → lam * (n + 1 - (e + G)) ≤ sc.winLateR pay ms (rej x p k n) f tab
  | 0, _, _, _, _ => by
      simp only [rej, winLateR]
      exact mul_nonpos_of_nonneg_of_nonpos hl (by push_cast; linarith)
  | n + 1, H, f, tab, hf => by
      simp only [rej, winLateR]
      refine le_trans (b := (sc.μ x).E fun y => lam * (n + 1 - (e + G)) + lam * G * ind (p y)) ?_
        (Law.E_mono _ fun y => ?_)
      · rw [Law.E_add, Law.E_const, Law.E_mul]
        have := mul_le_mul_of_nonneg_left hp hl
        push_cast; linarith
      · split_ifs with h
        · have := H f ((x, y) :: tab) y n (by omega) hf h
          rw [ind_pos h]; linarith
        · have := win_rej x p k hl hG he hp Inv hI n
            (fun f tab y n' h => H f tab y n' (by omega)) _ ((x, y) :: tab) (hI f y hf)
          rw [ind_neg h]; linarith

lemma win_plant {G lam : ℝ} (goal : (X → Option Y) → Finset X → Prop)
    (kont : (X → Option Y) → Finset X → LateR X Y M S) (hl : 0 ≤ lam) (hG : 1 ≤ G) (N : ℕ)
    (hk : ∀ c B f tab, goal c B → (∀ x y, c x = some y → x ∉ B → f x = y) →
      lam * (N + 1) ≤ sc.winLateR pay ms (kont c B) f tab) :
    ∀ (t : Q X Y α) (d : ℕ) c B (n : ℕ) f tab, t.Depth d → Win sc.μ G goal t c B → n ≤ N →
      (∀ x y, c x = some y → x ∉ B → f x = y) →
      lam * (n + 1 - d * G) ≤ sc.winLateR pay ms (plant sc.μ G goal kont t c B n) f tab
  | .ret _, d, c, B, n, f, tab, _, hw, hn, hf => by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hl) (hk c B f tab hw hf)
      have : (n : ℝ) ≤ N := by exact_mod_cast hn
      have : 0 ≤ d * G := by positivity
      linarith
  | .ask x k, d, c, B, n, f, tab, hd, hw, hn, hf => by
      obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := hd.1; omega⟩
      have hd2 : ∀ y, (k y).Depth d := hd.2
      have hm : lam * (n + 1 - ((d + 1 : ℕ) : ℝ) * G) ≤ lam * (n + 1 - d * G) :=
        mul_le_mul_of_nonneg_left (by push_cast; linarith) hl
      unfold Win at hw
      unfold plant
      split
      · rename_i y hy
        simp only [hy] at hw
        exact hm.trans (win_plant goal kont hl hG N hk _ d c B n f tab (hd2 y) hw hn hf)
      · rename_i hy
        simp only [hy] at hw
        split_ifs with h
        · refine hm.trans (win_plant goal kont hl hG N hk _ d _ _ n f tab (hd2 _) h.choose_spec hn
            fun z y hz hB => ?_)
          simp only [mem_insert, not_or] at hB
          rw [Function.update_of_ne hB.1] at hz
          exact hf z y hz hB.2
        · have := sc.win_rej (pay := pay) ms x _
            (fun y n => plant sc.μ G goal kont (k y) (Function.update c x (some y)) B n)
            (e := d * G) hl hG (by positivity) (hw.resolve_left h)
            (fun f => ∀ x y, c x = some y → x ∉ B → f x = y)
            (fun f y hf z w hz hB => by
              rw [Function.update_of_ne (fun e => by subst e; simp [hy] at hz)]; exact hf z w hz hB)
            n (fun f tab y n' h1 hf h2 =>
              win_plant goal kont hl hG N hk _ d _ B n' _ tab (hd2 y) h2 (by omega)
                fun z w hz hB => by
                  by_cases e : z = x
                  · subst e; simpa using hz
                  · rw [Function.update_of_ne e] at hz ⊢; exact hf z w hz hB) f tab hf
          refine le_trans (le_of_eq ?_) this
          push_cast; ring

lemma win_samp {κ : Type} [Fintype κ] (π : κ → X) : ∀ (l : List κ) (k : (κ → Y) → LateR X Y M S)
    (φ : (κ → Y) → ℝ) (f : X → Y) (tab : List (X × Y)),
    (∀ w f2 tab2, tab ⊆ tab2 → (∀ x, (∀ p ∈ l, π p ≠ x) → f2 x = f x) →
      (∀ p ∈ l, (π p, w p) ∈ tab2) → φ w ≤ sc.winLateR pay ms (k w) f2 tab2) →
    piE (fun p => sc.μ (π p)) φ ≤ sc.winLateR pay ms (samp sc.μ π l k) f tab
  | [], k, φ, f, tab, H => Law.E_mono _ fun w => H w f tab (List.Subset.refl _) (fun _ _ => rfl)
      (by simp)
  | p :: l, k, φ, f, tab, H => by
      unfold piE
      rw [pi_update _ p]
      refine Law.E_mono _ fun y => ?_
      refine win_samp π l _ (fun w => φ (Function.update w p y)) _ _ fun w f2 tab2 h1 h2 h3 => ?_
      refine H _ f2 tab2 (fun z hz => h1 (List.mem_cons_of_mem _ hz)) (fun x hx => ?_)
        fun p' hp' => ?_
      · rw [h2 x fun q hq => hx q (List.mem_cons_of_mem _ hq),
          Function.update_of_ne (hx p (by simp)).symm]
      · by_cases e : p' = p
        · subst e; rw [Function.update_self]; exact h1 (by simp)
        · rw [Function.update_of_ne e]; exact h3 p' (by simpa [e] using hp')

lemma win_rew (k : LateR X Y M S) (tab : List (X × Y)) (g : X → Y) :
    ∀ (l : List (X × Y)) (f : X → Y), l ⊆ tab → (∀ p ∈ l, g p.1 = p.2) →
      (∀ x, (∀ p ∈ l, p.1 ≠ x) → g x = f x) →
      sc.winLateR pay ms (rew l k) f tab = sc.winLateR pay ms k g tab
  | [], f, _, _, h => by
      have : g = f := funext fun x => h x (by simp)
      rw [this]; rfl
  | p :: l, f, h1, h2, h3 => by
      simp only [rew, winLateR]
      rw [if_pos (h1 (by simp))]
      refine win_rew k tab g l _ (fun z hz => h1 (List.mem_cons_of_mem _ hz))
        (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) fun x hx => ?_
      by_cases e : x = p.1
      · subst e; rw [Function.update_self]; exact h2 p (by simp)
      · rw [Function.update_of_ne e]
        refine h3 x fun q hq => ?_
        rcases List.mem_cons.1 hq with rfl | hq
        · exact fun h => e h.symm
        · exact hx q hq

lemma win_finish {γ : ℝ} {V : Finset X} {acc A : (X → Y) → Prop} {I : (X → Y) → Finset X}
    (h : Imp sc.μ γ V acc A I) {g : X → Y} (hg : A g) {n : ℕ} (hn : 1 ≤ n) {m : M} {s : S}
    (hm : m ∉ ms) (hp : ∀ f, acc f → 1 ≤ pay m s f) (f : X → Y) (tab)
    (hf : ∀ x ∈ I g, f x = g x) :
    1 - V.card * (2 : ℝ) ^ γ / n ≤ sc.winLateR pay ms (finish sc.μ V (I g) g acc n m s) f tab := by
  refine (h.hit g hg n hn).trans (sc.win_samp ms (fun p : V × Fin n => (p.1 : X)) _ _ _ f tab
    fun w f2 tab2 _ h2 h3 => ?_)
  split_ifs with hc
  swap
  · rw [ind_neg hc]; exact le_refl _
  rw [ind_pos hc, sc.win_rew ms _ tab2
    (fun x => if hx : x ∈ V ∧ x ∉ I g then w (⟨x, hx.1⟩, hc.choose ⟨x, hx.1⟩) else f2 x)]
  · simp only [winLateR, if_neg hm]
    refine hp _ (hc.choose_spec _ (fun x hx => ?_) fun i hi => ?_)
    · rw [dif_neg fun h => h.2 hx, h2 x, hf x hx]
      intro p hp e
      simp only [mem_toList, mem_filter] at hp
      exact hp.2 (e ▸ hx)
    · rw [dif_pos ⟨i.2, hi⟩]
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    exact h3 (i, hc.choose i) (by simpa using hi)
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    simp only [mem_toList, mem_filter] at hi
    exact dif_pos ⟨i.2, hi.2⟩
  · intro x hx
    refine dif_neg fun h => hx _ (List.mem_map.2 ⟨⟨x, h.1⟩, ?_, rfl⟩) rfl
    simpa using h.2
end Scheme
end PlainSigFloors
