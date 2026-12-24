import Vrf.Vole.AesHide.Proof.Quantum.View
import Vrf.Vole.AesHide.Proof.Clean
import Vrf.Vole.AesHide.Statement.QuantumMeaning
import Vrf.Math.Runs
/-! # The share of the secrets on which a query's tests or checks pass -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Finset Function
open scoped ENNReal
variable {P : Params} {G U β γ : Type} {RG : G → Type} (A : Users P U) (side : Qrom.Table RG) (g : Ω P)

/-- The value of a routine of the simulator when all trials fail. -/
def mutedVal (p : Sim P RG β) : β := val (Math.join side (tab g)) (p.via A.mute)
theorem mutedVal_bind (p : Sim P RG β) (f : β → Sim P RG γ) : mutedVal A side g (p >>= f) = mutedVal A side g (f (mutedVal A side g p)) := by
  simp only [mutedVal, via_bind, val_bind]
theorem mutedVal_trying (t : Trial P) (yes : _ → Sim P RG β) (no) : mutedVal A side g (trying t yes no) = mutedVal A side g no := by
  rcases t with t | t <;> rw [trying, mutedVal_bind] <;> rfl
def Kept.fed (R : P.St → Rest P) (y : Kept P) : Kept P := { y with r := R y.m.s }
/-- The shelf with the blocks R. -/
def Shelf.fed (R : P.St → Rest P) (l : Shelf P) : Shelf P := l.map fun e => (e.1, e.2.1, e.2.2.map (Kept.fed R))
def Right (δ : U → Off) (t : Trial P) : Prop := ∃ w ∈ witOf side (A.at' δ) t.st, t.Passes w
theorem witOf_at (δ : U → Off) (s) : witOf side (A.at' δ) s = if A.true' s then some (A.wit s (δ (A.owner s))) else none := by
  simp only [witOf, Users.at', val_pure]; split <;> rfl
variable {A side}
theorem ev_fails {δ : U → Off} {t : Trial P} (h : ¬ Right A side δ t) (yes : _ → Sim P RG β) (no) :
    ev side (A.at' δ) g (trying t yes no) = ev side (A.at' δ) g no := by
  cases e : witOf side (A.at' δ) t.st with
  | some w => rw [ev_trying g e, if_neg fun a => h ⟨w, e, a⟩]
  | none =>
    have e' : val side (A.at' δ t.st) = none := Option.map_eq_none_iff.1 e
    rcases t with t | t <;> rw [trying, ev_bind]
    · have : ev side (A.at' δ) g (call (R := Replies P RG) (.inl (.test t.1 t.2))) = none := by
        simp only [ev, via_call, replies, Wits.answer, val_map, val_side]; erw [e']; rfl
      rw [this]; rfl
    · have : ev side (A.at' δ) g (call (R := Replies P RG) (.inr t)) = none := by
        simp only [ev, via_call, replies, val_map, val_side]; erw [e']; rfl
      rw [this]; rfl
theorem card_Off : Fintype.card Off = 2 ^ 128 - 2 := by
  have ne : (0 : Blk) ≠ num 1 := fun h => by simpa [num] using congrFun h 0
  have := card_sdiff_of_subset (subset_univ ({0, num 1} : Finset Blk))
  rw [card_pair ne, card_univ, card_Blk] at this
  rw [Fintype.card_subtype, ← this]
  exact congrArg _ (by ext x; simp)
/-- The chance of one offset. -/
def share : ℝ≥0∞ := .ofReal (1 / (2 ^ 128 - 2))
theorem off_le (x : Blk) : mean (unif Off) (fun y => ind (y.1 = x)) ≤ share := by
  have : share = (Fintype.card Off : ℝ≥0∞)⁻¹ := by
    rw [card_Off, share, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_natCast]; norm_num
  rw [this]
  by_cases h : x ≠ 0 ∧ x ≠ num 1
  · refine le_of_eq ((tsum_eq_single (⟨x, h⟩ : Off) fun y hy => ?_).trans ?_)
    · beta_reduce; rw [ind_neg fun e => hy (Subtype.ext e), mul_zero]
    · beta_reduce; rw [ind_pos rfl, mul_one, PMF.uniformOfFintype_apply]
  · exact mean_le _ fun y _ => (ind_neg fun e : y.1 = x => h (e ▸ y.2)).trans_le zero_le
variable [Fintype U] [Fintype P.St]
theorem user_le (u : U) (x : Blk) : mean (unif (U → Off)) (fun δ => ind ((δ u).1 = x)) ≤ share := by
  rw [← Math.mean_unif_update u]
  exact mean_le _ fun δ _ => by simpa only [update_self] using off_le x
instance : Fintype (P.St → Rest P) := @Pi.instFintype _ _ _ _ fun _ => (inferInstance : Fintype (Rest P))
variable (P U) in
/-- The offsets and the blocks of each statement. -/
def secrets : PMF ((U → Off) × (P.St → Rest P)) := (unif (U → Off)).bind fun δ => (unif (P.St → Rest P)).map (δ, ·)
variable (ok : A.Ok)
include ok
theorem test_le (s x) : mean (secrets P U) (fun ω => ind (Right A side ω.1 (.inl (s, x)))) ≤ share := by
  simp only [secrets, mean_bind, mean_map, mean_const]
  refine le_trans (mean_mono _ fun δ _ => ind_mono ?_) (user_le (A.owner s) x)
  rintro ⟨w, hw, e⟩
  rw [witOf_at] at hw
  by_cases t : A.true' s
  · obtain rfl : A.wit s (δ (A.owner s)) = w := by simpa [Trial.st, t] using hw
    exact (ok s _ t).2.symm.trans e
  · simp [Trial.st, t] at hw
theorem ans_le (y : Kept P) (j x) : mean (secrets P U) (fun ω => ind (Right A side ω.1 ((y.fed ω.2).isAns j x))) ≤ share := by
  rcases j with p | j
  · exact test_le (side := side) ok y.m.s
      (invFun (fun s => orth s + (part y.m.c p.1 p.2.succ + 1) • s) (x + (y.told 0).node p))
  have st (R) : ((y.fed R).isAns (.inr j) x).st = y.m.s := by rcases j with j | j <;> rfl
  simp only [secrets, mean_bind, mean_map]
  refine mean_le _ fun δ _ => ?_
  rw [← Math.mean_unif_update y.m.s]
  refine mean_le _ fun R _ => le_trans (mean_mono _ fun r _ => ind_mono ?_)
    ((fill_block (y.told (A.wit y.m.s (δ (A.owner y.m.s)))).unseen j x).trans ?_)
  · rintro ⟨w, hw, e⟩
    rw [st, witOf_at] at hw
    rw [Kept.passes_ans, Kept.ans, ans_inr] at e
    by_cases t : A.true' y.m.s
    · obtain rfl : A.wit y.m.s (δ (A.owner y.m.s)) = w := by simpa [t] using hw
      simpa only [Kept.blocks, Kept.fed, update_self, Kept.told] using e.symm
    · simp [t] at hw
  · rw [share, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
    refine ENNReal.div_le_div_left (ENNReal.ofReal_le_of_le_toReal ?_) _
    simp
/-- A query's answer changes on a share of at most 2ν trials. -/
theorem differ_le (l : Shelf P) : ∀ ν z, 0 < ν ∨ z.isRight → mean (secrets P U) (fun ω =>
    ind (ev side (A.at' ω.1) g (answer ν (l.fed ω.2) z) ≠ mutedVal A side g (answer ν l z))) ≤ (2 * ν : ℕ) * share := by
  have zero {ν} {E : _ → Prop} (h : ∀ ω, ¬ E ω) : mean (secrets P U) (fun ω => ind (E ω)) ≤ (2 * ν : ℕ) * share :=
    mean_le _ fun ω _ => (ind_neg (h ω)).trans_le zero_le
  have more {ν} {E E₁ E₂ E₃ : _ → Prop} (h : ∀ ω, E ω → E₁ ω ∨ E₂ ω ∨ E₃ ω) (h₁ : mean (secrets P U) (fun ω => ind (E₁ ω)) ≤ share)
      (h₂ : mean (secrets P U) (fun ω => ind (E₂ ω)) ≤ share) (h₃ : mean (secrets P U) (fun ω => ind (E₃ ω)) ≤ (2 * ν : ℕ) * share) :
      mean (secrets P U) (fun ω => ind (E ω)) ≤ (2 * (ν + 1) : ℕ) * share := by
    refine (mean_mono _ fun ω _ => (ind_mono (h ω)).trans ((ind_or_le _ _).trans (add_le_add le_rfl (ind_or_le _ _)))).trans ?_
    rw [mean_add, mean_add]
    exact (add_le_add h₁ (add_le_add h₂ h₃)).trans_eq (by push_cast; ring)
  induction l with
  | nil => exact fun ν z _ => zero fun ω => by simp only [Shelf.fed, List.map_nil, answer_nil]; exact fun h => h rfl
  | cons e l ih =>
    obtain ⟨s, σ, _ | y⟩ := e
    · intro ν z hν
      have c (R) : Shelf.fed R ((s, σ, none) :: l) = (s, σ, none) :: Shelf.fed R l := rfl
      simp only [c]
      by_cases h : ∃ s', z = .inl (.salt s')
      · obtain ⟨s', rfl⟩ := h
        simp only [answer_salt]
        split; exacts [zero fun ω h => h rfl, ih _ _ hν]
      · simp only [answer_none _ _ _ _ _ fun s' e => h ⟨s', e⟩]; exact ih _ _ hν
    have c (R) : Shelf.fed R ((s, σ, some y) :: l) = (s, σ, some (y.fed R)) :: Shelf.fed R l := rfl
    have rest (ν z) (hν : 0 < ν ∨ z.isRight) : mean (secrets P U) (fun ω => ind (ev side (A.at' ω.1) g
        (below ν (Shelf.fed ω.2 l) (y.fed ω.2) z) ≠ mutedVal A side g (below ν l y z))) ≤ (2 * ν : ℕ) * share := by
      have e (R) : (y.fed R).shown z = y.shown z := rfl
      simp only [below, e]
      cases y.shown z; exacts [ih _ _ hν, zero fun ω h => h rfl]
    simp only [c]
    rintro ν (z | ⟨k, f, x⟩ | ⟨K, x⟩) hν
    · by_cases h : ∃ σ' δ, z = .coins σ' δ
      · obtain ⟨σ', δ, rfl⟩ := h
        have e (R) : (y.fed R).D = y.D := rfl
        simp only [answer_coins, e]
        split
        · next eq =>
          obtain ⟨ν, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by simp at hν; omega⟩
          have sh : y.shown (.inl (.coins σ' δ)) = some (tab y.B _) := by simp [Kept.shown, Links.at, Links.Starts, eq]
          refine more (fun ω h => .inl (by_contra fun n => h ?_)) (test_le (side := side) ok y.m.s δ) (test_le (side := side) ok y.m.s δ) (zero fun _ => id)
          erw [ev_fails g n, mutedVal_trying]
          have e (R) : (y.fed R).shown (.inl (.coins σ' δ)) = y.shown _ := rfl
          simp only [below, e, sh]; rfl
        · exact rest _ _ hν
      · simp only [answer_hash _ _ _ _ _ _ fun a b e => h ⟨a, b, e⟩]; exact rest _ _ hν
    · by_cases h : ∃ j, y.m.key j = k
      · rcases ν with _ | ν
        · refine zero fun ω a => a ?_
          rw [answer_lo_zero _ _ _ (y.fed ω.2) _ _ _ h, answer_lo_zero _ _ _ _ _ _ _ h]; rfl
        set v := mutedVal A side g (older ν l k f x)
        cases f
        · refine more (fun ω a => ?_) (ans_le (side := side) ok y h.choose x) (test_le (side := side) ok y.m.s (v + (y.told 0).arg h.choose))
            (ih ν (.inr (.inl (k, false, x))) (.inr rfl))
          by_contra n
          obtain ⟨n1, n2, n3⟩ : _ ∧ _ ∧ _ := by simpa only [not_or, ne_eq, not_not] using n
          rw [answer_inv _ _ _ _ (y.fed ω.2) _ _ h, answer_inv _ _ _ _ _ _ _ h, mutedVal_trying, mutedVal_bind, mutedVal_trying] at a
          erw [ev_fails g n1, ev_bind, n3] at a
          exact a (ev_fails g n2 _ _)
        · refine more (fun ω a => ?_) (test_le (side := side) ok y.m.s (x + (y.told 0).arg h.choose)) (ans_le (side := side) ok y h.choose v)
            (ih ν (.inr (.inl (k, true, x))) (.inr rfl))
          by_contra n
          obtain ⟨n1, n2, n3⟩ : _ ∧ _ ∧ _ := by simpa only [not_or, ne_eq, not_not] using n
          rw [answer_fwd _ _ _ _ (y.fed ω.2) _ _ h, answer_fwd _ _ _ _ _ _ _ h, mutedVal_trying, mutedVal_bind, mutedVal_trying] at a
          erw [ev_fails g n1, ev_bind, n3] at a
          exact a (ev_fails g n2 _ _)
      · refine le_of_eq_of_le (congrArg _ (funext fun ω => ?_)) (ih ν _ hν)
        rw [answer_lo _ _ _ _ (y.fed ω.2) _ _ _ h, answer_lo _ _ _ _ _ _ _ _ h]
    · by_cases h : ∃ δ, K = y.κ δ
      · rcases ν with _ | ν
        · refine zero fun ω a => a ?_
          rw [answer_hi_zero _ _ _ (y.fed ω.2) _ _ h, answer_hi_zero _ _ _ _ _ _ h]; rfl
        refine more (fun ω a => ?_) (test_le (side := side) ok y.m.s h.choose) (test_le (side := side) ok y.m.s h.choose) (rest ν (.inr (.inr (K, x))) (.inr rfl))
        by_contra n
        obtain ⟨n1, -, n3⟩ : _ ∧ _ ∧ _ := by simpa only [not_or, ne_eq, not_not] using n
        rw [answer_hi_succ _ _ _ _ (y.fed ω.2) _ _ h, answer_hi_succ _ _ _ _ _ _ _ h, mutedVal_trying] at a
        erw [ev_fails g n1] at a
        exact a n3
      · refine le_of_eq_of_le (congrArg _ (funext fun ω => ?_)) (rest ν _ hν)
        rw [answer_hi _ _ _ _ (y.fed ω.2) _ _ h, answer_hi _ _ _ _ _ _ _ h]
end Vrf.Vole.Cipher
