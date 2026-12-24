import Vrf.Vole.Quantum.Proof.Running
/-! # Adaptive soundness with digests -/
noncomputable section
namespace Vrf.Vole
open Classical Common Qrom Select Vole.Count Function
open Quantum (Tabled Still)
open scoped ENNReal
variable {Q Z G K Y α β : Type} {R : Q → Type} {V : Z → Type} {RG : G → Type} {ν : (z : Z) → PMF (V z)}
  {E : Env G RG} {a : G → Bool} {o m : Z → Bool} {ε ε' : ℝ} {q d h : ℕ}

theorem reads_mark {a o m : Q → Bool} (hm : ∀ x, m x → o x) {f : Prog Q R β} {j} (u : Reads a o f j) : Reads a m f j := by
  induction f generalizing j with
  | ret b => trivial
  | draw p k ih => exact u
  | ask x k ih =>
    have : (m x).toNat ≤ (o x).toNat := by have := hm x; cases e : m x <;> simp_all
    exact ⟨u.1, this.trans u.2.1, fun r => (ih r (u.2.2 r)).mono (Nat.sub_le_sub_left this _)⟩
theorem counted_mark {a o m : Q → Bool} (hm : ∀ x, m x → o x) {p : Prog Q R β} {j} (c : Counted a o j q d h p) : Counted a m j q d h p :=
  let ⟨B, b, e⟩ := c; ⟨B, ⟨b.1, fun i => (caps_mark (b.2 i) hm).mono (fun _ => reads_mark hm) le_rfl le_rfl le_rfl⟩, e⟩
theorem player_mark (hm : ∀ z, m z → o z) {p : Prog (Z ⊕ G) (Two V RG) β} (c : Player a o q d h p) : Player a m q d h p :=
  counted_mark (fun | .inl z => hm z | .inr _ => id) c
theorem law_drop (E : Env Q R) (p : Prog Q R α) (f : α → Prog Q R β) (t : α → Prop) :
    E.law ((fun y => t y.1) <$> (p >>= fun y => (y, ·) <$> f y)) = E.law (t <$> p) := by
  refine congrArg E.start.bind (funext fun s => ?_)
  rw [lawWith_map, lawWith_map, bind_eq, lawWith_bind, PMF.map_comp, PMF.map_comp, PMF.map_bind, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun r => ?_)
  rw [lawWith_map, PMF.map_comp]
  exact PMF.map_const _ (t r.1)

/-- A check after the player, whose calls are free. -/
theorem serve_after {p : Prog (Z ⊕ G) (Two V RG) α} {chk : α → Prog Z V β} (hc : ∀ y, NoDraw (chk y)) {test : α × β → Prop}
    {win : Table V → α → Prop} (h0 : 0 ≤ ε) (h0' : 0 ≤ ε') (t : Tabled E a) (pl : Player a o q d h p)
    (imp : ∀ g y, test (y, val g (chk y)) → win g y) (need : List Z)
    (plant : ∀ l : List Z, ∃ P m, (∀ z, m z → o z) ∧ Serves P (drawOn ν l) id (fun g y => win g y ∧ ∀ z ∈ need, z ∈ l) m ε ε') :
    passes ν E (p >>= fun y => Core.left ((y, ·) <$> chk y)) test ≤ .ofReal ((√(ε' + h * ε) + 2 * √(q * d * ε)) ^ 2) := by
  rw [passes, law_map, ← mean_ind_true, Common.mean_map]
  refine beside_le ν E _ _ (fun _ => need) fun l => ?_
  obtain ⟨P, m, mo, s⟩ := plant l
  refine le_trans (mean_mono _ fun g _ => ?_) (plant_beside s h0 h0' mo t pl)
  rw [law_then E g p fun y => noDraw_map _ (hc y), Common.mean_map]
  refine mean_mono _ fun y _ => ?_
  rw [← ind_and, val_map]
  exact ind_mono fun k => ⟨imp g y k.1, k.2⟩

/-- Reads the points of a list into a table. -/
def readAll (l : List Z) (t : Table V) : Prog Z V (Table V) := l.foldr (fun z w => .ask z fun v => (update · z v) <$> w) (.ret t)
theorem readAll_plain (l : List Z) (t : Table V) : NoDraw (readAll l t) := by
  induction l with
  | nil => trivial
  | cons z l ih => exact fun _ => noDraw_map _ ih
theorem readAll_calls {l : List Z} (hl : ∀ z ∈ l, ¬ o z) (t : Table V) : Law.Calls o (readAll l t) 0 := by
  induction l with
  | nil => trivial
  | cons z l ih =>
    have : o z = false := by simpa using hl z List.mem_cons_self
    exact ⟨by simp [this], fun _ => by
      rw [Nat.zero_sub]; exact lawCalls_map _ (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))⟩
theorem readAll_val (g : Table V) {l : List Z} (t : Table V) {z} (hz : z ∈ l) : val g (readAll l t) z = g z := by
  induction l with
  | nil => cases hz
  | cons y l ih =>
    show val g ((update · y (g y)) <$> readAll l t) z = _
    rw [val_map]
    by_cases e : z = y
    · subst e; simp
    · rw [update_of_ne e]; exact ih ((List.mem_cons.1 hz).resolve_left e)
theorem passes_split (p : Prog (Z ⊕ G) (Two V RG) α) (t u : α → Prop) :
    passes ν E p t ≤ passes ν E p (fun y => t y ∧ u y) + passes ν E p fun y => t y ∧ ¬ u y := by
  simp only [passes, law_map, ← mean_ind_true, Common.mean_map, ← mean_add]
  exact mean_mono _ fun y _ => (ind_mono fun k => by tauto).trans (ind_or_le _ _)

theorem chained_of (dig : Digests) (sh : DigestsShared) : Chained := by
  intro Z G K α Y V RG _ ν E a P J D _ _ C _ o m win script p q d h n r₀ ε ε₀ M h0 h0' hM card t ok pt apart near o' pl okP f
  let g₀ : Table V := fun z => (ν z).support_nonempty.some
  let l := pt.1.toFinset.toList
  have hl (z) : z ∈ l ↔ m z := by simp [l]
  obtain ⟨x₀, -⟩ := ((Core.beside (.random ν) E).law p).support_nonempty
  let p' := P.play ν p >>= fun y => Core.left (R' := RG) ((y, ·) <$> readAll l g₀)
  have same (g) (y : Y) := near g (val g (readAll l g₀)) y fun z hz => readAll_val g g₀ ((hl z).2 hz)
  have pl' := PublicCoin.play_player ν okP pl
  let b := (if C.Apart then Select.chainBound else sharedBound) (Core.work q d (h + n + 1)) ε M J
  have b0 : 0 ≤ b := by
    have := work_nonneg q d (h + n + 1)
    simp only [b]; split_ifs <;> [unfold Select.chainBound; unfold sharedBound] <;> positivity
  have w0 := mul_nonneg (work_nonneg q d (h + n + r₀)) h0'
  rw [P.cheats_eq]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg w0 b0) ?_
  have e : passes ν E (P.play ν p) (·.isSome) = passes ν E p' (·.1.isSome) := by
    simp only [passes, p', left_map]; rw [law_drop _ _ _ fun x : Option Y => x.isSome = true]
  rw [e, ENNReal.ofReal_add w0 b0]
  refine (passes_split p' _ fun y => ∃ v, y.1 = some v ∧ win y.2 v).trans (add_le_add ?_ ?_)
  · refine (serve_after (fun _ => readAll_plain l g₀) (win := fun g y => ∃ v, y = some v ∧ win g v) (ε' := r₀ * ε₀) h0' (by positivity) t pl'
      (fun g y ⟨_, v, e, u⟩ => ⟨v, e, (same g v).2.1 u⟩) l fun l' => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · obtain ⟨P₀, s₀⟩ := pt.on l'
      obtain ⟨P', s⟩ := s₀.opt
      exact ⟨P', m, fun z hz => by simp [o', hz], s.weaken fun g y ⟨⟨v, e, u⟩, k⟩ => ⟨v, e, u, k⟩⟩
    · exact (root_le_work h0' le_rfl ..).trans_eq (by push_cast; rfl)
  · have pl'' : Player a (o ∘ C.cell) q d (h + n) p' := Counted.bind (n := 0) (player_mark (fun z hz => by simp [o', show o (C.cell z) from hz]) pl')
      fun y => calls_left (lawCalls_map _ (readAll_calls (fun z hz => apart z ((hl z).1 hz)) g₀))
    have imp : Implies ν E p' (fun y => y.1.isSome ∧ ¬ ∃ v, y.1 = some v ∧ win y.2 v) fun g y => False ∨
        C.Hit g (script y.2 (y.1.getD (P.view g₀ x₀))).1 (script y.2 (y.1.getD (P.view g₀ x₀))).2 := fun g hg y hy u => by
      rw [law_then E g _ fun y => noDraw_map _ (readAll_plain l g₀)] at hy
      obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      simp only [val_map] at u ⊢
      obtain ⟨v, rfl, k⟩ := PublicCoin.play_implies ν okP E p f g hg x hx u.1
      rw [Option.getD_some, (same g v).1]
      exact .inr (k.resolve_left fun k => u.2 ⟨v, rfl, (same g v).2.2 k⟩)
    have key (ap : Prop) (bd) (H : OnChains ap (fun a o p => Player a o q d (h + n) p) bd) (hap : ap → C.Apart) :=
      H Z G K _ V RG J D C ν E a o p' _ _ ∅ (fun _ => False) ε M 0 h0 hM le_rfl (by simp) card ok hap t pl'' imp
    simp only [add_zero] at key
    simp only [b]
    split_ifs with ap
    · simpa using key _ _ (dig q d (h + n)) fun _ => ap
    · simpa using key _ _ (sh q d (h + n)) False.elim
end Vrf.Vole
