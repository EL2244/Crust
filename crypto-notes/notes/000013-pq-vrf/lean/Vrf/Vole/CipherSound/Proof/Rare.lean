import Vrf.Vole.CipherSound.Proof.Links
import Vrf.Select.Proof.ExpandTop
import Vrf.Vole.Rounds.Main
/-! # The share of lucky answers in each cell -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Qrom Select Gadget Fintype Equiv Function
open scoped ENNReal
variable {X Q β : Type} {R : Q → Type} {RX : X → Type} {P : Params}

theorem seen_logged {g g' : Table R} {p : Prog Q R β} (h : Seen g g' p) : val g' (logged p) = val g (logged p) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _ h
  | ask z k ih => obtain ⟨e, h⟩ := seen_ask.1 h; simp only [logged, val_ask, val_map, e, ih _ h]
theorem logged_count {o : Q → Bool} {p : Prog Q R β} {n} (h : Law.Calls o p n) (g : Table R) :
    (val g (logged p)).2.countP o ≤ n := by
  induction p generalizing n with
  | ret a => exact Nat.zero_le _
  | draw p k ih => exact ih _ (h _ p.support_nonempty.some_mem)
  | ask z k ih =>
    have := ih _ (h.2 (g z)); have := h.1
    simp only [logged, val_ask, val_map, List.countP_cons]
    cases e : o z <;> simp [e] at * <;> omega
theorem used_le (l : List (Z P ⊕ X)) : (used l).length ≤ l.countP Sum.isLeft := by
  induction l with
  | nil => rfl
  | cons z l ih => rcases z with (z | z | z) | z <;> simp [used, List.countP_cons] at ih ⊢ <;> omega
theorem portion_mean {α : Type} {i : Fintype α} (j : Fintype α) [Nonempty α] {E : α → Prop} {r : ℝ} (h : @portion α j E ≤ r) :
    mean (@unif α i _) (fun v => ind (E v)) ≤ .ofReal r := by
  obtain rfl := Subsingleton.elim i j
  exact le_of_mass (T := {v | E v}) ((Math.event_unif _).trans_le ((portion_eq E).symm.trans_le h))

theorem dense_share {H I S : Type} [Fintype S] [Nonempty S] {T : H → I → Set (I × S)} {r π} (u : ¬ Dense T r π) (h i) :
    mean (unif S) (fun f => ind (π h (i, f) ∈ T h i)) ≤ .ofReal r := share_le _ fun t => u ⟨h, i, by convert t⟩

variable {b : Bool} {A : Split P RX} {e : Blk ≃ Ctr × RestB} {a : Blk → Perm Blk} {π : Dg → Perm (Ctr × RestB)} {n : ℝ}
theorem up_aes (g : Table (V₂ RX P)) (k) (b : Bool) (x) : up e a π g (.inl (.inr (.inr (k, b, x)))) = Core.both (aes e π g k) (b, x) := by
  cases b
  · exact (cph_back e π (fun u => g (.inr u)) k x).symm
  · rfl
theorem res_congr (ok : A.Ok) {g g' : Table (V₂ RX P)} {x} (hx : ∀ x, g' (.inl (.inr x)) = g (.inl (.inr x)))
    (hk : ∀ k ∈ used (res A e a π g x).2, aes e π g' k = aes e π g k) : res A e a π g' x = res A e a π g x :=
  seen_logged fun z hz => by
    rcases z with (z | z | ⟨k, b, y⟩) | z
    · exact absurd (List.countP_eq_zero.1 (Nat.le_zero.1 (logged_count (ok.apart _) _)) _ hz) (by simp)
    · rfl
    · rw [up_aes, up_aes, hk k (List.mem_filterMap.2 ⟨_, hz, rfl⟩)]
    · exact hx z
theorem Ctx.outside (x : Ctx P) {U h} (l : ¬ x.L₃ U b h) : x.σ ≠ h ∧ x.h₁ ≠ h ∧ (b = false → x.h₂ ≠ h) ∧ h ∉ U := by
  cases b <;> simp only [Ctx.L₃, Ctx.keysB, List.mem_cons, not_or] at l
  exacts [⟨Ne.symm l.1, Ne.symm l.2.1, fun _ => Ne.symm l.2.2.1, l.2.2.2⟩, ⟨Ne.symm l.1, Ne.symm l.2.1, nofun, l.2.2⟩]
theorem Ctx.last_congr (x : Ctx P) {c c' : Dg → Perm Blk} {s v} (h₀ : c x.σ = c' x.σ) (h₁ : c x.h₁ = c' x.h₁)
    (h₂ : b = false → c x.h₂ = c' x.h₂) (l : x.L₄ a c' s b v) : x.L₄ a c s b v := by
  cases b <;> unfold Ctx.L₄ Ctx.passed Ctx.all counterMode at l ⊢ <;> rw [h₀, h₁]
  · rw [h₂ rfl]; exact l
  · exact l
theorem Ctx.last_share (x : Ctx P) (c s) : portion (x.L₄ a c s b) ≤ (max 2 (P.dm + 1) : ℕ) / card P.G.Chal := by
  cases b <;> exact last_le (S := P.S) (x.passed a c s) ..
theorem err_ge : 1 / 2 ^ 128 ≤ err P n :=
  le_trans (le_max_of_le_right (le_max_left ..)) (le_mul_of_one_le_left (le_max_of_le_right (le_max_of_le_left (by positivity))) (by norm_num))

variable [∀ x, Fintype (RX x)] (ρ : (x : X) → PMF (RX x))
theorem single (g : Table (V₂ RX P)) (z : Pt P) (hz : cellB (X := X) (.inl (.inl z)) = .inl (.inl z)) (φ : Table (V₂ RX P) → ℝ≥0∞) :
    mean (tables fun u : (links b A e a π n).Cell (.inl (.inl z)) => lawF (H := Dg) (I := Ctr) (R := RestB) (law₁ P ρ) u.1)
      (fun w => φ ((links b A e a π n).put g _ w)) = mean (unif z.Ans) fun v => φ (update g (.inl (.inl z)) v) := by
  refine Eq.trans ?_ ((congrArg (mean · _) (tables_eval (fun u : (links b A e a π n).Cell (.inl (.inl z)) =>
    lawF (H := Dg) (I := Ctr) (R := RestB) (law₁ P ρ) u.1) ⟨_, hz⟩)).symm.trans (Common.mean_map ..)).symm
  refine congrArg _ (funext fun w => congrArg φ (funext fun u => ?_))
  by_cases h : u = .inl (.inl z)
  · subst h; rw [update_self]; exact dif_pos hz
  · rw [update_of_ne h]; exact dif_neg fun c => (cell_eq c).elim h fun ⟨_, _, _, e⟩ => nomatch e
omit [∀ x, Fintype (RX x)] in
theorem hash_keeps (ok : A.Ok) (g : Table (V₂ RX P)) (z : Pt P) (v x) :
    aes e π (update g (.inl (.inl z)) v) = aes e π g ∧ res A e a π (update g (.inl (.inl z)) v) x = res A e a π g x := by
  have h : aes e π (update g (.inl (.inl z)) v) = aes e π g :=
    congrArg (cph e π) (funext fun u => update_of_ne (by simp) ..)
  exact ⟨h, res_congr ok (fun _ => update_of_ne (by simp) ..) fun _ _ => congrFun h _⟩
/-- The blocks that pass the proof of work. -/
def passing (P : Params) (e : Blk ≃ Ctr × RestB) (_ : Dg) (_ : Ctr) : Set (Ctr × RestB) := {y | low (e.symm y) < P.thr}
attribute [local irreducible] low num in
theorem luck_rare (pair : PairShare) (ok : A.Ok) (he : ∀ i : Ctr, e (num i) = (i, 0))
    (hπ : ¬ Dense (passing P e) ((1 + 1 / 2 ^ 20) * (P.thr / 2 ^ 64)) π) (g x k) :
    mean (tables fun z : (links b A e a π n).Cell k => lawF (H := Dg) (I := Ctr) (R := RestB) (law₁ P ρ) z.1)
      (fun w => ind (Luck b A e a π n ((links b A e a π n).put g k w) x k)) ≤ .ofReal (err P n) := by
  have none {α : Type} (p : PMF α) : mean p (fun _ => ind False) ≤ .ofReal (err P n) :=
    (mean_le _ fun _ _ => (ind_neg id).le).trans zero_le
  have keys : mean (unif Dg) (fun v => ind (x.L₃ (used (res A e a π g x).2) b v)) ≤ .ofReal (err P n) := by
    refine portion_mean (α := Dg) inferInstance (le_trans ?_ err_ge)
    rw [portion_eq]
    have l := (used_le (res A e a π g x).2).trans ((logged_count (ok.calls _) _).trans ok.few)
    refine (frac_le_ncard (n := 2 ^ 128) ?_).trans (by simp only [card_fun, ZMod.card, card_fin]; norm_num)
    have : {v | x.L₃ (used (res A e a π g x).2) b v} = ↑(x.keysB (used (res A e a π g x).2) b).toFinset := by
      ext; simp [Ctx.L₃]
    rw [this, Set.ncard_coe_finset]
    have := (x.keysB (used (res A e a π g x).2) b).toFinset_card_le
    have k : (x.keysB (used (res A e a π g x).2) b).length ≤ (used (res A e a π g x).2).length + 3 := by cases b <;> simp [Ctx.keysB]
    exact_mod_cast this.trans (by omega)
  rcases k with (z | z) | ⟨h, i⟩
  · cases z <;> try exact none _
    all_goals
      rw [single ρ g _ rfl fun g => ind (Luck b A e a π n g x _)]
      simp only [Luck, fun z v => (hash_keeps (a := a) (e := e) (π := π) ok g z v x).1, hash_keeps ok, update_self, head]
    · by_cases G : GoodB P a n (aes e π g)
      · refine (mean_mono _ fun v _ => ind_mono fun u => ?_).trans (expandShare _ _ _ _ _ _ G.1
          (⟨P.quad (res A e a π g x).1, _, rfl⟩, fun u => aes e π g x.σ (num (addrB u)), x.f))
        simp only [lines, Set.mem_ofPred_eq]
        simp only [Ctx.L₁, Ctx.all] at u
        exact ⟨u.2.1, _, rfl, u.2.2⟩
      · simpa only [G, false_and] using none _
    · cases b
      swap
      · exact keys
      simp only [Bool.false_eq_true, if_false]
      by_cases G : GoodB P a n (aes e π g)
      · refine (mean_mono _ fun v _ => ind_mono fun u => ?_).trans (expandShare _ _ _ _ _ _ G.2 fun k =>
          P.R.high (res A e a π g x).1 () [((), ())] k (slope (x.passed a (aes e π g) (res A e a π g x).1)))
        simp only [dots, Set.mem_ofPred_eq]
        simp only [Ctx.L₂, Rel.LuckyChi, Rel.batch] at u
        exact ⟨fun z => u.2.1.elim fun k hk => hk (congrFun z k), u.2.2⟩
      · simpa only [G, false_and] using none _
    · exact (mean_mono _ fun v _ => ind_mono And.right).trans keys
  · exact none _
  · let F (u : Dg × Ctr) : RestB := g (.inr u)
    let u : (links b A e a π n).Cell (.inr (h, i)) := ⟨.inr (h, i), rfl⟩
    let d : (links b A e a π n).Cell (.inr (h, i)) := ⟨.inl (.inl (.delta h i)), rfl⟩
    have t0 : (0 : ℝ) ≤ P.thr / 2 ^ 64 := by positivity
    let S₁ : Set RestB := {f | π h (i, f) ∈ passing P e h i}
    let S₂ : Set P.G.Chal := {v | x.L₄ a (aes e π g) (res A e a π g x).1 b v}
    have key (w) (l : Luck b A e a π n ((links b A e a π n).put g (.inr (h, i)) w) x (.inr (h, i))) : w u ∈ S₁ ∧ w d ∈ S₂ := by
      simp only [Luck] at l
      obtain ⟨l₁, l₂, l₃⟩ := l
      set g' := (links b A e a π n).put g _ w
      have eF : (fun y => g' (.inr y)) = update F (h, i) (w u) := funext fun y => by
        by_cases c : y = (h, i)
        · subst c; rw [update_self]; exact dif_pos rfl
        · rw [update_of_ne c]; exact dif_neg fun t => c (Sum.inr_injective t)
      have off (k) (hk : k ≠ h) : aes e π g k = aes e π g' k := by
        simp only [aes, cph, shifted]
        congr 3; funext j
        exact congrArg _ ((congrFun eF (k, j)).trans (update_of_ne (fun t => hk (congrArg Prod.fst t)) ..)).symm
      have out : x.σ ≠ h ∧ x.h₁ ≠ h ∧ (b = false → x.h₂ ≠ h) ∧ h ∉ used (res A e a π g' x).2 := by
        exact x.outside l₁
      have er : res A e a π g x = res A e a π g' x :=
        res_congr ok (fun y => Eq.symm (dif_neg fun t => by cases t)) fun k hk => off k fun t => out.2.2.2 (t ▸ hk)
      refine ⟨?_, ?_⟩
      · change low (e.symm (π h ((e (num i)).1, (e (num i)).2 + (fun y => g' (.inr y)) (h, (e (num i)).1)))) < _ at l₂
        rwa [he, eF, update_self, zero_add] at l₂
      · rw [show g' (.inl (.inl (.delta h i))) = w d from dif_pos rfl] at l₃
        rw [← er] at l₃
        exact x.last_congr (off _ out.1) (off _ out.2.1) (fun e => off _ (out.2.2.1 e)) l₃
    have m₁ : mean (unif RestB) (fun f => ind (f ∈ S₁)) ≤ .ofReal ((1 + 1 / 2 ^ 20) * (P.thr / 2 ^ 64)) :=
      by simp only [S₁, Set.mem_ofPred_eq]; exact dense_share hπ h i
    have m₂ : mean (unif (Pt.delta h i : Pt P).Ans) (fun f => ind (f ∈ S₂)) ≤ .ofReal (max 2 (P.dm + 1) / card P.G.Chal) :=
      portion_mean (α := P.G.Chal) _ (x.last_share ..)
    have m := pair _ _ (fun z : (links b A e a π n).Cell (.inr (h, i)) => lawF (H := Dg) (I := Ctr) (R := RestB) (law₁ P ρ) z.1)
      u d S₁ (fun _ => S₂) _ _ (fun t => nomatch congrArg Subtype.val t) (by positivity) m₁ fun _ => m₂
    refine (mean_mono _ fun w _ => ind_mono (key w)).trans (m.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [mul_assoc, mul_comm (P.thr / 2 ^ 64 : ℝ), Nat.cast_max, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    exact mul_le_mul (by norm_num) (le_max_of_le_right (le_max_right ..)) (by positivity) (by norm_num)
end Vrf.Vole.Cipher
