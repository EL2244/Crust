import Join.ProtocolRows
import LayoutProtocol.DrawFactor
/-! The specified coin: a swap list on the strata, one word X_i and one word T_i for draw number i.
Words give points for the l drawn strata only, so Near holds for the draw filled with unread uniform points; Cov carries over. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof.Draw
open ClaimLayer ClaimLayer.LayerProofs

theorem Pr_all {ι A : Type} [Fintype ι] [Fintype A] {i : Fintype (ι → A)} (E : ι → A → Prop) (g : ι → ℝ)
    (h : ∀ j, Pr (E j) ≤ g j) : @Pr _ i (fun x => ∀ j, E j (x j)) ≤ ∏ j, g j := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim _ _
  exact (Pr_pi (A := fun _ => A) E).trans_le (prod_le_prod₀ (fun _ _ => Pr_nonneg _) fun j _ => h j)
variable {S N l : ℕ} [NeZero S] [NeZero N] (red : ℕ → ℕ → ℕ)
/-- The list a after i swaps; step i swaps the places i and i + red (S - i) X_i. -/
def arr (X : ℕ → Fin N) : ℕ → Equiv.Perm (Fin S)
  | 0 => 1
  | i + 1 => arr X i * Equiv.swap (Fin.ofNat S i) (Fin.ofNat S (i + red (S - i) (X i)))
/-- a_i after step i. -/
def pick (X : ℕ → Fin N) (i : ℕ) : Fin S := arr red X (i + 1) (Fin.ofNat S i)
def picks (X : ℕ → Fin N) : ℕ → List (Fin S)
  | 0 => []
  | i + 1 => pick red X i :: picks X i
/-- The list as a function of the strata drawn so far. -/
def perm : List (Fin S) → Equiv.Perm (Fin S)
  | [] => 1
  | s :: h => perm h * Equiv.swap (Fin.ofNat S h.length) ((perm h)⁻¹ s)
def en (h : List (Fin S)) (i : ℕ) : Fin S := perm h (Fin.ofNat S (h.length + i))
def step (h : List (Fin S)) (w : Fin N) : Fin S := en h (red (Fintype.card (Fin S) - h.length) w)
theorem val_of {i : ℕ} (h : i < S) : (Fin.ofNat S i : ℕ) = i := Nat.mod_eq_of_lt h
theorem perm_lt : ∀ h : List (Fin S), h.Nodup → ∀ t ∈ h, (((perm h)⁻¹ t : Fin S) : ℕ) < h.length
  | [], _, _, m => by simp at m
  | s :: h, nd, t, m => by
    have le : h.length < S := by simpa using nd.length_le_card
    rw [perm, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply, List.length_cons]
    rcases List.mem_cons.1 m with rfl | m
    · rw [Equiv.swap_apply_right, val_of le]; omega
    · have i := perm_lt h (List.nodup_cons.1 nd).2 t m
      rw [Equiv.swap_apply_of_ne_of_ne (fun e => by rw [e, val_of le] at i; omega)
        fun e => (List.nodup_cons.1 nd).1 ((show t = s from (perm h)⁻¹.injective e) ▸ m)]
      omega
theorem lists : Lists (en (S := S)) := fun h nd => by
  rw [Fintype.card_fin]
  refine ⟨fun i hi j hj e => ?_, fun i hi m => ?_⟩
  · have hi : i < S - h.length := hi
    have hj : j < S - h.length := hj
    have := congrArg Fin.val ((perm h).injective e)
    rw [val_of (by omega), val_of (by omega)] at this
    omega
  · have := perm_lt h nd _ m
    rw [en, Equiv.Perm.coe_inv, Equiv.symm_apply_apply, val_of (by omega)] at this
    omega
theorem picks_eq (X : ℕ → Fin N) : ∀ i, perm (picks (S := S) red X i) = arr red X i ∧ (picks (S := S) red X i).length = i ∧
    picks (S := S) red X i = chosen (step red) i fun k => X (i - 1 - k)
  | 0 => ⟨rfl, rfl, rfl⟩
  | i + 1 => by
    obtain ⟨a, b, c⟩ := picks_eq X i
    have p : pick red X i = arr red X i (Fin.ofNat S (i + red (S - i) (X i))) := by
      rw [pick, arr, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have t : Fin.tail (fun k : Fin (i + 1) => X (i + 1 - 1 - k)) = fun k : Fin i => X (i - 1 - k) :=
      funext fun k => congrArg X (by rw [Fin.val_succ]; omega)
    refine ⟨?_, by rw [picks, List.length_cons, b], ?_⟩
    · rw [picks, perm, a, b, p, Equiv.Perm.coe_inv, Equiv.symm_apply_apply, arr]
    · rw [chosen, t, ← c, picks, step, en, a, b, p, Fintype.card_fin]; rfl
theorem mem_picks (X : ℕ → Fin N) (s : Fin S) : ∀ i, s ∈ picks red X i ↔ ∃ j < i, pick red X j = s
  | 0 => by simp [picks]
  | i + 1 => by
    rw [picks, List.mem_cons, mem_picks X s i, Nat.exists_lt_succ_right, or_comm, eq_comm]
/-- The two rules: X (S - i) / N (specified with N = 2^32, a shift) and X mod (S - i). -/
def Rule (S N : ℕ) [NeZero S] (red : ℕ → ℕ → ℕ) : Prop := Picks (step (S := S) (N := N) red) (1 + Fintype.card (Fin S) / N)
theorem shift : Rule S N fun m w => w * m / N := picks_shift lists (NeZero.pos N)

/-- The stratum of draw number i. -/
def str (X : Fin l → Fin N) (i : Fin l) : Fin S := pick red (fun j => if h : j < l then X ⟨j, h⟩ else 0) i
theorem image_str (X : Fin l → Fin N) : univ.image (str (S := S) red X) = (chosen (step red) l fun k => X k.rev).toFinset := by
  have e := (picks_eq (S := S) red (fun j => if h : j < l then X ⟨j, h⟩ else 0) l).2.2
  rw [show (fun k : Fin l => X k.rev) = fun k : Fin l => if h : l - 1 - k < l then X ⟨l - 1 - k, h⟩ else 0 from
    funext fun k => by rw [dite_eq_left (by omega)]; exact congrArg X (Fin.ext (by rw [Fin.val_rev]; simp only; omega)), ← e]
  ext s
  simp only [mem_image, mem_univ, true_and, List.mem_toFinset, mem_picks]
  exact ⟨fun ⟨i, h⟩ => ⟨i, i.2, h⟩, fun ⟨j, h, e⟩ => ⟨⟨j, h⟩, e⟩⟩
variable {red} (hp : Rule S N red) (hl : l ≤ S) {T Pt : Type} [Fintype T] [Fintype Pt] (low : T → Pt)
include hp hl
theorem card_str (X : Fin l → Fin N) : #(univ.image (str (S := S) red X)) = l := by
  rw [image_str, List.toFinset_card_of_nodup (chosen_nodup hp l (by simpa) _), chosen_len]
theorem str_inj (X : Fin l → Fin N) : Function.Injective (str (S := S) red X) :=
  Set.injOn_univ.1 (coe_univ (α := Fin l) ▸ card_image_iff.1 ((card_str hp hl X).trans (card_fin l).symm))
/-- The coin, with points fill at the strata not drawn. -/
noncomputable def filled (z : ((Fin l → Fin N) × (Fin l → T)) × (Fin S → Pt)) : Coin7 (Fin S) Pt l :=
  (⟨univ.image (str red z.1.1), card_str hp hl _⟩, Function.extend (str red z.1.1) (fun i => low (z.1.2 i)) z.2)
/-- The specified coin. -/
noncomputable def spec (p0 : Pt) (ω : (Fin l → Fin N) × (Fin l → T)) : Coin7 (Fin S) Pt l := filled hp hl low (ω, fun _ => p0)
theorem opens_iff {B : Type} (pt : Fin S × Pt ↪ B) (z : ((Fin l → Fin N) × (Fin l → T)) × (Fin S → Pt)) (Gd : B → Prop) :
    Opens pt (filled hp hl low z) Gd ↔ ∀ i, Gd (pt (str red z.1.1 i, low (z.1.2 i))) := by
  simp only [Opens, filled, mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    (str_inj hp hl _).extend_apply]
theorem near (nl : Near low 1) {i : Fintype (Coin7 (Fin S) Pt l)} :
    @Near _ _ _ i (filled hp hl low) ((1 + S / N) ^ l) := by
  obtain rfl : i = instFintypeProd _ _ := Subsingleton.elim _ _
  intro c
  have p1 : Pr (fun X : Fin l → Fin N => univ.image (str red X) = c.1.1) ≤ (1 + S / N) ^ l / S.choose l := by
    have := chosen_pr (by positivity) hp l (by simpa) c.1.1 c.1.2
    rw [← Pr_equiv (Fin.revPerm.arrowCongr (.refl _)), Fintype.card_fin] at this
    refine (Pr_congr fun X => ?_).trans_le this
    rw [image_str]
    exact iff_of_eq (by congr; exact Subsingleton.elim _ _)
  have p2 : ∀ X : Fin l → Fin N, Pr (fun t : Fin l → T => ∀ i, low (t i) = c.2 (str red X i)) ≤ (1 / Fintype.card Pt) ^ l :=
    fun X => (Pr_all (fun i t => low t = c.2 (str red X i)) (fun _ => 1 / Fintype.card Pt) fun i => nl _).trans_eq (by simp)
  have p3 : Pr (fun f : Fin S → Pt => ∀ s, s ∉ c.1.1 → f s = c.2 s) ≤ (1 / Fintype.card Pt) ^ (S - l) := by
    refine (Pr_all (fun s p => s ∉ c.1.1 → p = c.2 s) (fun s => if s ∈ c.1.1ᶜ then 1 / Fintype.card Pt else 1)
      fun s => ?_).trans_eq ?_
    · split_ifs with h
      · exact (Pr_mono fun p e => e (mem_compl.1 h)).trans (near_id (c.2 s))
      · exact Pr_le_one _
    · rw [prod_ite_mem, univ_inter, prod_const, card_compl, c.1.2, Fintype.card_fin]
  refine (Pr_and (A := fun ω : (Fin l → Fin N) × (Fin l → T) => univ.image (str red ω.1) = c.1.1 ∧
    ∀ i, low (ω.2 i) = c.2 (str red ω.1 i)) (by positivity) (fun ω f e => ?_) fun ω _ => (Pr_mono fun f e s hs => ?_).trans p3).trans ?_
  · subst e
    exact ⟨rfl, fun i => ((str_inj hp hl ω.1).extend_apply (fun i => low (ω.2 i)) f i).symm⟩
  · subst e
    exact (Function.extend_apply' (fun i => low (ω.2 i)) f s fun ⟨i, e⟩ => hs (mem_image.2 ⟨i, mem_univ i, e⟩)).symm
  refine (mul_le_mul_of_nonneg_right ((Pr_and (by positivity) (fun _ _ e => e.1) fun X _ =>
    (Pr_mono fun _ e => e.2).trans (p2 X)).trans (mul_le_mul_of_nonneg_right p1 (by positivity))) (by positivity)).trans_eq ?_
  rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hl, Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fun,
    Fintype.card_fin, one_div, inv_pow, Nat.cast_mul, Nat.cast_pow, ← div_div, div_eq_mul_inv _ (_ ^ S)]
/-- The unread points change nothing. -/
theorem cov_spec {B : Type} {pt : Fin S × Pt ↪ B} {A : ℕ} {ε : ℝ} (p0 : Pt) (h : Cov pt (filled hp hl low) A ε) :
    Cov pt (spec hp hl low p0) A ε := fun Gd hG => by
  refine le_trans (le_of_eq (Eq.symm ?_)) (h Gd hG)
  have : Nonempty Pt := ⟨p0⟩
  rw [← Pr_equiv (Equiv.prodComm (Fin S → Pt) _), Pr_prod]
  simp only [spec, opens_iff, Equiv.prodComm_apply, Prod.swap]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_pos.ne')]
omit hp hl in
/-- Low bits of a word are uniform. -/
theorem near_low (a b : ℕ) [NeZero a] : Near (Fin.modNat : Fin (a * b) → Fin b) 1 := fun p => by
  rw [← Pr_equiv finProdFinEquiv]
  exact Pr_prod_le' (by positivity) fun i => (Pr_mono fun j e =>
    (congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, j))).symm.trans e).trans (near_id p)
/-- Words of 32 bits or more, at most 64 strata. -/
theorem nearStrata (nl : Near low 1) (hN : 2 ^ 32 ≤ N) (hS : S ≤ 64) (h : l ≤ 63) {i : Fintype (Coin7 (Fin S) Pt l)} :
    @Near _ _ _ i (filled hp hl low) (1 + 1 / 2 ^ 20) := by
  refine near_mono (near hp hl low nl) ?_
  have : (S : ℝ) ≤ 64 := by exact_mod_cast hS
  calc _ ≤ (1 + 64 / (2 ^ 32 : ℕ) : ℝ) ^ l := by gcongr
    _ ≤ (1 + 64 / (2 ^ 32 : ℕ) : ℝ) ^ 63 := pow_le_pow_right₀ (by norm_num) h
    _ ≤ _ := by norm_num
/-- cov for the specified coin, by the exact count. -/
theorem cov_exact {B : Type} (pt : Fin S × Pt ↪ B) (nl : Near low 1) (p0 : Pt) (A q r s : ℕ) (hS : S = r + s)
    (hA : A ≤ q * (r + s) + r + 1) : Cov pt (spec hp hl low p0) A
      ((1 + S / N) ^ l * (bal q r s l / ((r + s).choose l * (Fintype.card Pt : ℝ) ^ l))) :=
  cov_spec hp hl low p0 (cov_int pt _ (by positivity) (near hp hl low nl) A q r s ((Fintype.card_fin S).trans hS) hA)
end LoggedLedger.ApprovalProof.Draw
