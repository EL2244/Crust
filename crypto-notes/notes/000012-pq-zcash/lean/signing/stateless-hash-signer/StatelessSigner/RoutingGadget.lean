import StatelessSigner.WordVerifier
/-! The routing gadget (64 chains) and the extraction step of one layer. Any value type, any function F. -/
set_option maxRecDepth 4000
open Finset
namespace RoutingGadget
variable {X : Type} (F : ℕ → ℕ → X → X)
/-- n verifier steps on chain i, with step numbers n-1, .., 0 -/
def chain (i : ℕ) : ℕ → X → X
  | 0, x => x
  | n+1, x => chain i n (F i n x)

theorem route (d : ℕ) (a c p : ℕ → ℕ) (v E : ℕ → X)
    (ha : ∀ i, a i ≤ 3)
    (cov : ∀ i < 64, ∀ k < a i, Odd (((range d).filter (fun j => c j = i ∧ p j = k)).card))
    (sum : ∑ i ∈ range 64, a i = d)
    (rng : ∀ j < d, c j < 64)
    (nxt : ∀ j < d, 0 < p j → j + 1 < d ∧ c (j+1) = c j ∧ v (j+1) = F (c j) (p j) (v j))
    (ord : ∀ j < d, p j = 1 → p (j+1) ≠ 2)
    (fin : ∀ j < d, p j = 0 → F (c j) 0 (v j) = E (c j)) :
    ∀ i < 64, a i = 0 ∨ ∃ j < d, c j = i ∧ p j + 1 = a i ∧ chain F i (a i) (v j) = E i := by
  classical
  let T : Finset (Σ _ : ℕ, ℕ) := (range 64).sigma (fun i => range (a i))
  let g : ℕ → (Σ _ : ℕ, ℕ) := fun j => ⟨c j, p j⟩
  have hit : ∀ i < 64, ∀ k < a i, ∃ j < d, c j = i ∧ p j = k := by
    intro i hi k hk
    obtain ⟨j, hj⟩ := card_pos.mp (cov i hi k hk).pos
    simp only [mem_filter, mem_range] at hj
    exact ⟨j, hj.1, hj.2⟩
  have hT : T.card = d := by simp [T, sum]
  have sub : T ⊆ (range d).image g := by
    rintro ⟨i, k⟩ h
    simp only [T, mem_sigma, mem_range] at h
    obtain ⟨j, hj, h1, h2⟩ := hit i h.1 k h.2
    exact mem_image.mpr ⟨j, mem_range.mpr hj, by simp [g, h1, h2]⟩
  have le : ((range d).image g).card ≤ d := by simpa using card_image_le (s := range d) (f := g)
  have eq : T = (range d).image g := eq_of_subset_of_card_le sub (by omega)
  have inj : Set.InjOn g (range d : Set ℕ) := injOn_of_card_image_eq (by rw [← eq, hT, card_range])
  have uniq : ∀ j < d, ∀ l < d, c j = c l → p j = p l → j = l := fun j hj l hl h1 h2 =>
    inj (by simpa using hj) (by simpa using hl) (by simp [g, h1, h2])
  have lt : ∀ j < d, p j < a (c j) := by
    intro j hj
    have : g j ∈ T := by rw [eq]; exact mem_image_of_mem g (mem_range.mpr hj)
    simp only [T, g, mem_sigma, mem_range] at this
    exact this.2
  have one : ∀ j < d, p j = 1 → p (j+1) = 0 := by
    intro j hj h
    obtain ⟨h1, h2, _⟩ := nxt j hj (by omega)
    have := lt _ h1; have := ha (c (j+1)); have := ord j hj h
    by_contra hn
    have := uniq (j+1) h1 j hj h2 (by omega); omega
  have two : ∀ j < d, p j = 2 → p (j+1) = 1 := by
    intro j hj h
    obtain ⟨h1, h2, _⟩ := nxt j hj (by omega)
    have := lt _ h1; have := ha (c (j+1)); have := lt j hj; have := rng j hj
    obtain ⟨l, hl, e1, e2⟩ := hit (c j) (by omega) 1 (by omega)
    obtain ⟨k1, k2, _⟩ := nxt l hl (by omega)
    have := one l hl e2
    by_contra hn
    by_cases z : p (j+1) = 0
    · have := uniq (j+1) h1 (l+1) k1 (by omega) (by omega)
      have : j = l := by omega
      subst this; omega
    · have := uniq (j+1) h1 j hj h2 (by omega); omega
  have run : ∀ n ≤ 2, ∀ j < d, p j = n → chain F (c j) (n+1) (v j) = E (c j) := by
    intro n
    induction n with
    | zero => intro _ j hj h; simpa [chain] using fin j hj h
    | succ n ih =>
      intro hn j hj h
      obtain ⟨h1, h2, h3⟩ := nxt j hj (by omega)
      have hp : p (j+1) = n := by
        rcases (by omega : n = 0 ∨ n = 1) with e | e
        · rw [e]; exact one j hj (by omega)
        · rw [e]; exact two j hj (by omega)
      have := ih (by omega) (j+1) h1 hp
      rw [h2, h3, h] at this
      exact this
  intro i hi
  · rcases h : a i with _ | n
    · exact .inl rfl
    · obtain ⟨j, hj, e1, e2⟩ := hit i (by omega) n (by omega)
      have := ha i
      exact .inr ⟨j, hj, e1, by omega, e1 ▸ run n (by omega) j hj e2⟩


end RoutingGadget
namespace HashSigs.WordVerifier
open TowerField Leaf ChainSigSet
/-- Rows of the gadget: input, tag word, selector, position. -/
structure Rows where
  inp : ℕ → L K
  tag : ℕ → K
  sel : ℕ → ℕ
  pos : ℕ → ℕ
def xorAt (R : Rows) (n p : ℕ) : K := (List.range n).foldl (fun s j => if R.pos j = p then s ^^^ R.tag j else s) 0
/-- f p t x: the row's call at position p with tag t. -/
structure Rows.Ok (R : Rows) (f : ℕ → K → L K → L K) (y : L K) (E : ℕ → L K) : Prop where
  sel : ∀ j < 71, R.sel j ≤ 15 ∧ (R.sel j = 15 ↔ 0 < R.pos j)
  last : R.pos 70 = 0
  ord : ∀ j < 70, R.pos j = 1 → R.pos (j + 1) ≠ 2
  link : ∀ j < 71, (f (R.pos j) (R.tag j) (R.inp j), R.tag j) = if R.sel j = 15 then (R.inp (j + 1), R.tag (j + 1))
    else (E (base 71 j + R.sel j), .twoPow 64 (base 71 j + R.sel j))
  x0 : xorAt R 71 0 = y.1 ||| y.2
  x1 : xorAt R 71 1 = y.2
  x2 : xorAt R 71 2 = y.1 &&& y.2
  sum : par.inD y
theorem xor_odd (R : Rows) (c : ℕ → ℕ) (p i) (n) (h : ∀ j < n, c j < 64 ∧ R.tag j = .twoPow 64 (c j)) :
    (xorAt R n p).getLsbD i = decide (Odd ((range n).filter fun j => c j = i ∧ R.pos j = p).card) := by
  induction n with
  | zero => simp [xorAt]
  | succ n ih =>
    have ih := ih fun j hj => h j (by omega)
    obtain ⟨a, b⟩ := h n (by omega)
    unfold xorAt at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, range_add_one, filter_insert]
    by_cases g : R.pos n = p
    · rw [if_pos g, BitVec.getLsbD_xor, ih, b, BitVec.getLsbD_twoPow]
      by_cases k : c n = i
      · rw [if_pos ⟨k, g⟩, card_insert_of_notMem (by simp)]
        simp [k ▸ a, k, Nat.odd_add_one, ← Nat.not_odd_iff_even]
      · rw [if_neg fun z => k z.1]; simp [k]
    · rw [if_neg g, if_neg fun z => g z.2, ih]
theorem gadget {R : Rows} {f y E} (h : R.Ok f y E) :
    ∃ xs : ℕ → L K, ∀ i < 64, RoutingGadget.chain (fun i p => f p (.twoPow 64 i)) i (ChainSigSet.digit y i) (xs i) = E i := by
  have bs : ∀ j, base 71 j ≤ 49 := fun j => Nat.min_le_right _ _
  have tp : ∀ {a b}, a < 64 → BitVec.twoPow 64 a = .twoPow 64 b → a = b := fun {a b} k e => by
    have := congrArg (·.getLsbD a) e
    simp only [BitVec.getLsbD_twoPow, k, decide_true, Bool.and_self] at this
    exact (of_decide_eq_true (Bool.and_eq_true_iff.1 this.symm).2).symm
  have lt : ∀ j < 71, 0 < R.pos j → j + 1 < 71 := fun j a b => by
    by_contra k; rw [show j = 70 by omega, h.last] at b; omega
  have ex : ∀ n j, j + n = 70 → ∃ c, c < 64 ∧ R.tag j = .twoPow 64 c := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j e
      have l := congrArg Prod.snd (h.link j (by omega))
      have s := h.sel j (by omega)
      split_ifs at l with k
      · have := lt j (by omega) (s.2.1 k)
        rw [show R.tag j = _ from l]; exact ih (n - 1) (by omega) _ (by omega)
      · exact ⟨_, by have := bs j; omega, l⟩
  have ex' : ∀ j, ∃ c, j < 71 → c < 64 ∧ R.tag j = .twoPow 64 c := fun j => by
    by_cases k : j < 71
    · exact (ex (70 - j) j (by omega)).imp fun _ a _ => a
    · exact ⟨0, fun a => absurd a k⟩
  choose c hc using ex'
  let p := fun j => if j < 71 then R.pos j else 0
  have pe : ∀ j < 71, p j = R.pos j := fun j a => if_pos a
  have r := RoutingGadget.route (fun i p => f p (.twoPow 64 i)) 71 (ChainSigSet.digit y) c p R.inp E (digit3 y) (fun i hi k hk => ?_)
    h.sum (fun j a => (hc j a).1) (fun j a b => ?_) (fun j a b => ?_) (fun j a b => ?_)
  · have : ∀ i, ∃ x, i < 64 → RoutingGadget.chain (fun i p => f p (.twoPow 64 i)) i (ChainSigSet.digit y i) x = E i := fun i => by
      by_cases k : i < 64
      · rcases r i k with z | ⟨j, _, _, _, z⟩
        · exact ⟨E i, fun _ => by rw [z]; rfl⟩
        · exact ⟨_, fun _ => z⟩
      · exact ⟨E i, fun a => absurd a k⟩
    exact Classical.axiomOfChoice this
  · rw [filter_congr (q := fun j => c j = i ∧ R.pos j = k) fun j a => by rw [pe j (mem_range.1 a)]]
    apply of_decide_eq_true
    rw [← xor_odd R c k i 71 hc]
    have := digit3 y i
    unfold ChainSigSet.digit at hk
    rcases (by unfold ChainSigSet.digit at this; omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      simp only [h.x0, h.x1, h.x2, BitVec.getLsbD_or, BitVec.getLsbD_and] <;> revert hk <;>
      cases y.1.getLsbD i <;> cases y.2.getLsbD i <;> decide
  · rw [pe j a] at b ⊢
    have l := h.link j a
    rw [if_pos ((h.sel j a).2.2 b), Prod.mk.injEq, (hc j a).2, (hc _ (lt j a b)).2] at l
    exact ⟨lt j a b, (tp (hc j a).1 l.2).symm, l.1.symm⟩
  · rw [pe j a] at b
    have := lt j a (by omega)
    rw [pe _ this]; exact h.ord j (by omega) b
  · rw [pe j a] at b
    have l := h.link j a
    rw [if_neg fun z => by have := (h.sel j a).2.1 z; omega, Prod.mk.injEq, (hc j a).2, b] at l
    rw [l.1, ← tp (hc j a).1 l.2]
/-- The constraints have a solution, with positions 0, 1 and 2 in use. -/
theorem gadget_sat : Rows.Ok ⟨fun _ => (0, 0), fun j => .twoPow 64 ([0,1,2,3,4,4,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,22,23,24,25,26,27,28,29,30,31,31,32,33,34,35,36,37,38,39,40,40,41,42,43,44,45,46,47,48,49,49,50,51,52,53,54,55,56,57,58,58,59,60,61,62,63].getD j 0),
    fun j => [0,1,2,3,15,15,4,5,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7,7,15,7,7,7,7,7,7,7,7,7,15,6,7,7,7,7,7,7,7,7,15,6,7,7,7,7,7,7,7,7,15,6,7,7,7,7,7,7,7,8,15,9,10,11,12,13,14].getD j 0,
    fun j => [0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0].getD j 0⟩
    (fun _ _ x => x) (18157949645941112831#64, 288794427768438800#64) fun _ => (0, 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, show ∑ i ∈ range 64, ChainSigSet.digit _ i = 71 by decide +kernel⟩
/-- The gadget: a solution gives values from which Vf computes the ends of key (l, α). -/
theorem gadget_vf {c k h} (hh : IsH c k h) {l α} (h1 : l < 12) (h2 : α < 2 ^ par.cum (l + 1)) {R : Rows} {y E}
    (o : R.Ok (fun p t x => th (kL c) k [n64 α, aw 1 l p, x.1, x.2, t]) y E) :
    par.inD y ∧ ∃ xs : ℕ → L K, ∀ i < 64, par.walk h l α i (par.digit y i) (xs i) = E i := by
  refine ⟨o.sum, (gadget o).imp fun xs g i hi => Eq.trans ?_ (g i hi)⟩
  have : ∀ n ≤ 3, ∀ z, par.walk h l α i n z =
      RoutingGadget.chain (fun i p x => th (kL c) k [n64 α, aw 1 l p, x.1, x.2, .twoPow 64 i]) i n z := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih => intro a z; rw [Par.walk, ih (by omega), hh (.chain l α i n) _ ⟨h1, h2, hi, a⟩]; rfl
  exact this _ (digit3 _ _) _
end HashSigs.WordVerifier
