import Vrf.Ring.Quantum.Proof.SoundHashed
import Vrf.Ring.Cipher.Statement.Sound
import Vrf.Select.Proof.Chernoff
import Vrf.Qrom.Played
/-! # Soundness in the suite Aes

AES-128 is an ideal primitive, in which the bound on ambiguous commitments plants. AES-256 under a key is one random point, whose answer is a permutation. -/
noncomputable section
namespace Vrf.Ring
open Classical Common Qrom Select Vrf.Vole Vrf.Vole.Count Function Fintype Vrf.Ascon Vrf.Nizk.Digests Symmetric.Keys Equiv
open Quantum (Tabled)
open scoped ENNReal
section Worlds
variable {Q₁ Q₂ Q₃ Q₄ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {R₃ : Q₃ → Type} {R₄ : Q₄ → Type}
def rot : (c : Q₁ ⊕ Q₂ ⊕ Q₃) → Prog _ (Two R₂ (Two R₁ R₃)) (Two R₁ (Two R₂ R₃) c)
  | .inl x => .ask (.inr (.inl x)) .ret | .inr (.inl x) => .ask (.inl x) .ret | .inr (.inr x) => .ask (.inr (.inr x)) .ret
theorem made_rot (A : Env Q₁ R₁) (B : Env Q₂ R₂) (C : Env Q₃ R₃) :
    Made (Core.beside A (Core.beside B C)) (Core.beside B (Core.beside A C)) rot := fun p => by
  have one (a b c) : (lawWith (Core.beside A (Core.beside B C)).answer p (a, b, c)).map Prod.fst =
      (lawWith (Core.beside B (Core.beside A C)).answer (p.via rot) (b, a, c)).map Prod.fst := by
    induction p generalizing a b c with
    | ret a => simp only [lawWith, Prog.via, PMF.pure_map]
    | draw p k ih => simp only [lawWith, Prog.via, PMF.map_bind, ih]
    | ask x k ih =>
      rcases x with x | x | x <;> simp only [lawWith, Prog.via, rot, Prog.bind, Core.beside, PMF.map_bind, PMF.bind_map, PMF.map_comp] <;>
        exact congrArg _ (funext fun r => ih ..)
  refine congrFun (congrArg DFunLike.coe (ext_mean fun φ => ?_)) True
  have two (a b c) := congrArg (mean · φ) (one a b c)
  simp only [Env.law, Core.beside, Common.mean_bind, Common.mean_map] at two ⊢
  simp only [two]
  exact mean_comm ..
def liftR (r : (x : Q₂) → Prog Q₃ R₃ (R₂ x)) : (c : Q₁ ⊕ Q₂) → Prog _ (Two R₁ R₃) (Two R₁ R₂ c)
  | .inl x => .ask (.inl x) .ret | .inr x => (Core.left (r x)).via swap
theorem Made.right {C : Env Q₂ R₂} {N : Env Q₃ R₃} {r} (h : Made C N r) (A : Env Q₁ R₁) :
    Made (Core.beside A C) (Core.beside A N) (liftR r) :=
  ((made_swap A C).trans ((h.left A).trans (made_swap N A))).of_eq fun | .inl _ => rfl | .inr _ => bind_ret _
/-- An ideal cipher is a random oracle whose answers are permutations. -/
theorem made_cipher (K B : Type) [Fintype K] [Fintype B] : Made (Core.idealCipher K B) (.random fun _ : K => unif (Perm B))
    fun x => .ask x.1 fun π => .ret (Core.both π x.2) := fun p => by
  obtain ⟨τ, a, -, b, -⟩ := luckyAnswers.2.2.2 K (fun _ => Perm B) fun _ => unif (Perm B)
  obtain rfl : τ = unif _ := PMF.ext fun g => by rw [a]; simp [ENNReal.inv_pow]
  rw [b, Core.idealCipher, Core.Proof.law_table, Core.Proof.law_table]
  exact congrArg (fun f => PMF.bind _ f True) (funext fun π => (Math.fixed_via π _ _ (fun _ => rfl) p).symm)
theorem val_all' {ι β : Type} {_ : Fintype ι} (g : Table R₁) (f : ι → Prog Q₁ R₁ β) : val g (Vole.all f) = fun i => val g (f i) := val_all g f
theorem brief_all' {ι β : Type} {i : Fintype ι} [j : Fintype ι] {f : ι → Prog Q₁ R₁ β} (h : ∀ i, Brief (f i) 1) {n} (l : @card ι j ≤ n) :
    Brief (@Vole.all _ _ _ _ i f) n := (@Brief.all _ _ _ _ _ i _ h).mono (by rw [mul_one]; convert l)
theorem via_self {α : Type} (p : Prog Q₁ R₁ α) : p.via (fun z => .ask z .ret) = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext ih)
end Worlds
theorem perm_share {ι B α : Type} [Fintype ι] [Fintype B] [Nonempty B] [Fintype α] {x : ι → B} (hx : Injective x) (hB : card B = 2 ^ 128)
    (hι : card ι ≤ 2 ^ 63) (e : (ι → B) ≃ α) (E : α → Prop) :
    mean (unif (Perm B)) (fun π => ind (E (e fun i => π (x i)))) ≤ .ofReal (3 / 2 * portion E) := by
  refine (perm_set hx {y | E (e y)}).trans ?_
  have d := desc_ge (card B) (card ι) card_pos
  have N0 : (0 : ℝ) < (card B : ℝ) ^ card ι := by have := card_pos (α := B); positivity
  have l : (2 / 3 : ℝ) ≤ 1 - (card ι : ℝ) ^ 2 / (2 * card B) := by
    have : (card ι : ℝ) ≤ 2 ^ 63 := by exact_mod_cast hι
    have : (card ι : ℝ) ^ 2 / (2 * card B) ≤ (2 ^ 63) ^ 2 / (2 * 2 ^ 128) := by rw [hB, Nat.cast_pow, Nat.cast_ofNat]; gcongr
    norm_num at this ⊢; linarith
  have F : (card B : ℝ) ^ card ι * (2 / 3) ≤ (card B).descFactorial (card ι) := (mul_le_mul_of_nonneg_left l N0.le).trans d
  have c : ((Finset.univ.filter fun y : ι → B => y ∈ {y | E (e y)} ∧ Injective y).card : ℝ) ≤ Nat.card {a // E a} := by
    rw [← Nat.card_congr (e.subtypeEquiv (p := fun y => E (e y)) fun _ => .rfl), Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact_mod_cast Finset.card_le_card fun y => by simp +contextual
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Nat.descFactorial _ _), ← ENNReal.ofReal_inv_of_pos (by linarith),
    ← ENNReal.ofReal_mul (by positivity), portion, ← card_congr e, card_fun]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
  push_cast
  calc _ ≤ _ := c
    _ = 3 / 2 * (Nat.card {a // E a} / (card B : ℝ) ^ card ι) * ((card B : ℝ) ^ card ι * (2 / 3)) := by field_simp
    _ ≤ _ := by gcongr

namespace Setup
variable {S : Setup} {ℓ : S.Lanes} {X M : Type} (u : S.Outputs ℓ X M) (a : S.Aes X M) {G : Type} {RG : G → Type}
variable (S) in
def span : ℕ := 5 * card (Wire S.c) + card (Check S.c) + 40
theorem calls_eq : a.calls = (a.nb + 2) * S.nv X M + S.span * 4 := by rw [Aes.calls, span, mul_comm 4]
abbrev AesLow := Two (fun _ : S.Seed × Bool × S.Seed => S.Seed) (Low S.z.D (Perm S.Seed) u)
def aesRoute : (c : (S.blocks ℓ X M u).Call ⊕ S.Ciphers) → Prog _ (AesLow u) (Aes.Ans u c)
  | .inl c => .ask (.inr (.inl c.1)) fun v => .ret (v c.2)
  | .inr (.inl x) => .ask (.inl x) .ret
  | .inr (.inr x) => .ask (.inr (.inr x.1)) fun π => .ret (Core.both π x.2)
theorem aesRoute_reads (c) : Reads Qrom.all Qrom.all (aesRoute u c) 1 := by
  rcases c with c | c | c <;> exact ⟨rfl, le_rfl, fun _ => trivial⟩
def aesTab (w : S.Seed → Perm S.Seed) (g : Table (Low S.z.D (Perm S.Seed) u)) : Table (S.digests ℓ X M).Ans :=
  fun y => val (tabs cipher id (w, g)) ((a.run u y).via (aesRoute u))
variable {u a}
attribute [local irreducible] Vole.all
theorem aes_common {y : (S.Hash ℓ X M)} (h : y.common) : a.run u y = up ((S.blocks ℓ X M u).run y) := by
  rcases y with _ | _ | ⟨z, _⟩
  exacts [rfl, rfl, by cases z <;> first | rfl | cases h]
theorem tab_leaf (w g σ i j s) : aesTab u a w g (Hash.leaf σ i j s) = a.cut i fun n => w s (a.leaf σ ⟨i, j⟩ n) := by
  refine (val_via ..).trans ((val_map ..).trans (congrArg _ ((val_all' ..).trans rfl)))
theorem tab_one (w g h) : aesTab u a w g (Hash.one h) = (fun r k => a.toK (g (.inr h) (a.line (r, k))), ()) :=
  (val_via ..).trans ((val_map ..).trans (congrArg (fun y : _ → S.Seed => (fun r k => a.toK (y (r, k)), ())) ((val_all' ..).trans rfl)))
theorem tab_chi (w g h) : aesTab u a w g (Hash.chi h) = fun k => a.toK (g (.inr h) (a.weight k)) :=
  (val_via ..).trans ((val_all' ..).trans (funext fun _ => val_map ..))
theorem card_line : card (Fin 4 × Rel.Col (S := (S.whole X M).S) (S.whole X M).R) = 4 * (card (Wire S.c) + 8) := by
  have : card (Rel.Col (S := (S.whole X M).S) (S.whole X M).R) = card (Wire S.c) + 8 :=
    (card_congr (β := ((Empty ⊕ Wire S.c) ⊕ Empty) ⊕ Fin 8 ⊕ Empty) (.refl _)).trans (by simp)
  rw [card_prod, card_fin, this]
theorem card_weight : card (S.whole X M).R.NH = card (Check S.c) + card (Wire S.c) := 
  (card_congr (β := Check S.c ⊕ Wire S.c) (.refl _)).trans card_sum
variable (u) (h : S.Sized) (n : S.Narrow) (b : a.Binds)
def aesWay (w : S.Seed → Perm S.Seed) : Way (A := S.z.D) (B := Perm S.Seed) u id where
  tab := aesTab u a w
  one h := .inr h
  chi h := .inr h
  one_at h := .inr ⟨h, rfl, rfl⟩
  chi_at h := .inr ⟨h, rfl, rfl⟩
  plain g y c := by
    rw [aesTab, aes_common c, up, via_via]; exact val_run u (fun _ => rfl) y
  leaf _ _ _ _ _ _ _ := by rw [tab_leaf, tab_leaf]
  one_in _ _ _ e := by rw [tab_one, tab_one, e]
  chi_in _ _ _ e := by rw [tab_chi, tab_chi, e]
  line g k E := by
    simp only [tab_one, update_self]
    refine le_trans (le_of_eq (congrArg (mean · _) unif_inst)) (perm_share b.line h.seed (by rw [card_line]; have := n.1; omega)
      (((Equiv.curry ..).trans (.arrowCongr (.refl _) (.arrowCongr (.refl _) a.toK))).trans (Equiv.prodPUnit _).symm) E)
  weigh g k E := by
    simp only [tab_chi, update_self]
    exact le_trans (le_of_eq (congrArg (mean · _) unif_inst)) (perm_share b.weight h.seed
      (by rw [card_weight]; have := n.1; have := n.2; omega) (.arrowCongr (.refl _) a.toK) E)
def aesSuite : Suite u where
  U := S.Seed → Perm S.Seed
  Z := S.Seed × Bool × S.Seed
  A := S.z.D
  B := Perm S.Seed
  ι := Bool
  V _ := S.Seed
  μ := ciphers _ _
  t := cipher
  key := id
  Y := aesWay u h n b
  run y := (a.run u y).via (aesRoute u)
  runs _ _ _ := rfl
  st i := if i then fun _ => 11 else stage
  a := true
  b := false
  staged _ := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  ε i := if i then 1 / 2 ^ 130 else 3 / 2 ^ 128
  pos i := by split <;> positivity
  ok | true, _, e, _ => Way.ok_line h e | false, _, e, _ => Way.ok h e
theorem aes_made : Made (Aes.ideal u) (aesSuite u h n b).env (aesRoute u) := by
  have c : Made (Core.beside (.random fun b => unif (Whole u b)) (.random fun _ : S.z.D => unif (Perm S.Seed)))
      (.random (low (A := S.z.D) (B := Perm S.Seed) u)) fun z => .ask z .ret := fun p => by
    rw [besides _ _ _ _ _ (fun b => unif (Whole u b)) (fun _ => unif (Perm S.Seed)) (low (A := S.z.D) (B := Perm S.Seed) u) p (fun _ => rfl)
      fun _ => unif_inst]
    exact congrArg (fun q => Env.law _ q True) (via_self p).symm
  exact (((made_part (S.blocks ℓ X M u)).left _).trans ((made_rot _ _ _).trans
    ((((made_cipher _ _).right _).trans c).right _))).of_eq fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl
theorem aes_cost : Cost (a.run u) (a.nb + 2) S.span := by
  have e (k x) : Brief (aes128 u k x) 1 := .call _
  have f (k x) : Brief (aes256 u k x) 1 := .call _
  have r (y) : Brief (up (R' := Ciphers.Ans S) ((S.blocks ℓ X M u).run y)) (Hash.home y).calls := brief_via (blocks_brief _ y) fun _ => .call _
  have all (y : (S.digests ℓ X M).ι.Rest) : Brief (a.run u (.rest y))
      (a.nb + 2 + S.span * (big y.1).toNat) := by
    obtain ⟨z, p⟩ := y
    cases z
    case node => exact ((e ..).bind fun _ => (e ..).bind fun _ => .pure _ 0).mono (by omega)
    case leaf => exact (brief_all' (fun _ => e ..) (by rw [card_fin]; omega)).map _
    case one => exact (brief_all' (fun _ => f ..) (card_line.trans_le (by simp only [big, Bool.toNat_true, span]; omega))).map _
    case chi => exact brief_all' (fun _ => (f ..).map _) (card_weight.trans_le (by simp only [big, Bool.toNat_true, span]; omega))
    all_goals exact (r _).mono (le_add_right (Nat.le_add_left 1 _))
  refine ⟨fun y => ?_, by omega, by unfold span; omega, fun _ => (r _).2, fun _ _ => (r _).2, fun y => (all y).2⟩
  rcases y with _ | _ | y
  exacts [(r _).1, (r _).1, (all y).1]
theorem aesSuite_cost : Cost (aesSuite u h n b).run (a.nb + 2) S.span :=
  (aes_cost u).route fun c => by rcases c with c | c | c <;> exact ⟨fun _ => trivial, le_rfl, fun _ => trivial⟩
theorem aes_twins (pts) {E : Env G RG} {s} (tb : Tabled E s) {p q d k} (pl : Select.Player s Qrom.all q d k p) :
    (aesSuite u h n b).twins pts E p ≤ .ofReal (Core.work q d ((k + ((a.nb + 2) * S.nv X M +
      S.span * 4) : ℕ) + (3 * (S.whole X M).S.width : ℕ)) / 2 ^ 127) := by
  obtain ⟨flip, inv, ne, pair⟩ := b.pair
  let unc (i) (c : S.Com) : S.Seed × S.Seed := if h : ∃ y, (a.cut i y).1 = c then (h.choose 0, h.choose 1) else default
  have hu (i y) : unc i (a.cut i y).1 = (y 0, y 1) := by
    have ex : ∃ y', (a.cut i y').1 = (a.cut i y).1 := ⟨y, rfl⟩
    have := b.commits i _ _ ex.choose_spec
    simp only [unc, dif_pos ex, this.1, this.2]
  let named (r : S.Trace X M) : Finset (S.Seed × S.Seed × S.Seed) :=
    Finset.univ.image fun x : S.Leaf => (a.leaf r.x.σ x 0, unc x.1 (r.x.f.1 x.1 x.2))
  let amb (E : S.Seed → Perm S.Seed) (c : S.Seed × S.Seed × S.Seed) := Twice fun k => E k c.1 = c.2.1 ∧ E k (flip c.1) = c.2.2
  have hard (Ω τ) := rowA Ω S.Seed Unit S.Seed S.Seed S.Seed τ (Equiv.punitProd _).toEmbedding (fun _ => ()) id flip 2 le_rfl
    (Nat.le_self_pow two_ne_zero _) (fun p => (ne p).symm) one_le_two fun _ x => le_trans (Set.ncard_le_ncard (t := {x, flip x})
      (fun p e => e.2.imp id fun k => by rw [← k, inv]; rfl)) (Set.ncard_insert_le ..) |>.trans (by simp)
  let Z := aesSuite u h n b
  have pl' := PublicCoin.play_player (filler Z.μ Z.t (low u)) (Suite.coin_ok pts h (aesSuite_cost u h n b) Qrom.all) pl
  have e (w) : passes (low u) E (Z.played pts p w) (fun y => ∃ v, y.1 = some v ∧ v.Twin ((Z.Y w).tab y.2)) ≤
      passes (low u) E (((Z.coin pts).play (filler Z.μ Z.t (low u)) p).via (fixIdeal Z.t w)) fun y => ∃ c ∈ y.elim ∅ named, amb w c := by
    refine le_trans ?_ (le_of_eq (by
      simp only [passes]
      exact congrFun (congrArg DFunLike.coe (law_drop _ _ (fun _ => Core.left (readAll (markedList Z.A) fun z => (low (A := Z.A) (B := Z.B) u z).support_nonempty.some))
        fun y : Option (S.Trace X M) => ∃ c ∈ y.elim ∅ named, amb w c)) True))
    simp only [passes, Ring.played, left_map, law_map, ← mean_ind_true, Common.mean_map]
    refine mean_ind_mono _ ?_
    rintro ⟨_, g⟩ - ⟨r, rfl, i, j, s, d, c₁, c₂⟩
    replace c₁ := (congrArg Prod.fst (tab_leaf w g ..)).symm.trans c₁
    replace c₂ := (congrArg Prod.fst (tab_leaf w g ..)).symm.trans c₂
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨i, j⟩), s, r.seeds i j, d, ?_, ?_⟩ <;> dsimp only
    · rw [← c₁, hu, pair]; exact ⟨rfl, rfl⟩
    · rw [← c₂, hu, pair]; exact ⟨rfl, rfl⟩
  refine (mean_mono _ fun w _ => e w).trans (ideal_le _ _ _ _ _ (fun _ => []) fun l => ?_)
  obtain ⟨-, -, P₀, cov, l1, l2, hp⟩ := hard _ (drawOn (low (A := S.z.D) (B := Perm S.Seed) u) l) _ (Option (S.Trace X M)) _ id (fun _ y => y.elim ∅ named) (S.whole X M).S.width
    fun _ y => by
      cases y with
      | none => exact Nat.zero_le _
      | some y => exact Finset.card_image_le.trans (card_leaves ..).le
  rw [h.seed] at l1 hp
  refine le_trans (mean_mono _ fun w _ => mean_mono _ fun y _ => ind_mono fun k => k.2.1) ((plant_mean cov (o := Qrom.all)
    (fun w z => ?_) hp (by positivity) (by positivity) tb pl').trans (ENNReal.ofReal_le_ofReal
      ((root_le_work (by positivity) le_rfl ..).trans_eq (by push_cast; ring))))
  cases z with
  | inl z => exact (l1 w z).trans_eq (by simp)
  | inr z => exact (l2 w z).le.trans zero_le
end Setup
open Setup
attribute [local irreducible] Setup.span Setup.Aes.calls
theorem aesErr_nonneg {W : ℝ} (h0 : 0 ≤ W) : 0 ≤ aesErr W := by unfold aesErr chainBound; positivity
theorem aes_cheats {S : Setup} {ℓ : S.Lanes} {X M G : Type} {RG : G → Type} (u : S.Outputs ℓ X M) {a : S.Aes X M} (h : S.Sized) (n : S.Narrow)
    (b : a.Binds) (pts) {E : Env G RG} (tb : Tabled E Qrom.all) {p q d k} (pl : Select.Player Qrom.all Qrom.all q d k p) :
    ((aesSuite u h n b).coin pts).cheatsIdeal (aesSuite u h n b).μ (aesSuite u h n b).t (low u) E p ≤
      aesErr (Core.work q d (k + a.calls + S.nv X M)) := by
  have w := width_le (S := S) (X := X) (M := M)
  refine (Suite.quantum _ h (aesSuite_cost u h n b) tb pl (div_nonneg (work_nonneg ..) (by positivity)) (aes_twins u h n b _ tb pl)).trans ?_
  erw [Fintype.sum_bool]
  have M0 : (0 : ℝ) < 2 ^ 256 := by positivity
  refine le_trans (add_le_add (div_le_div_of_nonneg_right (work_le _ _ (c' := k + a.calls + S.nv X M) ?_) (by positivity)) (add_le_add
    (chainBound_mono (work_nonneg ..) (work_le _ _ (c' := k + a.calls + S.nv X M) ?_) M0 _)
    (chainBound_mono (work_nonneg ..) (work_le _ _ (c' := k + a.calls + S.nv X M) ?_) M0 _))) (add_assoc ..).ge <;>
    (norm_cast; rw [calls_eq]; omega)
theorem aesSound : AesSound := fun S ℓ X M _ W₀ u a h n b G RG E B q d k tb c =>
  lies_le (aes_made u h n b) (fun _ => rfl) E B (aesErr_nonneg (work_nonneg ..)) fun ω =>
    aes_cheats u h n b _ tb (Counted.map (Scheme.player_down ω (aesRoute_reads u) c) _)
theorem aesSoundClassical : AesSoundClassical := fun S ℓ X M _ W₀ u a h n b G RG E B k c => by
  refine lies_le (aes_made u h n b) (fun _ => rfl) E B (by positivity) fun ω => ?_
  have l := lawCalls_map (fun x => (x.1, x.2.1)) (Scheme.calls_down (S := via W₀ (a.run u)) ω (aesRoute_reads u) c)
  have w := width_le (S := S) (X := X) (M := M)
  refine (Suite.classical _ h (aesSuite_cost u h n b) E (n := k)
    ((funext fun x => by cases x <;> rfl : Sum.elim Qrom.all (fun _ => false) = Sum.isLeft) ▸ l)
    (div_nonneg (work_nonneg ..) (by positivity)) (aes_twins u h n b _ (s := fun _ => false)
    ⟨{ Ω := Unit, μ := .dirac (), part := fun _ => E, still := fun _ _ _ => nofun, mean := fun _ _ _ => by simp }⟩
      ((Counted.classical l).mono zero_le_one le_rfl le_rfl le_rfl))).trans ?_
  erw [Fintype.sum_bool]
  rw [Core.work]
  simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero, add_zero]
  rw [Real.sq_sqrt (by positivity)]
  rw [show (aesSuite u h n b).ε true = 1 / 2 ^ 130 from rfl, show (aesSuite u h n b).ε false = 3 / 2 ^ 128 from rfl]
  have ha : ((k + ((a.nb + 2) * S.nv X M + S.span * 4) : ℕ) : ℝ) + (3 * (S.whole X M).S.width : ℕ) ≤
      (k + a.calls + S.nv X M : ℝ) := by norm_cast; rw [calls_eq]; omega
  have hb : (k : ℝ) + ((a.nb + 2 : ℕ) * (S.nv X M : ℝ) + (S.span : ℕ) * 4) + 14 ≤
      (k + a.calls + S.nv X M : ℝ) := by norm_cast; rw [calls_eq]; omega
  have N0 : (0 : ℝ) ≤ k + a.calls + S.nv X M := by positivity
  have lin {b N ε : ℝ} (b0 : 0 ≤ b) (hb : b ≤ N) (e : 0 ≤ ε) : b * ε + 3 * b ^ 2 / (2 * 2 ^ 256) ≤ N * ε + 3 * N ^ 2 / (2 * 2 ^ 256) :=
    add_le_add (mul_le_mul_of_nonneg_right hb e) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b0 hb 2) (by norm_num)) (by positivity))
  refine (add_le_add (div_le_div_of_nonneg_right ha (by positivity)) (add_le_add (lin (by positivity) hb (by positivity))
    (lin (by positivity) hb (by positivity)))).trans ?_
  generalize (k + a.calls + S.nv X M : ℝ) = N at N0
  have e : N / 2 ^ 127 + N * (1 / 2 ^ 130) + N * (3 / 2 ^ 128) ≤ 6 * N / 2 ^ 128 := by
    rw [div_eq_mul_one_div N, ← mul_add, ← mul_add, mul_comm 6, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by norm_num) N0
  have f : 3 * N ^ 2 / (2 * 2 ^ 256) + 3 * N ^ 2 / (2 * 2 ^ 256) = 3 * N ^ 2 / 2 ^ 256 := by field_simp; norm_num
  linarith
end Vrf.Ring
