import Vrf.Ring.Quantum.Proof.SoundSuite
import Vrf.Ring.Quantum.Proof.SoundLeaf
import Vrf.Ring.Quantum.Statement.Sound
import Vrf.Ring.Proof.BlocksExact
import Vrf.Vole.Quantum.Proof.Ciphered
/-! # Soundness on hashed trees -/
noncomputable section
namespace Vrf.Ring
open Classical Common Qrom Select Vrf.Vole Vrf.Vole.Count Function Fintype Vrf.Ascon Vrf.Nizk.Digests
open scoped ENNReal
open Symmetric.Keys
open Quantum (Tabled)
namespace Setup
variable {S : Setup} {ℓ : S.Lanes} {X M A B : Type}
variable (u : S.Outputs ℓ X M) {G α : Type} {RG : G → Type}

theorem made_part {Z : Type} {V : Z → Type} (β : Blocks V) : Made (.random fun y => unif (β.Ans y)) (.random fun _ => unif _) β.part := fun p => by
  have a : ∀ g, fixed g ((p.via β.part).via β.calls) = fixed g p := fun g => by
    rw [via_via]
    refine Math.fixed_via g _ g (fun y => ?_) p
    rw [fixed_eq_val g (noDraw_via (h := β.calls) (p := β.part y) (fun b => noDraw_each fun _ => noDraw_call _)
      (noDraw_map _ (noDraw_call _)))]
    simp [Blocks.part, Blocks.calls]
  rw [← β.law_calls]
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ((Math.steady_random _).eq a).symm
theorem val_blocks {Z Q : Type} {V : Z → Type} {R : Q → Type} (β : Blocks V) (r : (c : β.Call) → Prog Q R (β.Ans c)) (T : Table R) (y) :
    val T ((β.run y).via r) = β.read y (β.split _ fun j => val T (r ⟨β.home y, j⟩)).1 := by
  simp only [Blocks.run, val_via, val_map, val_each, val_call]
theorem blocks_brief {Z : Type} {V : Z → Type} (β : Blocks V) (y) : Brief (β.run y) (β.n (β.home y)) :=
  ⟨noDraw_map _ (noDraw_each fun _ => noDraw_call _),
    .map ((Prog.Calls.each (a := 1) fun j => .call_one (⟨β.home y, j⟩ : β.Call)).mono (mul_one _).le)⟩
theorem val_run {Q : Type} {R : Q → Type} {r : (c : (S.blocks ℓ X M u).Call) → Prog Q R ((S.blocks ℓ X M u).Ans c)} {T : Table R} {g : Table (Low A B u)}
    (h : ∀ c, val T (r c) = g (.inl c.1) c.2) (y) : val T (((S.blocks ℓ X M u).run y).via r) = blk u g y := by
  refine (val_blocks _ r T y).trans (congrArg (fun t => Hash.read y (u.split _ t).1) (funext fun j => h _))
theorem block_share [Fintype B] [Nonempty B] (b : S.Hash ℓ X M) [i : Fintype b.Read] (E : b.Read → Prop) :
    mean (low (A := A) (B := B) u (.inl b)) (fun v => ind (E (u.split b v).1)) ≤ .ofReal (3 / 2 * portion E) :=
  (block_mean b fun y => ind (E y)).trans_le (portion_le i (le_mul_of_one_le_left (by unfold portion; positivity) (by norm_num)))
def stage : (S.Hash ℓ X M) ⊕ A → ℕ
  | .inl (.rest ⟨.one _, _⟩) => 11 | .inl (.rest ⟨.chi _, _⟩) | .inr _ => 12 | .inl (.rest ⟨.grind .., _⟩) => 13 | _ => 0
def hashedWay : Way (A := Empty) (B := Unit) u Empty.elim where
  tab := blk u
  one h := .inl (Hash.one h)
  chi h := .inl (Hash.chi h)
  one_at _ := .inl rfl
  chi_at _ := .inl rfl
  plain _ _ _ := rfl
  leaf _ _ _ _ _ _ e := congrArg (fun v => (u.split _ v).1) e
  one_in _ _ _ e := congrArg (fun v => (u.split _ v).1) e
  chi_in _ _ _ e := congrArg (fun v => (u.split _ v).1) e
  line g h E := le_trans (mean_mono _ fun v _ => by
    have t : update g (.inl (Hash.one h)) v (.inl (Hash.one h)) = v := update_self ..
    exact (congrArg (fun v => ind (E (u.split (Hash.one h) v).1)) t).le) (block_share u (Hash.one h) (i := _) E)
  weigh g h E := le_trans (mean_mono _ fun v _ => by
    have t : update g (.inl (Hash.chi h)) v (.inl (Hash.chi h)) = v := update_self ..
    exact (congrArg (fun v => ind (E (u.split (Hash.chi h) v).1)) t).le) (block_share u (Hash.chi h) (i := _) E)
/-- A call of the code reads one block. -/
def hashedRoute (c : (S.blocks ℓ X M u).Call) : Prog _ (Two (fun _ : Empty => Unit) (Low Empty Unit u)) ((S.blocks ℓ X M u).Ans c) :=
  .ask (.inr (.inl c.1)) fun v => .ret (v c.2)
def hashedSuite (h : S.Sized) : Suite u where
  U := Unit
  Z := Empty
  A := Empty
  B := Unit
  ι := Unit
  V _ := Unit
  μ := .pure ()
  t _ _ := ()
  key := Empty.elim
  Y _ := hashedWay u
  run y := ((S.blocks ℓ X M u).run y).via (hashedRoute u)
  runs _ _ := val_run u fun _ => rfl
  st _ := stage
  a := ()
  b := ()
  staged _ := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  ε _ := 3 / 2 ^ 128
  pos _ := by positivity
  ok _ _ e _ := Way.ok h e
theorem hashed_made (h : S.Sized) : Made (.random fun y => unif ((S.blocks ℓ X M u).Ans y)) (hashedSuite u h).env (hashedRoute u) := by
  have a : Made (.random fun b => unif (Whole u b)) (.random (low (A := Empty) (B := Unit) u)) 
      fun b => .ask (.inl b) .ret := fun p => congrFun (congrArg DFunLike.coe (Math.law_relabel (ν' := low (A := Empty) (B := Unit) u)
    Sum.inl Sum.inl_injective (fun _ => id) (fun _ => PMF.map_id _) p).symm) True
  have b : Made (.random (low (A := Empty) (B := Unit) u)) (hashedSuite u h).env fun z => .ask (.inr z) .ret := fun p =>
    congrFun (congrArg DFunLike.coe (Core.Proof.law_right _ _ p).symm) True
  exact ((made_part _).trans (a.trans b)).of_eq fun _ => rfl
theorem run_calls (y : S.Hash ℓ X M) : ((S.blocks ℓ X M u).run y).Calls (fun _ => true) y.home.calls :=
  (blocks_brief _ y).2
theorem run_plain (y : S.Hash ℓ X M) : NoDraw ((S.blocks ℓ X M u).run y) := noDraw_map _ (noDraw_each fun _ => noDraw_call _)
theorem run_cost : Cost (S.blocks ℓ X M u).run 1 8 :=
  ⟨run_plain u, le_rfl, le_rfl, fun _ => run_calls u _, fun _ _ => run_calls u _, fun ⟨z, _⟩ => (run_calls u _).mono (by
    cases z <;> first | exact Nat.le_add_right 1 _ | exact (by decide : 8 ≤ 9))⟩
theorem Cost.route {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {run : (y : S.Hash ℓ X M) → Prog Q R ((S.digests ℓ X M).Ans y)} {a b} (c : Cost run a b)
    {r : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, Brief (r x) 1) : Cost (fun y => (run y).via r) a b :=
  ⟨fun y => noDraw_via (fun x => (h x).1) (c.plain y), c.one, c.eight, fun _ => (brief_via ⟨c.plain _, c.inner _⟩ h).2,
    fun _ _ => (brief_via ⟨c.plain _, c.outer ..⟩ h).2, fun _ => (brief_via ⟨c.plain _, c.rest _⟩ h).2⟩
theorem hashed_cost (h : S.Sized) : Cost (hashedSuite u h).run 1 8 := (run_cost u).route fun _ => ⟨fun _ => trivial, le_rfl, fun _ => trivial⟩
theorem width_le : 3 * (S.whole X M).S.width + 16 ≤ S.nv X M := by
  unfold Setup.nv Vole.nv Shape.width; omega
theorem hashed_twins (h : S.Sized) (pts) {E : Env G RG} {s} (tb : Tabled E s) {p q d n} (pl : Select.Player s Qrom.all q d n p) :
    (hashedSuite u h).twins pts E p ≤ .ofReal (Core.work q d ((n + (1 * S.nv X M + 8 * 4) : ℕ) + (2 * (S.whole X M).S.width : ℕ)) / 2 ^ 129) := by
  let pt (x : (S.z.Salt × Σ i, Idx (S.G.n i)) × S.Seed) : (S.Hash ℓ X M) ⊕ Empty := .inl (Hash.leaf x.1.1 x.1.2.1 x.1.2.2 x.2)
  let rd (x) (v : Low Empty Unit u (pt x)) : S.Com := (u.split _ v).1.1
  let op (r : S.Trace X M) : Finset ((S.z.Salt × Σ i, Idx (S.G.n i)) × S.Seed) :=
    Finset.univ.image fun x : Σ i, Idx (S.G.n i) => ((r.x.σ, x), r.seeds x.1 x.2)
  have e : (card S.Seed : ℝ) / (2 * card S.Com) = 1 / 2 ^ 129 := by rw [h.seed, h.com]; norm_num
  let win (g : Table (Low Empty Unit u)) (r : S.Trace X M) : Prop := ∃ x ∈ op r, ∃ s, s ≠ x.2 ∧ rd (x.1, s) (g _) = rd x (g _)
  have law (x c) : ∑' t, low u (pt x) t * ind (rd x t = c) ≤ (card S.Com : ℝ≥0∞)⁻¹ :=
    ((block_mean (A := Empty) (B := Unit) (u := u) (Hash.leaf x.1.1 x.1.2.1 x.1.2.2 x.2) fun t => ind (t.1 = c)).trans
      (Eq.trans (congrArg (mean · _) unif_inst) (first_share c))).le
  have pd : Planted (low u) marked win (1 / 2 ^ 129) (2 * (S.whole X M).S.width * (1 / 2 ^ 129)) := ⟨marked_finite, fun Ω τ tab put o f mo =>
    e ▸ twin_serves (pt := pt) (read := rd) (by rintro ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ e; cases e; rfl) law f (fun _ => rfl) mo op
      fun _ => Finset.card_image_le.trans (card_leaves ..).le⟩
  have imp (g : Table (Low Empty Unit u)) (r : S.Trace X M)
      (k : r.Twin (blk u (val g (readAll (markedList Empty) fun z => (low u z).support_nonempty.some)))) : win g r := by
    obtain ⟨i, j, s, ne, a, b⟩ := k
    have k (s) := readAll_val g (fun z => (low u z).support_nonempty.some) (mem_marked.2 (rfl : marked (pt ((r.x.σ, ⟨i, j⟩), s)) = true))
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨i, j⟩), s, ne,
      (congrArg (rd _) (k s)).symm.trans ((a.trans b.symm).trans (congrArg (rd _) (k _)))⟩
  have pl' := player_fix (hashedSuite u h).t (PublicCoin.play_player (filler (hashedSuite u h).μ (hashedSuite u h).t (low u))
    (Suite.coin_ok pts h (hashed_cost u h) (Sum.elim Qrom.all Qrom.all)) (player_mark (o := Qrom.all) (fun _ _ => rfl) pl)) ()
  have key := serve_after (ν := low u) (fun _ => readAll_plain (markedList Empty) fun z => (low u z).support_nonempty.some)
    (ε := 1 / 2 ^ 129) (ε' := 2 * (S.whole X M).S.width * (1 / 2 ^ 129)) (test := fun y => ∃ v, y.1 = some v ∧ v.Twin (blk u y.2))
    (win := fun g y => ∃ r, y = some r ∧ win g r) (by positivity) (by positivity) tb pl'
    (fun g y ⟨r, e, k⟩ => ⟨r, e, imp g r k⟩) (markedList Empty) fun l => by
      obtain ⟨P₀, s₀⟩ := pd.on l
      obtain ⟨P', s⟩ := s₀.opt
      exact ⟨P', marked, fun _ _ => rfl, s.weaken fun g y ⟨⟨v, e, u⟩, k⟩ => ⟨v, e, u, k⟩⟩
  refine (mean_pure ..).trans_le (key.trans (ENNReal.ofReal_le_ofReal ?_))
  exact (root_le_work (by positivity) le_rfl ..).trans_eq (by push_cast; rw [mul_one_div])
end Setup
open Setup
theorem soundErr_mono {W W' : ℝ} (h0 : 0 ≤ W) (l : W ≤ W') (J) : soundErr J W ≤ soundErr J W' :=
  add_le_add (by gcongr) (chainBound_mono h0 l (by positivity) J)
theorem soundErr_nonneg {W : ℝ} (h0 : 0 ≤ W) (J) : 0 ≤ soundErr J W := by unfold soundErr chainBound; positivity
theorem route_reads {S : Setup} {ℓ : S.Lanes} {X M : Type} (u : S.Outputs ℓ X M) (c) : Reads Qrom.all Qrom.all (hashedRoute u c) 1 :=
  ⟨rfl, le_rfl, fun _ => trivial⟩
theorem hashed_cheats {S : Setup} {ℓ : S.Lanes} {X M G : Type} {RG : G → Type} (u : S.Outputs ℓ X M) (h : S.Sized) (pts) {E : Env G RG}
    (tb : Tabled E Qrom.all) {p q d n} (pl : Select.Player Qrom.all Qrom.all q d n p) :
    ((hashedSuite u h).coin pts).cheatsIdeal (hashedSuite u h).μ (hashedSuite u h).t (low u) E p ≤
      soundErr 13 (Core.work q d (n + (S.calls X M + S.nv X M : ℕ))) := by
  have w := width_le (S := S) (X := X) (M := M)
  refine (Suite.quantum _ h (hashed_cost u h) tb pl (div_nonneg (work_nonneg ..) (by positivity)) (hashed_twins u h _ tb pl)).trans
    (add_le_add (div_le_div_of_nonneg_right (work_le _ _ ?_) (by positivity))
      ((Fintype.sum_unique (ι := Unit) _).trans_le (chainBound_mono (work_nonneg ..) (work_le _ _ ?_) (by positivity) _))) <;>
    (norm_cast; unfold Setup.calls; omega)
theorem calledSound : CalledSound := fun S ℓ X M _ W₀ u h => by
  intro C n
  refine ⟨fun G RG E B q d k tb c => lies_le (hashed_made u h) (fun _ => rfl) E B (soundErr_nonneg (work_nonneg ..) _) fun ω =>
    hashed_cheats u h _ tb (Counted.map (Scheme.player_down ω (route_reads u) c) _), fun G RG E B k c => ?_⟩
  refine lies_le (hashed_made u h) (fun _ => rfl) E B (by positivity) fun ω => ?_
  have l := lawCalls_map (fun x => (x.1, x.2.1)) (Scheme.calls_down (S := via W₀ (S.blocks ℓ X M u).run) ω (route_reads u) c)
  have w := width_le (S := S) (X := X) (M := M)
  refine (Suite.classical _ h (hashed_cost u h) E (n := k) ((funext fun x => by cases x <;> rfl : Sum.elim Qrom.all (fun _ => false) = Sum.isLeft) ▸ l)
    (div_nonneg (work_nonneg ..) (by positivity)) (hashed_twins u h _ (s := fun _ => false)
    ⟨{ Ω := Unit, μ := .dirac (), part := fun _ => E, still := fun _ _ _ => nofun, mean := fun _ _ _ => by simp }⟩
      ((Counted.classical l).mono zero_le_one le_rfl le_rfl le_rfl))).trans ?_
  erw [Fintype.sum_unique (ι := Unit)]
  rw [Core.work]
  have a : ((k + (1 * S.nv X M + 8 * 4) : ℕ) : ℝ) + (2 * (S.whole X M).S.width : ℕ) ≤ k + n := by norm_cast; simp only [n, Setup.calls]; omega
  have b : (k : ℝ) + (((1 : ℕ) : ℝ) * S.nv X M + (8 : ℕ) * 4) + 14 ≤ k + n := by norm_cast; simp only [n, Setup.calls]; omega
  simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero, add_zero]
  rw [Real.sq_sqrt (by positivity)]
  change _ + (_ * (3 / 2 ^ 128) + _) ≤ _
  have N0 : (0 : ℝ) ≤ k + n := by positivity
  calc _ ≤ (k + n : ℝ) / 2 ^ 129 + ((k + n) * (3 / 2 ^ 128) + 3 * (k + n) ^ 2 / (2 * 2 ^ 256)) := by gcongr
    _ ≤ _ := by
      generalize (k + n : ℝ) = N at N0
      have a : N / 2 ^ 129 + N * (3 / 2 ^ 128) ≤ 4 * N / 2 ^ 128 := by
        rw [div_eq_mul_one_div N, ← mul_add, mul_comm 4, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by norm_num) N0
      have b : 3 * N ^ 2 / (2 * 2 ^ 256) ≤ 2 * N ^ 2 / 2 ^ 256 := by
        rw [mul_comm 3, mul_comm 2 (N ^ 2), mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg N)
      rw [← add_assoc]; exact add_le_add a b
end Vrf.Ring
