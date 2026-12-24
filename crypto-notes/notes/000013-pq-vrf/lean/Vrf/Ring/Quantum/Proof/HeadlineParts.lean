import Vrf.Ring.Quantum.Statement.Headline
import Vrf.Ring.Quantum.Proof.HonestForge
import Vrf.Ring.Quantum.MainAnyKey
import Vrf.Ring.Proof.SharedAscon
/-! # The four parts and correctness, for any scheme on the mode's keys and blocks -/
noncomputable section
namespace Vrf.Ring.QHonest
open Common Classical Function Vrf.Qrom Vrf.Ideal Vrf.Nizk Vrf.Ring.Scheme Fintype
open Quantum (Tabled)
open Vrf.Core (work)
open scoped ENNReal
theorem counted_mark {Q α : Type} {R : Q → Type} {a o m : Q → Bool} {j q d h} {p : Prog Q R α} (c : Counted a o j q d h p)
    (hm : ∀ x, m x → o x) : Counted a m j q d h p :=
  ((plays _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ (played_mark ((plays Unit _ _ _ _ _ _ _ _ _).2.2.2.1 p c) hm)).1 ()

/-! ## Correctness -/
section
variable {W : Ideal.World} {K X M V Y : Type} {S : Scheme W K X M V} (L : S.Listed) [Fintype K] [Nonempty K]
/-- An honest proof fails only on tables that pass a test of small chance. -/
def Stalls (S : Scheme W K X M V) (E₀ : Env S.Z S.RZ) (η : ℝ) : Prop := ∃ bad : Prog S.Z S.RZ Prop, E₀.Pr bad ≤ η ∧ ∀ g s w, S.rel s w →
  mean (fixed g (S.Γ.prove s w >>= fun π => π.elim (pure false) (S.Γ.verify s))) (fun ok => ind (ok = false)) ≤ mean (fixed g bad) ind
theorem gaps_le [Fintype X] [Fintype V] [Fintype Y] [Nonempty Y] {E₀ η} (hE : Tabled E₀ all) (st : Stalls S E₀ η) {U} (A : L.Player Y U _)
    (ring : ∀ pk, Leaves (fun c => (L.ring c.2.1).isSome) (A pk)) : ((L.vrf Y).system U false).chance (S.upon E₀ Y) (L.vrf Y).gaps A ≤ η := by
  obtain ⟨bad, hb, st⟩ := st
  refine le_trans ?_ ((add_zero _).trans_le hb)
  refine (rep_upon _).le ⟨bad, fun _ => rfl⟩ (fun g => ?_) hE
  rw [add_zero, Math.fixed_pr, ← mean_ind_true]
  refine (upon_pr ..).trans_le (ENNReal.toReal_mono (mean_ind_ne_top _ id) (mean_le _ fun ω _ => mean_le _ fun H _ => ?_))
  beta_reduce
  rw [Quantum.Code.run, Math.fixed_seq, mean_bind]
  erw [Math.fixed_map, start_law, mean_map, mean_map]
  refine mean_le _ fun k _ => ?_
  erw [Math.fixed_seq, mean_bind, fixed_serve]
  refine mean_le _ fun r hr => ?_
  have i := lawWith_inv (Inv := fun s : ((L.vrf Y).system U false).State => s.1 = (fun i => vals S ω k (i, none)) ∧ s.2.1 = k)
    (fun c s i r hr => by
      refine Math.fixed_leaves _ (P := fun r : _ × ((L.vrf Y).system U false).State => r.2.1 = _ ∧ r.2.2.1 = k) ?_ r hr
      rcases c with c | e | ⟨j, l, x, m, a⟩ | j | p
      · exact Hop.leaves_map _ fun _ => i
      · exact Hop.leaves_map _ fun _ => i
      · refine Hop.leaves_bind (P := fun r => r.2 = s.2.1) ?_ fun r e => ⟨i.1, e.trans i.2⟩
        dsimp only; split
        exacts [Hop.leaves_map _ fun _ => rfl, rfl]
      · exact i) _ ⟨rfl, rfl⟩ r hr
  obtain ⟨g', e⟩ := Option.isSome_iff_exists.1 (lawWith_leaves (ring _) _ r hr)
  obtain ⟨⟨j, l, x, m, a⟩, pk, k', log⟩ := r
  dsimp only at i
  obtain ⟨rfl, (rfl : k' = k)⟩ := i
  by_cases mem : vals S ω k' (j, none) ∈ l
  swap
  · refine (mean_le _ fun b hb => (ind_neg ?_).le).trans zero_le
    refine Math.fixed_leaves _ (P := Not) (Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ =>
      Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_) b hb
    exact fun w => mem w.1
  refine le_trans ?_ (st g _ _ (honest L ω k' (x := x) (m := m) mem e).1)
  dsimp only at e
  simp only [Core.System.game, Core.Ring.gaps, e, Option.elim, Math.fixed_seq, Math.fixed_map, tab_up, base_up, PMF.pure_bind, out,
    Math.fixed_call, PMF.pure_map, Scheme.prove, fixed_own, mean_bind, mean_map, Math.fixed_pure, mean_pure]
  refine mean_mono _ fun π _ => ?_
  rcases π with _ | π
  · exact (mean_ind_le_one _ _).trans (by simp)
  simp only [Option.map_some, Math.fixed_seq, tab_up, base_up, PMF.pure_bind, Scheme.verify, fixed_own, mean_bind]
  refine mean_mono _ fun ok _ => ?_
  cases ok
  · exact (mean_ind_le_one _ _).trans (by simp)
  · simp [ind]
end

variable {X M : Type} [Fintype X] {W₀ : Ideal.World} {C : Scheme (hashed W₀ (Option X) Block) KeyBits X M Block} {L : C.Listed}
  {T : C.Told} {E₀ : Env C.Z C.RZ}
theorem owned_of {N b v} (ne : Nonempty (C.St × C.Pf)) (read : L.Read) (plain : C.Plain) (tb : Tabled E₀ all)
    (len : ∀ l, ∀ g ∈ L.ring l, (C.T.keys g).length ≤ N) (ver : ∀ s π, Law.Calls all (C.Γ.verify s π) v) (sound : C.QSound E₀ b) :
    L.Owned E₀ N fun q d h n => b q d (h + n * v) := by
  intro Y _ _ q d h n
  have B := qAnyKey _ _ _ _ _ ⟨C, L, E₀, read, plain, tb⟩ b v ne sound ver Y q d h n
  refine ⟨fun A sh c => ?_, fun N' B' β A p sh c => ?_⟩
  · have := B.1 A sh (counted_mark c fun _ _ => rfl)
    exact ⟨(((qLifts _ _ X M _ Y Unit Unit C L 1 q d h n v N).1 (A ())).2 all len sh (counted_mark c fun _ _ => rfl)).1,
      fun _ => this.1, this.2⟩
  · have := B.2 N' B' β A q d h p sh (counted_mark c (by rintro (x | x) <;> simp)) (counted_mark c (by rintro ((x | x) | x) <;> simp [onLast]))
    have lf := ((qLifts _ _ X M _ Y N' B' C L 1 q d h n v N).2 A).2 β (onWorld all)
    exact ⟨(((qLifts _ _ X M _ Y Unit Unit C L 1 q d h n v N).1 _).2 all len (lf.2 sh)
      (lf.1 (counted_mark c (by rintro (x | x) <;> simp)))).2, this.2.1, this.2.2⟩
theorem kept_of {z s v} (ne : Nonempty (C.St × C.Pf)) (read : L.Read) (plain : C.Plain) (tb : Tabled E₀ all) (hT : T.Lifts)
    (costs : C.Costs all 1 2 0 0) (path : ∀ l v, (L.path l v).prog.Calls all 0) (ver : ∀ s π, Law.Calls all (C.Γ.verify s π) v)
    (hz : T.Hides E₀ z) (hs : T.Sound E₀ s) : L.Kept T E₀ z s v := by
  intro Y _ _ U q d h n hY
  have cY : (card Y : ℝ) = 2 ^ 256 := by rw [hY, Nat.cast_pow, Nat.cast_ofNat]
  have B := honestBound _ _ _ _ _ C L T E₀ z s v ne hT tb ver hz hs Y U q d h q d h n
  have lifts (h n) := honestLifts _ _ X M _ Y C L T U all 1 2 0 0 0 v q d h n hT plain costs path ver
  have lands {A : L.Player Y U Prop} {h n} (pl : Played Sum.isLeft (onBase all) 1 q d h A) (u : Sends Sum.isLeft A n) : L.Lands T A q d h n := by
    obtain ⟨a, b⟩ := ((lifts h n).1 A).2 u
    exact ⟨⟨(b pl).1.mono le_rfl le_rfl le_rfl (by omega), (b pl).2⟩, calls_mark a (by rintro (c | ⟨i, _ | x⟩ | c) <;> simp [Tell.off])⟩
  have base {α : Type} {A : L.Player Y U α} (u : L.Within A q d h n) : Played Sum.isLeft (onBase all) 1 q d h A :=
    played_mark u.1 (by rintro ((c | c) | c) <;> simp [onBase])
  have hash {α : Type} {A : L.Player Y U α} (u : L.Within A q d h n) : Played Sum.isLeft onHash 1 q d h A ∧ Sends Sum.isLeft A n :=
    ⟨played_mark u.1 (by rintro (((c | c) | c) | c) <;> simp [onHash]), u.2⟩
  have outs {α : Type} {A : L.Player Y U α} (u : L.Within A q d h n) (pk) : Counted Sum.isLeft onOut 1 q d h (A pk) :=
    ((plays _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ (played_mark u.1 (by rintro ((c | c) | c) <;> simp [onOut]))).1 pk
  have u : (U : ℝ) * 2 ^ 160 / 2 ^ 320 = U / 2 ^ 160 := by
    rw [show (2 : ℝ) ^ 320 = 2 ^ 160 * 2 ^ 160 by rw [← pow_add], mul_div_mul_right _ _ (by positivity)]
  simp only [cY, cards.1, cards.2, u] at B
  refine ⟨B.1, fun A m => ⟨lands (base m) m.2, B.2.1 A (hash m) (outs m)⟩, fun A m => ⟨?_, B.2.2.1 read A (hash m)⟩,
    fun A m => ⟨?_, B.2.2.2 read.one A (hash m) (outs m)⟩⟩
  · have := (lifts h n).2.2.1 A
    exact lands (this.2.1 (base m)) (this.2.2 m.2).1
  · have := (lifts h n).2.2.2 A
    exact lands (this.2.1 (base m)) (this.2.2 m.2).1
theorem work_le {q d : ℝ} {a b : ℝ} (h : a ≤ b) : work q d a ≤ work q d b := by unfold work; gcongr
set_option exponentiation.threshold 600 in
theorem brief_of {N ε z s} {v v' n c : ℕ} {z₀ z' s' : ℝ → ℝ} (O : L.Owned E₀ N ε) (K : L.Kept T E₀ z s v) (hn : n ≤ 2 ^ 64) (hc : n + 1 ≤ c) (hv : v ≤ v')
    (hε : ∀ q d h : ℕ, ε q d h n ≤ s' (work q d (h + c))) (hs : ∀ q d h : ℕ, s q d h n ≤ s' (work q d (h + c)))
    (hz : ∀ q d h h' : ℕ, h' ≤ h + v' → z q d h' n ≤ z₀ (work q d (h + v')))
    (sum : ∀ W, 0 ≤ W → z₀ W + √(W / 2 ^ 128) / 2 + 3 / 2 ^ 97 ≤ z' W) : L.Brief T E₀ N n v' c z' s' := by
  intro Y _ _ U q d h hY hU P E t W₀ W
  have K := K Y U q d h n hY
  have n' : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have U' : (U : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hU
  have c' : (n : ℝ) + 1 ≤ c := by exact_mod_cast hc
  have W0 : 0 ≤ W := work_nonneg ..
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have U0 : (0 : ℝ) ≤ U := U.cast_nonneg
  have r0 := Real.sqrt_nonneg (W₀ / 2 ^ 128)
  have V0 : 0 ≤ W₀ := work_nonneg ..
  have v0 : (0 : ℝ) ≤ v' := v'.cast_nonneg
  have sm := sum W₀ V0
  have up {A : L.Player Y U Prop} {m} (l : L.Lands T A q d (h + (2 + v)) m) : L.Lands T A q d (h + (2 + v')) m :=
    ⟨⟨l.1.1.mono le_rfl le_rfl le_rfl (by omega), l.1.2⟩, l.2⟩
  have w₁ : work q d (h + n + 1) ≤ W := work_le (by linarith)
  have w₂ : work q d (h + n) ≤ W := work_le (by linarith)
  have nU : (n : ℝ) * U ≤ 2 ^ 64 * 2 ^ 29 := by gcongr
  refine ⟨fun A sh ct => ?_, fun N' B' β A p p0 sh ct => ?_, K.1, fun A m => ⟨(K.2.1 A m).1, ?_⟩, fun A m => ⟨up (K.2.2.1 A m).1, ?_⟩,
    fun A m => ⟨up (K.2.2.2 A m).1, ?_⟩⟩
  · have := (O Y q d h n).1 A sh ct
    exact ⟨this.1, fun p => (this.2.1 p).trans (add_le_add (hε ..) le_rfl), this.2.2.trans (add_le_add (hε ..) le_rfl)⟩
  · have := (O Y q d h n).2 N' B' β A p sh ct
    refine ⟨this.1, fun j x D a b => (this.2.1 j x D a b).trans (add_le_add (add_le_add ?_ (hε ..)) le_rfl), fun m k i D η η0 a b =>
      (this.2.2 m k i D η a b).trans (add_le_add (add_le_add (add_le_add le_rfl ?_) (hε ..)) le_rfl)⟩ <;> gcongr
  · have a := (K.2.1 A m).2
    have b := hz q d h h (Nat.le_add_right ..)
    have e : √(work q d h * (U / 2 ^ 320)) ≤ √(W₀ / 2 ^ 128) / 2 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num), ← Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num), div_div,
        div_eq_mul_one_div W₀]
      exact Real.sqrt_le_sqrt (mul_le_mul (work_le (by linarith)) (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
        (by positivity) V0)
    have f : (n : ℝ) * U / 2 ^ 320 + n * U / 2 ^ 256 ≤ 3 / 2 ^ 97 := by
      have : (n : ℝ) * U / 2 ^ 320 ≤ 2 ^ 64 * 2 ^ 29 / 2 ^ 320 := by gcongr
      have : (n : ℝ) * U / 2 ^ 256 ≤ 2 ^ 64 * 2 ^ 29 / 2 ^ 256 := by gcongr
      norm_num at *; linarith
    linarith
  · have a := (K.2.2.1 A m).2
    have b := hz q d h (h + v) (by omega)
    have e := hs q d h
    have f : (U : ℝ) / 2 ^ 160 ≤ 3 / 2 ^ 97 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  · have a := (K.2.2.2 A m).2
    have b := hz q d h (h + v) (by omega)
    have e := hs q d h
    have f : ((n : ℝ) + 1) * (2 ^ 160 + U) / 2 ^ 320 ≤ 3 / 2 ^ 97 := by
      refine le_trans (b := (2 ^ 64 + 1) * (2 ^ 160 + 2 ^ 29) / 2 ^ 320) (by gcongr) (by norm_num)
    have g : work q d (h + n + 1) ^ 2 / 2 ^ 256 ≤ W ^ 2 / 2 ^ 256 := by
      have := work_nonneg q d (h + n + 1)
      gcongr
    linarith
end Vrf.Ring.QHonest
