import Seal.KappaAtEntries
/-! Any verifier built to the sizes of an entry (any codes, bases, draws, column formats) is a tower and carries the listed bits. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace Seal
open PolyMultLevels FoldTowerTests BlockRowFolds StageTowerChecks
variable {B F F' St J Pos Col : Type} [Field B] [Fintype B] [Field F] [Fintype F] [Algebra B F] [Inhabited Col]
variable (B) in
/-- The levels l below top. Labels are no part of the verifier: S takes them from a stream. -/
inductive Built (top : Lv) : List (Lv × AdI) → (Y : Type) → ((ℕ → ℝ≥0) → Stage F Y × IStage Pos Col F Y) → Prop
  | last (L : Last B F) (a : L.c = 4 ∧ L.d + 1 = top.k ∧ L.w = top.w ∧ L.p = top.np ∧ L.H = top.H ∧ L.R = top.R ∧ L.ν = top.lm ∧
        2 ^ 128 - 2 ^ 64 ≤ #L.Z) (D : Finset B) (hn : #D = top.n) {Ω : Type} [Fintype Ω] (draw : Ω → B)
      (hp : ∀ y, Pr (fun o => draw o = y) ≤ 1 / top.n + 1 / 2 ^ 64) (pos rd) :
      Built top [] _ fun ε => (L.stage D top.A 13 (ε 0) (ε 1) (ε 2) (ε 3) fun (q : Fin top.t → Ω) i => draw (q i),
        ilast L D top.A 13 (ε 0) (ε 1) (ε 2) (ε 3) (fun (q : Fin top.t → Ω) i => draw (q i)) pos rd)
  | inner (v : Lv × AdI) (l : Lvl B F) (a : l.ν = v.1.lm ∧ l.μ = 2 ^ v.1.lm ∧ l.H = v.1.H ∧ l.e = 9 ∧ l.τ' = v.1.t3 ∧
        l.c.ν = (v.1.inner v.2).lc ∧ l.c.n = v.1.n ∧ 2 ^ 128 - 2 ^ 64 ≤ #l.Z) {Ω J Y : Type} [Fintype Ω] [Fintype J] [Fintype Y]
      (draw : Ω → B) (hp : ∀ y, Pr (fun o => draw o = y) ≤ 1 / v.1.n + 1 / 2 ^ 64) (e : Basis J B F) (es : J → F)
      (hes : ∀ j j', Algebra.trace B F (es j * e j') = if j' = j then 1 else 0) (bas : J → Y → B[X])
      (hb : ∀ j x, (bas j x).degree < l.N₁) (pos rd) {r S} (h : Built top r Y S) :
      Built top (v :: r) _ fun ε => (l.stage v.1.a 2 (id : l.c.Pts 7 (3 + 1) → _) (ε 0) (ε 1) (ε 2) (ε 3) (ε 4)
          (fun (q : Fin v.1.t → Ω) i => draw (q i)) es bas (S fun i => ε (i + 5)).1,
        iinner l v.1.a 2 (id : l.c.Pts 7 (3 + 1) → _) (ε 0) (ε 1) (ε 2) (ε 3) (ε 4)
          (fun (q : Fin v.1.t → Ω) i => draw (q i)) es bas pos rd (S fun i => ε (i + 5)).2)
theorem Built.impl {top l Y} {S : (ℕ → ℝ≥0) → Stage F Y × IStage Pos Col F Y} (h : Built B top l Y S) :
    ∀ ε, Impl B Y (S ε).1 (S ε).2 := by
  induction h with
  | last => exact fun _ => .last ..
  | inner _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact fun _ => .inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ih _)
variable (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 128)
include hB hF
theorem inner_errs {Ω : Type} [Fintype Ω] (draw : Ω → B) {v : Lv} {d : AdI} (H : (v.inner d).Holds) (l : Lvl B F)
    (a2 : l.μ = 2 ^ v.lm) (a3 : l.H = v.H) (a4 : l.e = 9) (a5 : l.τ' = v.t3) (a6 : l.c.ν = (v.inner d).lc) (a7 : l.c.n = v.n)
    (a8 : 2 ^ 128 - 2 ^ 64 ≤ #l.Z) (hp : ∀ y, Pr (fun o => draw o = y) ≤ 1 / v.n + 1 / 2 ^ 64) {J Y : Type} [Fintype J]
    [Fintype Y] (e : Basis J B F) (es : J → F) (hes : ∀ j j', Algebra.trace B F (es j * e j') = if j' = j then 1 else 0)
    (bas : J → Y → B[X]) (hb : ∀ j x, (bas j x).degree < l.N₁) {up : Stage F Y} (hup : Tower B F Y up) : ∃ εs εf εχ ε₈ εq,
      Tower B F _ (l.stage v.a 2 (id : l.c.Pts 7 (3 + 1) → _) εs εf εχ ε₈ εq (fun (q : Fin v.t → Ω) i => draw (q i)) es bas up) ∧
      εs ≤ 2 ^ v.gf / 2 ^ 133 ∧ εf + εχ + 2 / Fintype.card F ≤ 2 ^ v.gf / 2 ^ 133 ∧ ε₈ ≤ 2 ^ v.gz / 2 ^ 133 ∧
      εq + 1 / Fintype.card F ≤ 2 ^ v.gq / 2 ^ 133 := by
  have h4 := rank4 hB hF
  have hk : l.c.k = 2 ^ v.lm * v.H := by rw [l.hk, a2, a3]
  have p1 : (0 : ℝ≥0) < d.e1 / 2 ^ 150 := by have : 0 < d.e1 := H.fits.2.2.1; positivity
  have p2 : (0 : ℝ≥0) < d.e2 / 2 ^ 150 := by have : 0 < d.e2 := H.fits.2.2.2.1; positivity
  refine ⟨_, _, _, _, _, Tower.inner l (κ := (v.inner d).κ) (As := v.A) (j := v.j) (j₁ := d.j₁) (D := v.gg) id
    (by rw [LRow.κ, ← a6, ← hF]; exact l.c.kills_uniform) (by norm_num) a8 p1 p2
    (by rw [hB, hF, h4, hk, a2, a4, a7]; exact H.cond) _ (near_q draw hp v.t v.A) h4 e es hes bas hb hup,
    ?_, ?_, ?_, ?_⟩
  · rw [hF, hk, a7]; exact H.samples
  · rw [hF, h4, hk, a2, a4, a5, a7, Nat.cast_pow, Nat.cast_ofNat]; exact H.folds
  · rw [hF, h4, a3, a5]; exact H.late
  · rw [hF, Nat.cast_pow, Nat.cast_ofNat]; exact H.points

theorem last_errs {Ω : Type} [Fintype Ω] (draw : Ω → B) {v : Lv} {d : AdL} (H : (v.last d).Holds) (L : Last B F) (a1 : L.c = 4)
    (a2 : L.d + 1 = v.k) (a3 : L.w = v.w) (a4 : L.p = v.np) (a5 : L.H = v.H) (a6 : 2 ^ 128 - 2 ^ 64 ≤ #L.Z) (Dom₀ : Finset B)
    (hn : #Dom₀ = v.n) (hp : ∀ y, Pr (fun o => draw o = y) ≤ 1 / v.n + 1 / 2 ^ 64) : ∃ ε₁ εζ εγ εq,
      Tower B F _ (L.stage Dom₀ v.A 13 ε₁ εζ εγ εq fun (q : Fin v.t → Ω) i => draw (q i)) ∧ ε₁ ≤ 2 ^ 10 / 2 ^ 133 ∧
      εζ ≤ 2 ^ v.gz / 2 ^ 133 ∧ εγ ≤ 2 ^ 10 / 2 ^ 133 ∧ εq ≤ 2 ^ v.gq / 2 ^ 133 := by
  have k := fun D (hD : D ⊆ Dom₀) U => BlockRowFolds.last_row H hB L a1 (by show _ = v.k - 1; omega) a3 a4 (by omega) D
    (hn ▸ card_le_card hD : #D ≤ v.n) U
  have p0 : (0 : ℝ) ≤ ProjQuotientTest.dy (v.last d).ρ.tγ := by unfold ProjQuotientTest.dy; positivity
  refine ⟨_, _, _, _, Tower.last L Dom₀ (r := d.r) (εγ := ⟨_, p0⟩) (ε₁ := 2 ^ 10 / 2 ^ 133) (εγ' := 2 ^ 10 / 2 ^ 133) _ (by omega)
    (by norm_num) (k _ Subset.rfl 0).1 (k _ Subset.rfl 0).2.1 (fun D hD U => ProjQuotientTest.Names.mono (k D hD U).2.2 ?_ le_rfl) ?_
    (near_q draw hp v.t v.A), le_rfl, ?_, le_rfl, ?_⟩
  · simpa [Lv.last] using (Rat.cast_le (K := ℝ)).2 H.samples
  · rw [hB, hn]; exact H.gamma.trans_eq (by simp [Lv.last])
  · have z := (Rat.cast_le (K := ℝ)).2 H.zeta
    have h0 : 0 < L.H := Nat.pos_of_mul_pos_left (L.d.succ_pos.trans_eq L.hk)
    have z6 : ((2 ^ 128 - 2 ^ 64 : ℕ) : ℝ) ≤ #L.Z := by exact_mod_cast a6
    rw [← NNReal.coe_le_coe, show L.H - 1 + 3 = v.H + 2 by omega]
    simp only [Lv.last] at z
    push_cast at z z6 ⊢
    exact le_trans (by gcongr; norm_num at z6 ⊢; exact z6) z
  · have z := (Rat.cast_le (K := ℝ)).2 H.points
    rw [← NNReal.coe_le_coe]
    simp only [Lv.last] at z
    generalize v.A - 1 = a at z ⊢
    push_cast at z ⊢
    exact z

theorem Built.sound {top d l Y} {S : (ℕ → ℝ≥0) → Stage F Y × IStage Pos Col F Y} (H : (Lv.last top d).Holds)
    (g : top.gf = 10 ∧ top.gg = 10) (h : Built B top l Y S) : (∀ v ∈ l, (v.1.inner v.2).Holds) → ∃ ε, Tower B F Y (S ε).1 ∧
      ∀ j cl bc, IGr 133 cl bc → IGr 133 ((S ε).2 j cl) ((low l top).gf :: (bc ++ bits top l)) := by
  have h1 := one_q hF
  induction h with
  | last L a D hn draw hp =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := a
    obtain ⟨x, y, z, u, t, a, b, c, e⟩ := last_errs hB hF draw H L a1 a2 a3 a4 a5 a8 D hn hp
    refine fun _ => ⟨fun | 0 => x | 1 => y | 2 => z | _ => u, t, fun _ _ _ h => ⟨_, _, rfl, g.1 ▸ a, fun _ _ => ?_⟩⟩
    rw [bits, ← a6, ← a7, g.2]
    exact IGr.bind (fun _ => IGr.bind (fun _ => IGr.bind (fun _ _ => ⟨_, _, rfl, b, fun _ _ => ⟨_, _, rfl, c, fun _ _ =>
      ⟨_, _, rfl, e, fun _ => (igr_read _ _).map _⟩⟩⟩) (gr_cube h1 _ _ _).lift) (gr_cube h1 _ _ _).lift) h
  | inner v l a draw hp e es hes bas hb _ _ _ ih =>
    intro hs
    obtain ⟨ε, t, k⟩ := ih fun v hv => hs v (List.mem_cons_of_mem _ hv)
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := a
    obtain ⟨x, y, z, u, w, t', a, b, c, q⟩ := inner_errs hB hF draw (hs v List.mem_cons_self) l a2 a3 a4 a5 a6 a7 a8 hp e es hes bas hb t
    refine ⟨fun | 0 => x | 1 => y | 2 => z | 3 => u | 4 => w | i + 5 => ε i, t', fun _ _ _ h => ⟨_, _, rfl, a, fun _ _ => ?_⟩⟩
    rw [bits, ← a1]
    exact IGr.bind (fun _ => IGr.bind (fun _ => (k _ (.coin _ _ _) (_ :: _) ⟨_, _, rfl, q, fun _ => IGr.bind (fun _ =>
      (gr_switch h1 _ _ _ _).lift.map _) (igr_read _ _)⟩).map _) (gr_run h1 l b c _ _ _ _ _).lift) h
variable [Algebra F2 F] [Field F'] [Fintype F'] [Algebra F2 F'] [Fintype St] [Fintype J]
/-- A verifier built to a listed entry, with any plan and places, is a tower whose coins carry the listed bits
(ground_of then gives the premise of kappa). -/
theorem Built.lst {x : Ent} (hx : x ∈ ents) {Y : Type} [Fintype Y] {S : (ℕ → ℝ≥0) → Stage F Y × IStage Pos Col F Y}
    (h : Built B x.top x.ins Y S) (es : J → F) {l : ℕ} (T : Plan F F' St l) (hD : T.D ≤ 32) {bd}
    (hb : ∀ c, (T.prog c).ds.flatMap (Depth.bits (T.prog c).us 5 (T.prog c).n) = bd) (loc : Cube l × St → Option (Y × J)) :
    ∃ ε, Tower B F Y (S ε).1 ∧ Impl B Y (S ε).1 (S ε).2 ∧
      IGr 133 ((S ε).2 0 (.lift (T.front 7 es loc))) (x.lv0.gf :: (T.bits 5 7 bd ++ bits x.top x.ins)) :=
  have H := ents_hold x hx
  (h.sound hB hF H.last ⟨H.shape.2.2.1.1, H.shape.2.2.1.2.1⟩ H.inner).imp fun ε k =>
    ⟨k.1, h.impl ε, k.2 _ _ _ (gr_front (one_q hF) T hD hb 7 es loc).lift⟩
end Seal
