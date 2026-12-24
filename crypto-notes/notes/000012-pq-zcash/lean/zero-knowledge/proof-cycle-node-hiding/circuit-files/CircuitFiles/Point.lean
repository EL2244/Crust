import CircuitFiles.Satisfied
import NodeHiding.LayoutFreeFold
/-! The point is close to uniform, and the public words depend only on the statement and the point. -/
open Finset Classical
noncomputable section
namespace NodeHiding.Files
open TowerField Reproofs Law HidingResults

/-- Lemma 8(b) for any point that, given κ°, u° and d°, is an injective function of the pads -/
theorem point_close {K A Z : Type} [Field K] [Finite K] [Finite A] [Nonempty A] [Finite Z] (hK : Nat.card K = 2 ^ 64) (hZ : Nat.card Z = 2 ^ 256)
    (H'' : A → Fin 4 → K) (H' : (Fin 4 → K) × (Fin 8 → K) → Z) (p : A × (Fin (4 + 8 - 1) → K) × (Fin 4 → K) × (Fin 8 → K) → A)
    (h : ∀ κ k π π' s s', H' (H'' π + k + hankel κ s, s) = H' (H'' π' + k + hankel κ s', s') →
      (p (π, κ, k, s) = p (π', κ, k, s') ↔ π = π')) : DV ((unif _).map p) (unif _) δ := by
  have ex : ∀ κ k z, ∃ g : A → A, Function.Injective g ∧ ∀ π s, H' (H'' π + k + hankel κ s, s) = z → p (π, κ, k, s) = g π := fun κ k z => by
    let f := fun x : {π // ∃ s, H' (H'' π + k + hankel κ s, s) = z} => p (x.1, κ, k, x.2.choose)
    have i : Function.Injective f := fun x y e => Subtype.ext ((h _ _ _ _ _ _ (x.2.choose_spec.trans y.2.choose_spec.symm)).mp e)
    refine ⟨(Equiv.ofInjective f i).extendSubtype, Equiv.injective _, fun π s e => ?_⟩
    rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨s, e⟩]
    exact (h _ _ _ _ _ _ (e.trans (Exists.choose_spec (⟨s, e⟩ : ∃ s, H' (H'' π + k + hankel κ s, s) = z)).symm)).mpr rfl
  choose g gi ge using ex
  have b := leaf_hiding_chi2 (hankel_univ (F := K) (a := 4) (e := 8)) (unif (Fin 8 → K)) H'
    (m := (Nat.card (Fin 8 → K) : ℝ)⁻¹) fun s => by simp
  rw [E_map] at b
  have a := (DV.bindR (unif (Fin (4 + 8 - 1) → K)) fun κ _ => DV.bindR (unif A) fun π _ =>
    DV.bindR (unif (Fin 4 → K)) fun k _ =>
      (DV.of_chi2 (leaf_ac (unif (Fin 8 → K)) H' (hankel κ) (H'' π + k))).map (g κ k · π)).mono
    (le_trans (E_congr _ fun κ => (E_congr _ fun π => E_unif_add (H'' π)
      fun v => chi2 (leafLaw (unif _) H' (hankel κ) v) (meanLaw _ _)).trans (E_const _ _)).le b)
  convert a using 1
  · refine ext_E fun f => ?_
    simp only [E_map, E_bind, E_unif_prod, leafLaw, ← fun κ k π s => ge κ k _ π s rfl]
    rw [E_comm]
  · refine ext_E fun f => ?_
    simp only [E_bind, E_map]
    have e' : ∀ κ k d, ((unif A).E fun π => f (g κ k d π)) = (unif _).E f := fun κ k d => E_unif_inj (gi κ k d) f
    simp only [E_comm (unif A) (unif (Fin 4 → K)), E_comm (unif A) (meanLaw (unif (Fin 8 → K)) H'), e', E_const]
  · rw [← delta_is hK hZ]; simp [Nat.card_pi, div_eq_mul_inv]

namespace Plan
local notation "ι" => algebraMap KK FF
variable {S : Setup KK FF} {kl : ℕ → ℕ → List ℕ} {G : ℕ → ℕ → Lc} {P : Plan} {M : ℕ → FF} {w w' : Tbl} {D D' : P.Draws}
  (h : P.ok kl G = true)
local notation "T" => P.prog S kl M
include h
theorem fix_wd : P.Fix S kl (fun _ => true) (P.src S kl M w D)
    (fun i => if i < 11 then nat D.2.1 i else if i < 15 then nat D.2.2.1 (i - 11) else nat D.2.2.2 (i - 15)) (T w D) :=
  fix_run (ok_all h).1 src_dep _
theorem draw_words (n : P.n ≠ 0) : (∀ i : Fin 11, T w D (P.κ.getD i 0) = D.2.1 i) ∧ (∀ i : Fin 4, T w D (P.k.getD i 0) = D.2.2.1 i) ∧
    ∀ i : Fin 8, T w D (P.salt.getD i 0) = D.2.2.2 i := by
  have a := (ok_all h).2.2.2.2.2.1
  simp only [drawsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, n, false_or] at a
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, -⟩, -⟩, -⟩, a⟩, -⟩, -⟩, -⟩ := a
  have k : ∀ i < 23, T w D ((P.κ ++ P.k ++ P.salt).getD i 0) = _ := fun i l => by
    obtain ⟨m, x, y, z⟩ := by_some (a i l)
    rw [fix_wd h m x rfl _ y, z, stepVal]
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have := k i (by omega)
    rwa [List.append_assoc, List.getD_append _ _ _ _ (by omega), if_pos i.2, nat_fin] at this
  · have := k (11 + i) (by omega)
    rwa [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega), l1, if_neg (by omega), if_pos (by omega),
      Nat.add_sub_cancel_left, nat_fin] at this
  · have := k (15 + i) (by omega)
    rwa [List.getD_append_right _ _ _ _ (by simp; omega), List.length_append, l1, l2, if_neg (by omega), if_neg (by omega),
      Nat.add_sub_cancel_left, nat_fin] at this
theorem pad_word {c e j} (p : P.pad c = some (e, j)) : T w D c = nat (bas.repr (nat D.1 e)) j := by
  have f := (ok_all h).2.2.2.2.2.2.2.1
  obtain ⟨l, m, rfl, -⟩ := pad_some p
  have a := (fold_at f l).1
  simp only [wrote, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at a
  obtain ⟨n, x, y, z⟩ := by_some (a.2 c m)
  rw [fix_wd h n x rfl _ y, z]; rfl
theorem pair (e : ∀ i < P.n, P.point (T w D) i = P.point (T w' D') i) (c) :
    T w D c + T w' D' c = T w D (P.ren c) + T w' D' (P.ren c) := by
  rcases q : P.pad c with _ | ⟨i, j⟩
  · simp [ren, q]
  · have f := (ok_all h).2.2.2.2.2.2.2.1
    have a := point_word (t := T w D) f q
    rw [e i (pad_some q).1, point_word f q] at a
    linear_combination a + (T w D c - T w' D' (P.ren c)) * two0 (F := KK)

theorem prog_point : DV ((unif P.Draws).map fun D (e : Fin P.n) => P.point (T w D) e) (unif _) δ := by
  by_cases n : P.n = 0
  · have : IsEmpty (Fin P.n) := n ▸ Fin.isEmpty'
    rw [show (unif P.Draws).map _ = unif _ from ext_E fun f => by
      simp only [E_map, Subsingleton.elim (α := Fin P.n → FF) _ 0, E_const]
      exact ((E_congr _ fun a => congrArg f (Subsingleton.elim a 0)).trans (E_const _ _)).symm]
    exact (DV.refl _).mono (by unfold δ; positivity)
  obtain ⟨-, -, -, -, fl, dr, -, fo, -⟩ := ok_all h
  simp only [flowOk, Bool.and_eq_true] at fl
  obtain ⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, -⟩ := fl
  simp only [drawsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, n, false_or] at dr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩, -⟩, hk⟩, -⟩, -⟩ := dr
  have mem : ∀ {l : List ℕ} {n c}, l.length = n → c ∈ l → ∃ i : Fin n, l.getD i 0 = c := fun e m => by
    obtain ⟨i, l, rfl⟩ := List.getElem_of_mem m
    exact ⟨⟨i, e ▸ l⟩, List.getD_eq_getElem _ _ l⟩
  have mem' : ∀ {l : List ℕ} {n}, l.length = n → ∀ i : Fin n, l.getD i 0 ∈ l := fun e i => by
    rw [List.getD_eq_getElem _ _ (e ▸ i.2)]; exact List.getElem_mem _
  have fr : ∀ D D' c, (P.tm c == 0) = true → T w D c = T w D' c := fun D D' c z => by
    rw [prog_free (beq_iff_eq.mp z), prog_free (beq_iff_eq.mp z)]
  have pd : ∀ D D' : P.Draws, D.1 = D'.1 → ∀ c, (P.pad c).isSome = true → T w D c = T w D' c := fun D D' e c z => by
    obtain ⟨⟨i, j⟩, z⟩ := Option.isSome_iff_exists.mp z
    rw [pad_word h z, pad_word h z, e]
  have env : ∀ D D' : P.Draws, true = true → P.Dep (P.src S kl M w D) ∧ ∀ s, (∀ e, s ≠ .pad e) → P.src S kl M w D s = P.src S kl M w D' s :=
    fun D D' _ => ⟨src_dep, fun s z => by rcases s with e | _ | _; exacts [absurd rfl (z e), rfl, rfl]⟩
  let H'' := fun π (q : Fin 4) => T w (π, 0, 0, 0) (P.a.getD q 0)
  let Y := fun D : P.Draws => (H'' D.1 + D.2.2.1 + hankel D.2.1 D.2.2.2, D.2.2.2)
  let d := fun D (q : Fin 4) => T w D (P.d.getD q 0)
  have hy : ∀ D (q : Fin 4), T w D (P.y.getD q 0) = (Y D).1 q := fun D q => by
    obtain ⟨⟨x, y⟩, z⟩ := hk q q.2
    have u := solved_holds (ok_all h).1 (fix_wd (S := S) (M := M) (w := w) (D := D) h) x
    obtain ⟨a, b, c⟩ := draw_words (S := S) (M := M) (w := w) (D := D) h n
    rw [Con.Holds, Con.lhs, y, same_ev z, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, sum_range] at u
    simp only [Function.comp, ev_cons, ev_nil, iF_kT, iK1, map_one, one_mul, add_zero, b, c, ← map_mul, ← map_add, ← map_sum,
      fun i : Fin 8 => a ⟨q + i, by omega⟩] at u
    have e := shows_eq f1 (fix_wd (S := S) (M := M) (w := w) (D := D) h) (fix_wd (D := (D.1, 0, 0, 0)) h) nofun (fun _ => rfl)
      (fun c z => (Bool.or_eq_true_iff.mp z).elim (fr _ _ c) (pd D (D.1, 0, 0, 0) rfl c)) _ (mem' l4 q)
    have u := (algebraMap KK FF).injective u
    simp only [Y, H'', Pi.add_apply, ← e, hankel, LinearMap.toAddMonoidHom_coe, AddMonoidHom.coe_coe, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Matrix.of_apply]
    linear_combination -u - (T w D (P.a.getD q 0) + D.2.2.1 q) * two0 (F := KK)
  have hd : ∀ D D', Y D = Y D' → d D = d D' := fun D D' e => funext fun q =>
    shows_eq f2 (fix_wd h) (fix_wd h) nofun (fun _ => rfl) (fun c z => (Bool.or_eq_true_iff.mp z).elim (fr _ _ c) fun z => by
      rcases List.mem_append.mp (of_decide_eq_true z) with z | z
      · obtain ⟨i, rfl⟩ := mem l5 z; rw [hy, hy, e]
      · obtain ⟨i, rfl⟩ := mem l3 z; rw [(draw_words h n).2.2, (draw_words h n).2.2]; exact congrFun (congrArg Prod.snd e) i) _ (mem' l6 q)
  obtain ⟨H', e'⟩ : ∃ H' : _ → Fin 4 → KK, d = H' ∘ Y := (Function.factorsThrough_iff _).mp hd
  have : Finite KK := Finite.of_equiv _ S.bits.toEquiv.symm
  refine point_close (words_card S) (by rw [Nat.card_fun, words_card S, Nat.card_fin, ← pow_mul]) H'' H' _ fun κ k π π' s s' e => ?_
  have de : d (π, κ, k, s) = d (π', κ, k, s') := by rw [e']; exact e
  have key : ∀ c, (P.tm c == 0 || decide (c ∈ P.κ ++ P.k ++ P.d)) = true → T w (π, κ, k, s) c = T w (π', κ, k, s') c := fun c z =>
    (Bool.or_eq_true_iff.mp z).elim (fr _ _ c) fun z => by
      simp only [List.mem_append, decide_eq_true_eq] at z
      rcases z with (z | z) | z
      · obtain ⟨i, rfl⟩ := mem l1 z; rw [(draw_words h n).1, (draw_words h n).1]
      · obtain ⟨i, rfl⟩ := mem l2 z; rw [(draw_words h n).2.1, (draw_words h n).2.1]
      · obtain ⟨i, rfl⟩ := mem l6 z; exact congrFun de i
  have ch : ∀ i < P.n, ∀ c ∈ P.ch i, c ∈ P.chs := fun i l c m => List.mem_flatMap.mpr ⟨i, List.mem_range.mpr l, m⟩
  constructor
  · intro q
    have pr := pair h fun i l => congrFun q ⟨i, l⟩
    have k4 := shows_eq f4 (fix_wd h) (fix_wd h) (env _ _) pr key
    funext i
    obtain ⟨a, b, c, a', b', c', -, v, x, y, z, x', y', z'⟩ := three fo i.2
    have g : ∀ {c j}, P.pad c = some ((i : ℕ), j) → P.ren c ∈ P.ch i → nat (bas.repr (π i)) j = nat (bas.repr (π' i)) j := fun {c _} p m => by
      have := pr c
      rwa [k4 _ (ch _ i.2 _ m), CharTwo.add_self_eq_zero, CharTwo.add_eq_zero, pad_word h p, pad_word h p, nat_fin, nat_fin] at this
    refine bas.repr.injective (Finsupp.ext fun j => ?_)
    fin_cases j
    exacts [g x (by simp [*]), g y (by simp [*]), g z (by simp [*])]
  · rintro rfl
    have k3 := shows_eq f3 (fix_wd h) (fix_wd h) (env _ _) (fun _ => rfl)
      fun c z => (Bool.or_eq_true_iff.mp z).elim (key c) (pd (π, κ, k, s) (π, κ, k, s') rfl c)
    funext i
    obtain ⟨a, b, c, a', b', c', u, v, x, y, z, -⟩ := three fo i.2
    have g := fun c m => k3 c (ch _ i.2 c m)
    simp only [point, pt, u, v, ev_app, ev_tri, pad_word h x, pad_word h y, pad_word h z, g a' (by simp [v]), g b' (by simp [v]),
      g c' (by simp [v])]

theorem prog_pub (v : w 168 = 1) (v' : w' 168 = 1) (st : P.st.map w = P.st.map w')
    (e : ∀ i < P.n, P.point (T w D) i = P.point (T w' D') i) :
    pub (T w D) = pub (T w' D') ∧ P.acc.map (T w D) = P.acc.map (T w' D') := by
  obtain ⟨-, -, -, sh, fl, dr, -, fo, -⟩ := ok_all h
  simp only [flowOk, Bool.and_eq_true] at fl
  simp only [drawsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at dr
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at sh
  simp only [foldOk, wrote, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at fo
  suffices k : ∀ c ∈ List.range' 168 8 ++ P.acc, T w D c = T w' D' c from
    ⟨funext fun i => k _ (List.mem_append_left _ (List.mem_range'_1.mpr (by omega))),
      List.map_congr_left fun c m => k c (List.mem_append_right _ m)⟩
  refine shows_eq fl.2 (fix_wd h) (fix_wd h) nofun (pair h e) fun c z => ?_
  rcases List.mem_append.mp (of_decide_eq_true z) with z | z
  · rcases List.mem_cons.mp z with rfl | z
    · rw [prog_free sh.1, prog_free sh.1, v, v']
    · rw [prog_free (dr.2 c z), prog_free (dr.2 c z), List.map_inj_left.mp st c z]
  · obtain ⟨n, x, y, z⟩ := by_some (fo.1.2.2 c z)
    rw [fix_wd h n x rfl _ y, fix_wd h n x rfl _ y, z]
    simp only [stepVal, src, ext_cg e]
end Plan
end NodeHiding.Files
