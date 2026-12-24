import MaskedHiding.SourceSaltTreeDefs
import MaskedHiding.WitnessIndistinguishable
import Reproof.TreeSaltCompiled
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

theorem play_sd {Pt Val Rq Rc Out σ : Type} (h : Pt → Val) {O : σ → Rq → Law (Rc × σ)}
    {O' : Unit → Rq → Law (Rc × Unit)} {ε : ℝ} (h0 : 0 ≤ ε)
    (hO : ∀ s q (g : Rc → ℝ), (∀ r, 0 ≤ g r) → (∀ r, g r ≤ 1) →
      |((O s q).E fun a => g a.1) - (O' () q).E fun a => g a.1| ≤ ε)
    (f : Out → ℝ) (f0 : ∀ o, 0 ≤ f o) (f1 : ∀ o, f o ≤ 1) (A : Adv Pt Val Rq Rc Out) : ∀ (n : ℕ) s, A.Reqs n →
    |(A.play (fun _ => h) O s).E f - (A.play (fun _ => h) O' ()).E f| ≤ n * ε := by
  induction A with
  | done o => intro n s _; simp [Adv.play, Adv.playS]; positivity
  | call x k ih => exact fun n s hn => ih _ n s (hn _)
  | req q k ih =>
    intro n s hn
    have a := hO s q (fun r => ((k r).play (fun _ => h) O' ()).E f) (fun _ => E_nonneg _ f0) fun _ => E_le _ f1
    have b := (O s q).E_le fun a => (abs_le.mp (ih a.1 _ a.2 (hn.2 _))).2
    have c := (O s q).E_mono fun a => (abs_le.mp (ih a.1 _ a.2 (hn.2 _))).1
    rw [Nat.cast_pred hn.1] at b c
    simp only [Adv.play, Adv.playS, E_map, E_bind, E_sub, E_const] at a b c ⊢
    have := abs_le.mp a
    exact abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩

section loops
variable {τ An Y : Type} {F F' : τ → List An → τ × Option An} {ok : List An → Prop} {op : List An → Y} {n1 : ℕ}
  (h2 : ∀ a as, n1 ≤ as.length → op (a :: as) = op as)
include h2
theorem loop_stay : ∀ k t as, n1 ≤ as.length → op (loop F ok k t as).2.1 = op as
  | 0, _, _, _ => rfl
  | k + 1, t, as, l => by
    simp only [loop]
    rcases (F t as).2 with _ | a
    · rfl
    simp only [Option.elim_some]
    split_ifs
    · rw [loop_stay k _ _ (by simp; omega), h2 a as l]
    · rfl
theorem loop_op (h1 : ∀ t as, as.length < n1 → F t as = F' t as) :
    ∀ k t as, op (loop F ok k t as).2.1 = op (loop F' ok k t as).2.1
  | 0, _, _ => rfl
  | k + 1, t, as => by
    by_cases l : as.length < n1
    · simp only [loop, ← h1 t as l]
      rcases (F t as).2 with _ | a
      · rfl
      simp only [Option.elim_some]
      split_ifs
      · exact loop_op h1 k _ _
      · rfl
    · rw [loop_stay h2 _ _ _ (by omega), loop_stay h2 _ _ _ (by omega)]
theorem loop_same (h1 : ∀ t as, as.length < n1 → F t as = F' t as) {J} (h3 : ∀ t as, op as = J → F t as = F' t as) :
    ∀ k t as, op (loop F ok k t as).2.1 = J → loop F ok k t as = loop F' ok k t as
  | 0, _, _, _ => rfl
  | k + 1, t, as, e => by
    have : F t as = F' t as := by
      by_cases l : as.length < n1
      · exact h1 t as l
      · exact h3 t as (by rw [← e, loop_stay h2 _ _ _ (by omega)])
    simp only [loop, ← this] at e ⊢
    revert e
    rcases (F t as).2 with _ | a
    · exact fun _ => rfl
    simp only [Option.elim_some]
    split_ifs
    · exact loop_same h1 h3 k _ _
    · exact fun _ => rfl
end loops

theorem fed_length {Msg C : Type} (P : List C → Msg) : ∀ c, (fed P c).length = c.length
  | [] => rfl
  | _ :: c => by simp [fed, fed_length P c]

theorem fed_last {Msg C : Type} (P : List C → Msg) : ∀ c, (P c :: fed P c).getLast? = some (P [])
  | [] => rfl
  | _ :: c => by rw [fed, List.getLast?_cons_cons]; exact fed_last P c

variable {W Ω Msg Val Nn Sn St Wd A V Z Rc B L τ : Type} {Nd : ℕ → Type} [AddCommGroup A] [AddCommGroup V]
  [AddCommGroup L] [LinearOrder Nn] [Fintype (Nd 0)] {I : Iop W Ω Msg Val Nn Sn St (Nd 0) A V}
  {K : Hsh Msg Val Nn St Wd (Nd 0) A V Z Rc} {G : Forest Nd B L V Z} {n1 t : ℕ}
  {rt : (V →+ A) → Option Msg → (Nd G.i₀ → Z) → Z}

section
omit [AddCommGroup V] [Fintype (Nd 0)]
variable (G) (lf : Nd 0 → V → Z) (r : (Nd G.i₀ → Z) → Z)
theorem dg_keyed (s) : ∀ i n, ({G with leaf := lf, root := r}).dg s i n = G.up (fun n => lf n (s n)) i n
  | 0, _ => rfl
  | i + 1, n => by simp only [Forest.dg, Forest.up, dg_keyed s i]
theorem path_keyed (J) : ∀ i n, ({G with leaf := lf, root := r}).Path J i n ↔ G.Path J i n
  | 0, _ => Iff.rfl
  | i + 1, n => by simp only [Forest.Path, path_keyed J i]
theorem expand_keyed : ∀ i σ lab, ({G with leaf := lf, root := r}).expand i σ lab = G.expand i σ lab
  | 0, _, _ => rfl
  | i + 1, _, _ => by simp only [Forest.expand, expand_keyed i]
theorem seed_keyed [Finite B] [Finite L] : ∀ i, ({G with leaf := lf, root := r}).seed i = G.seed i
  | 0 => rfl
  | i + 1 => by simp only [Forest.seed, seed_keyed i]
theorem gen_keyed [Finite B] [Finite L] : ({G with leaf := lf, root := r}).gen = G.gen := by
  simp only [Forest.gen, seed_keyed, expand_keyed]
end

theorem Treed.factor (h : Treed I K G rt n1 t) (P : Prover Ω Msg Val (Nd 0) A) {w} (hP : P = I.P w) (Gf) (t0 : τ) (T ω) :
    ∃ (lf : Nd 0 → V → Z) (r : (Nd G.i₀ → Z) → Z) (Jf : Z → Finset (Nd 0)) (res : _ → Rc × τ), (∀ d, (Jf d).card ≤ t) ∧
      ∀ s, det I K P Gf t0 T ω s = res (({G with leaf := lf, root := r}).seen Jf s) := by
  let lf : Nd 0 → V → Z := fun j s => K.h j (P.col ω j + T s, s)
  let r := rt T (some (P.msg ω []))
  have hr : ∀ cs {d d'}, rootOf G r d = rootOf G r d' →
      rootOf G (rt T (P.view ω cs).getLast?) d = rootOf G (rt T (P.view ω cs).getLast?) d' :=
    fun cs _ _ e => by rw [Prover.view, fed_last]; exact e
  let F := fun (s : Nd 0 → V) (t : τ) (as : List (Nn × Val)) => Gf t as (pt I K T (fun j => lf j (s j))
    (fun ms j => (I.opens ms j).map fun _ => s j) (P.view ω (as.map Prod.snd)) as)
  let op := fun as : List (Nn × Val) => I.opened (P.view ω (as.map Prod.snd))
  let fin := fun s => op (loop (F s) (fun as => I.go (as.map Prod.snd)) I.n t0 []).2.1
  have h2 : ∀ a as, n1 ≤ as.length → op (a :: as) = op as := fun a as l =>
    by subst hP; exact h.once w ω _ _ (by simpa using l)
  have h1 : ∀ s s', rootOf G r (fun j => lf j (s j)) = rootOf G r (fun j => lf j (s' j)) →
      ∀ t as, as.length < n1 → F s t as = F s' t as := fun s s' e t as l => by
    simp only [F, pt]; rw [h.early _ _ _ _ _ _ (by simp [Prover.view, fed_length]; omega) (hr _ e)]
  let Jf : Z → Finset (Nd 0) := fun z =>
    if e : ∃ s : Nd 0 → V, rootOf G r (fun j => lf j (s j)) = z then fin e.choose else ∅
  have hJ : ∀ s, Jf (rootOf G r fun j => lf j (s j)) = fin s := fun s => by
    have e : ∃ s' : Nd 0 → V, rootOf G r (fun j => lf j (s' j)) = rootOf G r fun j => lf j (s j) := ⟨s, rfl⟩
    simp only [Jf, dif_pos e]
    exact loop_op h2 (h1 _ _ e.choose_spec) _ _ _
  have sn : ∀ s, ({G with leaf := lf, root := r}).seen Jf s = (rootOf G r fun j => lf j (s j),
      fun n => if n ∈ fin s then some (s n) else none, sides G (fun j => lf j (s j)) (fin s)) := fun s => by
    have u : ∀ i, ({G with leaf := lf, root := r}).dg s i = G.up (fun n => lf n (s n)) i := fun i => funext (dg_keyed G lf r s i)
    have sd : ∀ J i n, ({G with leaf := lf, root := r}).Side J i n ↔ G.Side J i n := fun J i n => by
      simp only [Forest.Side, path_keyed]
    rw [← hJ]; simp only [Forest.seen, Forest.shown, u, sd]; rfl
  have ft : (det I K P Gf t0 T ω).FactorsThrough (({G with leaf := lf, root := r}).seen Jf) := fun s s' e => by
    rw [sn, sn] at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨e2, e3⟩ := Prod.mk.inj e2
    have ef : fin s' = fin s := by rw [← hJ, ← hJ, e1]
    rw [ef] at e2 e3
    have so : ∀ ms, I.opened ms = fin s → (fun j => (I.opens ms j).map fun _ => s j)
        = fun j => (I.opens ms j).map fun _ => s' j := fun ms k => funext fun j => by
      cases y : I.opens ms j with
      | none => rfl
      | some a =>
        have m : j ∈ fin s := k ▸ by simp [Iop.opened, y]
        have := congrFun e2 j
        simpa [m] using this
    have l := loop_same (ok := fun as => I.go (as.map Prod.snd)) h2 (h1 s s' e1) (J := fin s) (fun t as k => by
      simp only [F, pt]; rw [so _ k, (h.late _ _ _ _ _ (hr _ e1) (by rw [show I.opened _ = _ from k]; exact e3)).1]) I.n t0 [] rfl
    show (K.out (T, _, P.view ω ((loop (F s) _ I.n t0 []).2.1.map _), (loop (F s) _ I.n t0 []).2.1, (loop (F s) _ I.n t0 []).2.2,
      fun j => (I.opens (P.view ω ((loop (F s) _ I.n t0 []).2.1.map _)) j).map _), (loop (F s) _ I.n t0 []).1)
      = (K.out (T, _, P.view ω ((loop (F s') _ I.n t0 []).2.1.map _), (loop (F s') _ I.n t0 []).2.1, (loop (F s') _ I.n t0 []).2.2,
      fun j => (I.opens (P.view ω ((loop (F s') _ I.n t0 []).2.1.map _)) j).map _), (loop (F s') _ I.n t0 []).1)
    rw [← l, so _ rfl, (h.late _ _ _ _ _ (hr _ e1) e3).2]
  refine ⟨lf, r, Jf, Function.extend _ _ fun _ => det I K P Gf t0 T ω 0, fun d => ?_, fun s => (ft.extend_apply _ s).symm⟩
  simp only [Jf]; split_ifs
  · subst hP; exact h.few w ω _
  · simp

theorem Treed.dv [∀ i, Finite (Nd i)] [Finite B] [Nonempty B] [Finite L] [Finite V] [Finite Z]
    (h : Treed I K G rt n1 t) (hG : G.OK t) (hs : I.salt = unif V) (O w) :
    DV (prvS I K G.gen O w) (prv I K O w) (Nat.card (Nd 0) * (Nat.card Z ^ 2 / Nat.card L)) := by
  rw [prv, attempt, hs, pi_unif]
  refine DV.mono (DV.bindR _ fun T _ => DV.bindR _
    (e := fun _ => Nat.card (Nd 0) * (Nat.card Z ^ 2 / Nat.card L)) fun ω _ => ?_) (by simp)
  obtain ⟨lf, r, Jf, res, a, b⟩ := h.factor (I.P w) rfl (fun t as x => (t, I.search as (O x))) () T ω
  rw [funext b]
  have := fun i => Fintype.ofFinite (Nd i); have := Fintype.ofFinite B
  have := (({G with leaf := lf, root := r}).forest_bound hG.cut hG.key (by simpa using hG.pool) (by simpa using hG.top)
    Jf a).map res
  rw [gen_keyed, Reproofs.map_map, Reproofs.map_map, ← Nat.card_eq_fintype_card] at this
  exact this
end MaskedHiding
