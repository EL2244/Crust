import TowerZeroKnowledge.WireTail
import TowerZeroKnowledge.AbortedRuns
import TowerZeroKnowledge.SealedTreeCosets
/-! Zero knowledge with coset leaves for the prover that the verifier of NL.sound accepts, under any leaf hashes and any strategy. The view is the cut trace: aborted runs show their words too. -/
open Finset Classical Polynomial HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT CosetLeafHiding
variable {F K Sd Q Msg Cell S : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype F] [CharP K 2] [Fintype Sd] [Fintype Q]
local notation "ι" => algebraMap F K
theorem rr_msgs {ch : ℕ → Cell → Option K} {R : Rad K} {α κ : Type} {s : Finset α} {G : α → (κ → K) → K} {d p} (St) : ∀ ms u t v l h o, play St (rrP ch R s G d p ms u t v l) h = some o → o.1.length = h.length + 2 * ms.length
  | [], _, _, _, _, _, _, e => by cases e; rfl
  | _ :: ms, _, _, _, _, _, _, e => by
    simp only [rrP, sendK, play, play_chal, play_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_, _, a, e, y⟩ := e; cases y; rw [rr_msgs St ms _ _ _ _ _ _ e]; simp; omega
namespace SP
variable (P : SP F K Sd Q Msg Cell S) (N : NL F K Cell)
/-- a column: w symbols and the value of U0 -/
abbrev Col := (Fin P.w → F) × P.kk
noncomputable def encC (m : P.Col) : List K := vec P.w (fun i => ι (ex0 m.1 i)) ++ [(m.2 : K)]
noncomputable def colM (f : ℕ → ℕ → F) (u : ℕ → P.kk) (x : F) : P.Col :=
  (fun i => (cmb P.B N.kd (f i)).eval x, if h : (cmb P.BK P.K1 (u ·)).eval (ι x) ∈ P.kk then ⟨_, h⟩ else 0)
/-- the positions of a released run (good coins): the coin before the last eleven words -/
noncomputable def pos (G : (ℕ → Cell) → Prop) (St : List (List K) → Cell) (l : List (List K)) : Option Q := if G fun n => St (l.take n) then (P.qch (St (l.take (l.length - 11)))).map (·.1) else none
noncomputable def opn (st : Fin P.n → Fin P.t) (G : (ℕ → Cell) → Prop) (St : List (List K) → Cell) (v : List (List K)) (x : Fin P.n) : Bool := ∃ q, P.pos G St v = some q ∧ P.ps q (st x) = x
noncomputable def ans (v : List (List K)) : Fin P.t → P.Col := epsilon fun c => v.getLast? = some (List.ofFn fun j => P.encC (c j)).flatten
abbrev Mk := N.Om P.w (Fin P.K1 → P.kk)
variable (o : K) (J1 : Finset (ℕ × ℕ)) (J2 : Finset ℕ) (enc : List K → Msg) (dK : Msg → ℕ → K) (eG eF : List K → Msg) (eS : List K → S) (mk : ℕ → ℕ → Prop) (st : Fin P.n → Fin P.t)
noncomputable def leaf (W : ℕ → ℕ → F) (U : ℕ → P.kk) (ω : P.Mk N) (x : Fin P.n) : P.Col := P.colM N (N.tab mk W ω) (U + ex0 ω.2) (P.pt x)
def Gd (px) := P.Good N o px J1 J2 (P.wire eG eF eS)
noncomputable def vwR (px W U St) (ω : P.Mk N) := cutT (P.Gd N o J1 J2 eG eF eS px) St (trace St (P.prover N o px J1 J2 (P.wire eG eF eS) (N.tab mk W ω) (U + ex0 ω.2)) [])
noncomputable def vwS (px St τ) := cutT (P.Gd N o J1 J2 eG eF eS px) St (trace St (P.simul N px enc dK (P.wire eG eF eS) st τ) [])
variable {P N o J1 J2 enc dK eG eF eS mk st}
theorem wire_out (St s g a y c h r) (e : play St (P.wire eG eF eS s g a y c) h = some r) : ∃ q, (P.qch (St (r.1.take (r.1.length - 11)))).map (·.1) = some q ∧ r.1.getLast? = some (List.ofFn fun j => c (P.ps q j)).flatten := by
  simp only [wire, tA, tB, play_bind, sendK, play, play_chal, check, Option.bind_eq_some_iff] at e
  obtain ⟨b, -, ζ, -, e⟩ := e
  split_ifs at e; swap; cases e
  simp only [play, play_chal, play_bind, Option.bind_eq_some_iff] at e
  obtain ⟨q, e1, d, e2, e3⟩ := e
  cases e3
  obtain ⟨X, x⟩ := play_pre _ _ _ _ e2
  have := rr_msgs _ _ _ _ _ _ _ _ e2
  refine ⟨q.1, ?_, by simp⟩
  rw [← x, List.append_assoc _ X, List.take_left' (by rw [← x] at this; simp at this ⊢; omega), e1]; rfl
theorem enc_inj : Function.Injective fun c : Fin P.t → P.Col => (List.ofFn fun j => P.encC (c j)).flatten := fun c c' e => funext fun j => by
  have := congrFun (List.ofFn_injective (List.eq_iff_flatten_eq.mpr ⟨e, by simp [encC, Function.comp_def]⟩)) j
  obtain ⟨a, b⟩ := List.append_inj this (by simp)
  exact Prod.ext (funext fun i => by simpa [ex0] using vec_inj a i i.2) (by simpa using b)
/-- a released run is its own cut trace -/
theorem vw_rel (ni : N.NI ≤ N.nc * N.nt) (px W U St ω v) (e : view St (P.prover N o px J1 J2 (P.wire eG eF eS) (N.tab mk W ω) (U + ex0 ω.2)) = some v) :
    P.vwR N o J1 J2 eG eF eS mk px W U St ω = v ∧ P.Gd N o J1 J2 eG eF eS px fun n => St (v.take n) :=
  have g : P.Gd N o J1 J2 eG eF eS px fun n => St (v.take n) := fun y => by cases ((view_fx _ _ _).mp e).symm.trans (sync ni wire_ok _ _ _ _ _ y)
  ⟨by rw [vwR, trace_view e, cut_all ⟨_, g, fun _ _ => rfl⟩], g⟩
variable [Fintype Cell] {ε : ℝ} (hP : P.OK ε)
include hP
theorem col2 (f u x) : ((P.colM N f u x).2 : K) = (cmb P.BK P.K1 (u ·)).eval (ι x) := by
  rw [colM, dif_pos]
  simp only [cmb, BK, eval_finsetSum, eval_mul, eval_C, eval_map, eval₂_hom]; exact sum_mem fun i _ => mul_mem (u i).2 (hP.kk.2.1 _)
theorem col_enc (f u x) : P.colF N f u x = P.encC (P.colM N f u x) := by
  rw [encC, col2 hP, colF]; exact congrArg (· ++ _) (vec_congr fun i l => by rw [ex0, dif_pos l]; rfl)
theorem ans_ok (ni : N.NI ≤ N.nc * N.nt) (px W U St ω x) (e : P.opn st (P.Gd N o J1 J2 eG eF eS px) St (P.vwR N o J1 J2 eG eF eS mk px W U St ω) x) : P.ans (P.vwR N o J1 J2 eG eF eS mk px W U St ω) (st x) = P.leaf N mk W U ω x := by
  obtain ⟨q, a, b⟩ := of_decide_eq_true e
  generalize hv : P.vwR N o J1 J2 eG eF eS mk px W U St ω = v at a
  rw [pos] at a; split_ifs at a with g
  replace hv := cut_view (fun cs y => mt (sync ni wire_ok cs _ _ 0 0) y) hv g
  simp only [view, prover, play_chal, play, play_bind, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hv
  obtain ⟨r, ⟨_, -, _, -, y⟩, rfl⟩ := hv
  obtain ⟨_, c, d⟩ := wire_out _ _ _ _ _ _ _ _ y
  cases a.symm.trans c
  simp only [col_enc hP] at d
  rw [ans, enc_inj (Option.some.inj ((epsilon_spec (p := fun c : Fin P.t → P.Col => r.1.getLast? = some (List.ofFn fun j => P.encC (c j)).flatten) ⟨_, d⟩).symm.trans d)) |> congrFun, b]; rfl
variable (kd : N.kd = 16 * P.H) (z : N.HZ P.w P.t mk J1 J2)
include kd z
/-- every column is uniform -/
theorem leaf_unif (t0 : 0 < P.t) (W U x) : Unif (P.leaf N mk W U · x) := by
  have k0 : 1 ≤ N.kd := by have := z.off.2; omega
  have b0 : P.B 0 = 1 := (hP.mon 0).1.natDegree_eq_zero.mp (hP.mon 0).2
  have u := Unif.unit.add (P.leaf N mk W U · x) fun d => ⟨(fun p => trunc 1 (fun _ => ex0 d.1 p.1) p.2, fun c => if c.1 = 0 then d.2 else 0), fun ω => ⟨rfl, Prod.ext (funext fun i => ?_) (Subtype.ext ?_)⟩⟩
  · intro c; simpa using u ((), c)
  · have := NL.tab_add (W := W) (δ := fun i => trunc 1 fun _ => ex0 d.1 i) (fun i c n => by
      have : c < 1 ∧ i < P.w := by by_contra y; exact n (by simp only [trunc, ex0]; split_ifs with a b; exacts [(y ⟨a, b⟩).elim, rfl, rfl])
      exact ⟨this.2, by omega, z.zone i this.2 c (by omega)⟩) ω
    refine (congrArg (fun f : ℕ → ℕ → F => (cmb P.B N.kd (f i)).eval (P.pt x)) this).trans ?_
    simp only [Pi.add_apply, cmb_add, eval_add, cmb_tr P.B k0]; simp [cmb, b0, ex0, leaf, colM]
  · simp only [leaf, Prod.snd_add, Subfield.coe_add, col2 hP]
    rw [cmb_congr _ (g := (fun c => ((U + ex0 ω.2) c : K)) + trunc 1 fun _ => (d.2 : K)) fun c l => by simp only [Pi.add_apply, ex0, dif_pos l, trunc, Nat.lt_one_iff]; split_ifs <;> simp [add_assoc],
      cmb_add, eval_add, cmb_tr P.BK (show 1 ≤ P.K1 by unfold K1; omega)]
    simp [cmb, BK, b0]
variable (h : N.OK ε) (ho : o ≠ 0 ∧ o ≠ 1) (hd : ∀ m, dK (enc m) = (m.getD · 0)) (ps : ∀ q j, st (P.ps q j) = j)
include h ho hd ps
theorem law (px W U) (R : ∀ ω : P.Mk N, N.Rel (N.bits P.w (N.tab mk W ω)) px) (St) : ∀ v ≠ [], pr (P.vwR N o J1 J2 eG eF eS mk px W U St · = v) = pr (P.vwS N o J1 J2 enc dK eG eF eS st px St · = v) :=
  trace_law hP kd h ho hd z wire_ok ps W U R St
omit hP kd z h ho hd ps
variable {V Ky Z : Type} [Fintype V] [Fintype Ky] [Fintype Z] [Nonempty V] [Nonempty Ky] (T : Ky → V → P.Col) (P N o J1 J2 enc dK eG eF eS mk st)
/-- one attempt on true coins: leaf x is hs x (column + T key salt, salt); St reads the key and all digests -/
noncomputable def realC (px W U) (hs : Fin P.n → P.Col × V → Z) (St : Ky → (Fin P.n → Z) → List (List K) → Cell) :=
  real T hs (fun k d => P.opn st (P.Gd N o J1 J2 eG eF eS px) (St k d)) (P.leaf N mk W U) fun k d => P.vwR N o J1 J2 eG eF eS mk px W U (St k d)
/-- the law D(statement): no table, no mask set -/
noncomputable def idealC (px) (hs : Fin P.n → P.Col × V → Z) (St : Ky → (Fin P.n → Z) → List (List K) → Cell) :=
  ideal T hs (fun k d => P.opn st (P.Gd N o J1 J2 eG eF eS px) (St k d)) (fun _ _ v x => P.ans v (st x)) fun k d => P.vwS N o J1 J2 enc dK eG eF eS st px (St k d)
variable {T P N o J1 J2 enc dK eG eF eS mk st}
include hP kd z h ho hd ps
theorem coset (t0 : 0 < P.t) (hT : DU T) (px W U) (R : ∀ ω : P.Mk N, N.Rel (N.bits P.w (N.tab mk W ω)) px) (hs : Fin P.n → P.Col × V → Z) (St) :
    DV (P.n * (Fintype.card Z / Fintype.card V)) (P.realC N o J1 J2 eG eF eS mk st T px W U hs St) (P.idealC N o J1 J2 enc dK eG eF eS st T px hs St) := by
  have := one_tree (h := hs) (an := fun _ _ v x => P.ans v (st x)) hT (leaf_unif hP kd z t0 W U) [] (fun k d => law (eG := eG) (eF := eF) (eS := eS) hP kd z h ho hd ps px W U R (St k d)) fun k d ω x => ans_ok hP h.ni.2.1 px W U (St k d) ω x
  rwa [Fintype.card_fin] at this
/-- m adaptive attempts; statement, tables, offsets, hashes and strategy of each read all earlier releases. -/
theorem coset_many (t0 : 0 < P.t) (hT : DU T) (px : List (Out (Fin P.n) V Ky Z (List (List K))) → _) (W : Bool → List _ → _) (U : Bool → List _ → _) (R : ∀ b l (ω : P.Mk N), N.Rel (N.bits P.w (N.tab mk (W b l) ω)) (px l))
    (hs : List _ → _) (St : List _ → _) (m : ℕ) (φ) (h0 : ∀ l, 0 ≤ φ l) (h1 : ∀ l, φ l ≤ 1) : let re := fun b => seq (fun l => P.realC N o J1 J2 eG eF eS mk st T (px l) (W b l) (U b l) (hs l) (St l)) m [] φ
    (∀ b, |re b - seq (fun l => P.idealC N o J1 J2 enc dK eG eF eS st T (px l) (hs l) (St l)) m [] φ| ≤ √(m * (P.n * (Fintype.card Z / Fintype.card V)) / 2)) ∧
      |re false - re true| ≤ 2 * √(m * (P.n * (Fintype.card Z / Fintype.card V)) / 2) := by
  have a := fun b => many (fun _ => real_ex ..) (fun _ => ideal_ex ..) (fun l => coset (eG := eG) (eF := eF) (eS := eS) hP kd z h ho hd ps t0 hT (px l) (W b l) (U b l) (R b l) (hs l) (St l)) m φ h0 h1
  exact ⟨a, (abs_sub_le _ _ _).trans (by rw [two_mul]; exact add_le_add (a false) ((abs_sub_comm _ _).le.trans (a true)))⟩
end SP
#print axioms SP.coset_many
end TowerProofs
