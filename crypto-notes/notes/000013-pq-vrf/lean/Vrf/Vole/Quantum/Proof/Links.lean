import Vrf.Vole.Quantum.Proof.Runs
/-! # The chains of Vrf.Select for running transcripts and for digests -/
noncomputable section
namespace Vrf.Vole
open Classical Common Qrom Select Vole.Count Function
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ε n : ℝ} (D : R.Doom ε)
  (PS : Tab R X → X.Salt → S.First → Set (Point S)) (n : ℝ)

/-- Few points, and a lucky answer at the last call k of the transcript v. -/
def View.Hits (g : Tab R X) (v : View R X) (k : Pt R X) : Prop :=
  k.inp = v.nm k.top ∧ ((PS g v.σ v.F).ncard : ℝ) ≤ n ∧ v.Wins g (PS g v.σ v.F) D k
/-- The points read the trees and labels alone. -/
def Free : Prop := ∀ g g' : Tab R X, (∀ z : Pt R X, z.free → g' z = g z) → PS g' = PS g
theorem hits_rare {z : Sizes} {N NO Tops : Type} [Fintype NO] [Nonempty NO] [Fintype Tops] [Nonempty Tops]
    {PS : Tab R (z.space S N NO Tops) → _} (fr : Free PS) {M : View R _ → Prop} (k)
    (one : ∀ v v', M v → M v' → k.inp = v.nm k.top → k.inp = v'.nm k.top → k.cell = k → k.free = false → View.Agree k.top v v') (g) :
    mean (cellLaw Pt.cell Pt.law k) (fun w => ind (∃ v, M v ∧ v.Hits D PS n (putCell Pt.cell g k w) k)) ≤ .ofReal (roundErr S z n ε) := by
  by_cases e : ∃ w v, M v ∧ v.Hits D PS n (putCell Pt.cell g k w) k
  · obtain ⟨w₀, v₀, m₀, i₀, c₀, w₀'⟩ := e
    have k0 := w₀'.counts
    have eP (w) : PS (putCell Pt.cell g k w) = PS g := fr _ _ fun y hy => put_off g (fun e => by
      have : y.cell.free = true := by cases y <;> first | exact hy | cases hy
      rw [e, k0.1] at this; cases this) w
    rw [eP] at c₀
    refine le_trans (mean_mono _ fun w _ => ind_mono ?_) (wins_rare g v₀ D c₀ k)
    rintro ⟨v, m, i, -, u⟩
    have A := one v v₀ m m₀ i i₀ k0.2 k0.1
    rw [eP, A.σ, A.F] at u
    exact View.wins_agree A u
  · simp [fun w => ind_neg fun u => e ⟨w, u⟩]

/-! ## Running transcripts -/
namespace View
variable (v : View R X)
def upTo : ℕ → Fin (R.more + 1) → Option R.Msg
  | 0 => fun _ => none
  | r + 1 => if h : r < R.more then update (upTo r) (Fin.ofNat _ (R.more - 1 - r)) (some (v.msgs ⟨r, h⟩)) else upTo r
def script : ℕ → Script R X.Salt
  | 0 => ((v.s, v.σ, v.F, v.m0), none, fun _ => none, none)
  | i + 1 => ((v.s, v.σ, v.F, v.m0), some (v.α, v.β, v.m1), v.upTo i, if i ≤ R.more then none else some (v.a, v.a0))
theorem upTo_at {r : ℕ} (i : Fin R.more) (h : i < r) : v.upTo r (Fin.ofNat _ (R.more - 1 - i)) = some (v.msgs i) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [upTo]
    split_ifs with hr
    · by_cases e : r = i
      · subst e; exact update_self ..
      · rw [update_of_ne fun k => by have := congrArg Fin.val k; simp only [ofNat_val] at this; omega]; exact ih (by omega)
    · exact ih (by omega)
theorem upTo_congr {v v' : View R X} (r : ℕ) (h : ∀ i : Fin R.more, i < r → v.msgs i = v'.msgs i) : v.upTo r = v'.upTo r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [upTo, ih fun i hi => h i (by omega)]
    split_ifs with hr
    · rw [h ⟨r, hr⟩ (by simp)]
    · rfl
theorem agree_upTo (e : Script R X.Salt ↪ X.D) {v v' : View R X} {t} (m : ∀ i ≤ t, v.nm i = e (v.script i))
    (m' : ∀ i ≤ t, v'.nm i = e (v'.script i)) (ht : t ≤ R.more + 2) (h : v.nm t = v'.nm t) : Agree t v v' := by
  have k := e.injective ((m t le_rfl).symm.trans (h.trans (m' t le_rfl)))
  cases t with
  | zero =>
    simp only [script, Prod.mk.injEq, and_true] at k
    exact ⟨k.1, k.2.1, k.2.2.1, k.2.2.2, fun i hi => Nat.le_zero.1 hi ▸ h, nofun, fun _ => by omega, fun _ => by omega⟩
  | succ t =>
    simp only [script, Prod.mk.injEq, Option.some.injEq] at k
    obtain ⟨⟨a, b, c, d⟩, two, up, three⟩ := k
    have ms (r : Fin R.more) (hr : r < t) : v.msgs r = v'.msgs r :=
      Option.some.inj ((v.upTo_at r hr).symm.trans (up ▸ v'.upTo_at r hr))
    refine ⟨a, b, c, d, fun i hi => ?_, fun _ => two, fun r hr => ms r (by omega), fun l => ?_⟩
    · rcases hi.eq_or_lt with rfl | l
      · exact h
      · rw [m i hi, m' i hi]
        cases i with
        | zero => simp only [script, a, b, c, d]
        | succ i => simp only [script, a, b, c, d, two, upTo_congr i fun r hr => ms r (by omega), if_pos (show i ≤ R.more by omega)]
    · simpa only [if_neg (show ¬ t ≤ R.more by omega), Option.some.injEq, Prod.mk.injEq] using three
theorem agree_script (e : Script R X.Salt ↪ X.D) {v v' : View R X} (m : ∀ i, v.nm i = e (v.script i)) (m' : ∀ i, v'.nm i = e (v'.script i))
    {t} (ht : t ≤ R.more + 2) (h : v.nm t = v'.nm t) : Agree t v v' := agree_upTo e (fun i _ => m i) (fun i _ => m' i) ht h
end View
theorem top_le (k : Pt R X) : k.top ≤ R.more + 2 := by cases k <;> simp only [Pt.top] <;> omega
theorem named_running (e : Script R X.Salt ↪ X.D) : Named (C := running R X e) e := ⟨⟨fun _ => rfl, fun _ _ => rfl, rfl⟩, fun _ => rfl, fun _ _ => rfl⟩
theorem running_script (e : Script R X.Salt ↪ X.D) (g s sent σ f q π) (i) :
    ((named_running e).view g s sent σ f q π).nm i = e (((named_running e).view g s sent σ f q π).script i) := by
  have st (r) : ((running R X e).stage g s σ f q π r).1 = ((s, σ, f, π.m0), some (π.α, (running R X e).β g s σ f q π, π.m1),
      ((named_running e).view g s sent σ f q π).upTo r, none) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      by_cases h : r < R.more
      · rw [Chain.stage_succ (h := h), ih, View.upTo, dif_pos h]; rfl
      · rw [View.upTo, dif_neg h, ← ih]; simp only [Chain.stage, dif_neg h]
  cases i with
  | zero => rfl
  | succ i =>
    refine congrArg e ?_
    rw [state, View.script]
    split_ifs with h
    · exact st i
    · have up (r) (hr : R.more ≤ r) : ((named_running e).view g s sent σ f q π).upTo r = ((named_running e).view g s sent σ f q π).upTo R.more := by
        induction r, hr using Nat.le_induction with
        | base => rfl
        | succ r hr ih => rw [View.upTo, dif_neg (by omega), ih]
      rw [Chain.h₃, st, up i (by omega)]; rfl
/-- The chain with no digest. -/
def runChain (e : Script R X.Salt ↪ X.D) : Select.Chain (Pt.Ans (R := R) (X := X)) (Pt R X) (J := 0) fun _ => Unit :=
  ⟨Pt.cell, nofun, nofun, nofun, nofun, fun g _ k => ∃ v : View R X, (∀ i, v.nm i = e (v.script i)) ∧ v.Hits D PS n g k⟩
instance (e : Script R X.Salt ↪ X.D) (k) : Fintype ((runChain D PS n e).Cell k) := inferInstanceAs (Fintype (Fib Pt.cell k))
theorem runChain_ok {z : Sizes} {N NO Tops : Type} [Fintype NO] [Nonempty NO] [Fintype Tops] [Nonempty Tops]
    {PS : Tab R (z.space S N NO Tops) → _} (fr : Free PS) (e) : (runChain D PS n e).Ok Pt.law (fun k => !k.free) (roundErr S z n ε) :=
  ⟨fun _ => nofun, nofun, fun _ _ _ _ _ => id, fun _ _ _ ⟨_, _, u⟩ => ⟨by simp [u.2.2.counts.1], nofun⟩,
    fun g _ k => hits_rare D n fr k (fun _ _ m m' a b _ _ => View.agree_script e m m' (top_le k) (a.symm.trans b)) g⟩

/-! ## Digests -/
/-- The place of a point in the chain: the salt, then the four kinds of message. -/
def Pt.rank : Pt R X → Option ℕ
  | .salt .. => some 0 | .first .. => some 1 | .second .. => some 2 | .next j .. => some (R.more + 2 - j) | .third .. => some (R.more + 3)
  | _ => none
def Pt.out : (z : Pt R X) → z.Ans → X.D
  | .first .., v | .second .., v | .next .., v | .third .., v => v
  | _, _ => Classical.arbitrary _
def Pt.saltAnswer : (z : Pt R X) → z.Ans → X.Salt | .salt .., v => v | _, _ => Classical.arbitrary _
def Pt.σ : Pt R X → X.Salt | .first _ σ .. => σ | _ => Classical.arbitrary _
def View.link (v : View R X) : ℕ → Pt R X
  | 0 => .salt v.s v.sent
  | 1 => .first (if X.binds then some v.s else none) v.σ v.F v.m0
  | 2 => .second (v.nm 0) v.α v.β v.m1
  | i + 3 => if h : i < R.more then .next (Fin.ofNat _ (R.more - 1 - i)) (v.nm (i + 1)) (v.msgs ⟨i, h⟩) else .third (v.nm (i + 1)) v.a v.a0
theorem link_rank (v : View R X) {i} (h : i < R.more + 4) : (v.link i).rank = some i := by
  match i with
  | 0 | 1 | 2 => rfl
  | i + 3 =>
    rw [View.link]
    split_ifs with l <;> simp only [Pt.rank, View.ofNat_val] <;> congr 1 <;> omega
theorem link_inp (v : View R X) (i) : (v.link (i + 2)).inp = v.nm i := by
  cases i with
  | zero => rfl
  | succ i => rw [View.link]; split_ifs <;> rfl
variable (use : Prop) {D₀ : Type} (κ : X.Salt → D₀) (sa : Salting R.St X.Sent X.Salt)
/-- The salt names the statement, where the first digest does not. -/
def View.Salted (v : View R X) : Prop := match sa with | .direct e => v.σ = e (v.s, v.sent) | _ => True
def uses (k : Pt R X) (i : ℕ) : Prop := i ≤ k.top + 1 ∧ (i = 0 → use)
def digChain : Select.Chain (Pt.Ans (R := R) (X := X)) (Pt R X) (J := R.more + 4) (Fin.cases D₀ fun _ => X.D) where
  cell := Pt.cell
  uses k i := uses use k i
  kind z i := z.rank = some i.val ∧ (i.val = 0 → use)
  digest := Fin.cases (fun z v => κ (z.saltAnswer v)) fun _ z v => z.out v
  want := Fin.cases (fun m _ => κ (m 1).σ) fun i m k => if h : i < k.top then (m ⟨i + 2, by have := top_le k; omega⟩).inp else k.inp
  lucky g m k := ∃ v : View R X, (v.Salted sa ∧ ∀ i : Fin _, uses use k i → m i = v.link i) ∧ v.Hits D PS n g k
instance (k) : Fintype ((digChain D PS n use κ sa).Cell k) := inferInstanceAs (Fintype (Fib Pt.cell k))
instance [Fintype D₀] (i : Fin (R.more + 4)) : Fintype (Fin.cases (motive := fun _ => Type) D₀ (fun _ => X.D) i) :=
  Fin.cases ‹_› (fun _ => X.finD) i
instance [Nonempty D₀] (i : Fin (R.more + 4)) : Nonempty (Fin.cases (motive := fun _ => Type) D₀ (fun _ => X.D) i) :=
  Fin.cases ‹_› (fun _ => X.neD) i
variable {use sa} in
theorem agree_links (bind : X.binds ∨ use ∨ ∃ e, sa = .direct e) {k : Pt R X} {v v' : View R X} (s : v.Salted sa) (s' : v'.Salted sa)
    (m : ∀ i, uses use k i → v.link i = v'.link i) (h : v.nm k.top = v'.nm k.top) : View.Agree k.top v v' := by
  have t := top_le k
  have one := m 1 ⟨by omega, nofun⟩
  simp only [View.link, Pt.first.injEq] at one
  refine ⟨?_, one.2.1, one.2.2.1, one.2.2.2, fun i hi => ?_, fun l => ?_, fun r l => ?_, fun l => ?_⟩
  · rcases bind with b | b | ⟨e, rfl⟩
    · simpa [b] using one.1
    · exact (Pt.salt.inj (m 0 ⟨by omega, fun _ => b⟩)).1
    · exact congrArg Prod.fst (e.injective (s.symm.trans (one.2.1.trans s')))
  · rcases hi.eq_or_lt with rfl | l
    · exact h
    · rw [← link_inp, ← link_inp, m (i + 2) ⟨by omega, nofun⟩]
  · exact (Pt.second.inj (m 2 ⟨by omega, nofun⟩)).2
  · have := m (r + 3) ⟨by omega, nofun⟩
    simp only [View.link, dif_pos r.2] at this
    exact (Pt.next.inj this).2.2
  · have := m (R.more + 3) ⟨by omega, nofun⟩
    simp only [View.link, dif_neg (lt_irrefl _)] at this
    exact (Pt.third.inj this).2
theorem digChain_apart : (digChain D PS n use κ sa).Apart := fun _ _ _ a b => Fin.ext (Option.some.inj (a.1.symm.trans b.1))
theorem digChain_ok {z : Sizes} {N NO Tops : Type} [Fintype NO] [Nonempty NO] [Fintype Tops] [Nonempty Tops]
    {PS : Tab R (z.space S N NO Tops) → _} (fr : Free PS) {use : Prop} [Fintype D₀] [Nonempty D₀] {κ : z.Salt → D₀} {sa}
    (hκ : use → (unif z.Salt).map κ = unif D₀) (bind : z.binds ∨ use ∨ ∃ e, sa = .direct e) :
    (digChain D PS n use κ sa).Ok Pt.law (fun k => !k.free) (roundErr S z n ε) where
  counts y i h := by
    refine ⟨by cases y <;> first | rfl | (have := h.1; cases this), ?_, fun y' e => ?_⟩
    · cases i using Fin.cases with
      | zero => cases y <;> first | exact hκ (h.2 rfl) | (have := h.1; simp [Pt.rank] at this; try omega)
      | succ i => cases y <;> first | exact PMF.map_id _ | (have := h.1; cases this)
    · change y'.cell = y.cell at e
      cases y <;> cases y' <;> first | exact e | (have := h.1; cases this; done) | cases e
  later i m m' k h := by
    cases i using Fin.cases with
    | zero => exact congrArg (fun y : Pt R _ => κ y.σ) (h 1 ⟨by simp, by simp⟩ (by simp))
    | succ i =>
      refine dite_congr rfl (fun l => congrArg Pt.inp (h ⟨i + 2, _⟩ ⟨?_, nofun⟩ (Nat.lt_succ_self _))) fun _ => rfl
      exact Nat.succ_le_succ l
  used g m m' k h := fun ⟨v, ⟨s, a⟩, u⟩ => ⟨v, ⟨s, fun i hi => (h i hi).symm.trans (a i hi)⟩, u⟩
  last g m k := fun ⟨v, ⟨_, a⟩, u⟩ => ⟨by simp [u.2.2.counts.1], fun i hi e => by
    have r := link_rank v i.2
    have w := u.2.2
    rw [← a i hi] at r
    change (m i).cell = k at e
    rw [← e] at w
    generalize m i = y at r w
    cases y <;> first | exact w | cases r⟩
  rare g m k := hits_rare D n fr k (fun v v' a b c d _ _ => agree_links bind a.1 b.1 (fun i hi =>
    have l : i < R.more + 4 := by have := top_le k; have := hi.1; omega
    (a.2 ⟨i, l⟩ hi).symm.trans (b.2 ⟨i, l⟩ hi)) (c.symm.trans d)) g
theorem named_digests : Named (C := digests R X) id := ⟨⟨fun _ => rfl, fun _ _ => rfl, rfl⟩, fun _ => rfl, fun _ _ => rfl⟩
/-- In a run, the digests chain up. -/
theorem digests_out (g s sent σ f q π) {i} (h : i ≤ R.more + 2) : let v := (named_digests (R := R) (X := X)).view g s sent σ f q π
    (v.link (i + 1)).out (g (v.link (i + 1))) = v.nm i := by
  intro v
  match i with
  | 0 | 1 => rfl
  | i + 2 =>
    rw [View.link]
    by_cases l : i < R.more
    · rw [dif_pos l, named_digests.nm_le (h := l.le), named_digests.nm_le (h := l), Chain.stage_succ (h := l)]; rfl
    · obtain rfl : i = R.more := by omega
      rw [dif_neg l, named_digests.nm_le (h := le_rfl), named_digests.nm_last]; rfl
theorem digChain_hit {use : Prop} {g : Tab R X} {v : View R X} {k} (s : v.Salted sa) (salt : use → g (.salt v.s v.sent) = v.σ)
    (out : ∀ i ≤ R.more + 2, (v.link (i + 1)).out (g (v.link (i + 1))) = v.nm i) (u : v.Hits D PS n g k) :
    (digChain D PS n use κ sa).Hit g (fun i => v.link i) k := by
  refine ⟨fun i hi => ⟨⟨link_rank v i.2, hi.2⟩, ?_⟩, v, ⟨s, fun _ _ => rfl⟩, u⟩
  cases i using Fin.cases with
  | zero => exact congrArg κ (salt (hi.2 rfl))
  | succ i =>
    have l : i.val + 1 ≤ k.top + 1 := hi.1
    refine (out i (by omega)).trans ?_
    show _ = dite _ _ _
    split_ifs with e
    · exact (link_inp v i).symm
    · rw [u.1, show k.top = i from le_antisymm (not_lt.1 e) (by omega)]
end Vrf.Vole
