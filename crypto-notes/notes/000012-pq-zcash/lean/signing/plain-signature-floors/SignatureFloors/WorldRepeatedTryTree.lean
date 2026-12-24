-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.WorldSingleTryForger
import SignatureFloors.WorldRepeatedTryDefs
/-! K tries: the tree, and its failure probability on a fresh oracle. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
open CellLearner
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable [Tilt R0 X Y]

lemma Law.iid_lawK {Ω : Type} [Fintype Ω] (L : Law Ω) : ∀ n : ℕ,
    ∃ (C : Type) (_ : Fintype C) (LC : Law C) (e : C → List Ω), (∀ c, (e c).length = n) ∧
      ∀ G, (LC.E fun c => G (e c)) = L.iid n [] G
  | 0 => ⟨Unit, inferInstance, Law.unif Unit, fun _ => [], fun _ => rfl, fun G => by simp [Law.iid]⟩
  | n + 1 => by
      obtain ⟨C, _, LC, e, h1, h2⟩ := Law.iid_lawK L n
      exact ⟨C × Ω, inferInstance, LC.prod L, fun p => p.2 :: e p.1, fun p => by simp [h1],
        fun G => by rw [Law.E_prod, Law.iid_succ, ← h2]⟩

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par}
variable (H : Finset X → SK × (X → Option Y)) (pk : PK) (tb : X → Option Y) (Hv : Finset X)

def ctK (Ys : Finset X) (g : X → Y) : X → Option Y := fun x => ((tb x).or ((H Ys).2 x)).or (tabf g Ys x)
def evK (Ys : Finset X) (r : S × Bool × List X) : Prop :=
  r.2.1 = true ∧ ∀ x ∈ r.2.2, (H Ys).2 x ≠ none ∨ x ∈ Hv ∪ Ys → tb x ≠ none
def KT : List ((M × R) × (X → Y)) → Finset X → Q X Y (Option (M × S × List X))
  | [], _ => .ret none
  | p :: l, Ys => (cache (ctK H tb Ys p.2) ((sc.tryT (H Ys).1 pk p.1).traceK fun r cl => (r, cl))).bind
      fun r => if evK H tb Hv Ys r.1 then .ret (some (p.1.1, r.1.1, r.1.2.2))
        else KT l (Ys ∪ r.2.toFinset)

lemma KT_cons (p l Ys u) : (sc.KT H pk tb Hv (p :: l) Ys).run u =
    if evK H tb Hv Ys ((sc.tryT (H Ys).1 pk p.1).run (over (ctK H tb Ys p.2) u)) then
      some (p.1.1, ((sc.tryT (H Ys).1 pk p.1).run (over (ctK H tb Ys p.2) u)).1,
        ((sc.tryT (H Ys).1 pk p.1).run (over (ctK H tb Ys p.2) u)).2.2)
    else (sc.KT H pk tb Hv l
      (Ys ∪ ((sc.tryT (H Ys).1 pk p.1).calls (over (ctK H tb Ys p.2) u)).toFinset)).run u := by
  rw [KT, Q.run_bind, cache_run, Q.run_traceK]
  split_ifs <;> rfl

lemma KT_depth (h : sc.Hyp pa) : ∀ l Ys, (sc.KT H pk tb Hv l Ys).Depth (l.length * pa.q)
  | [], _ => trivial
  | p :: l, Ys => by
      rw [List.length_cons, show (l.length + 1) * pa.q = pa.q + l.length * pa.q by ring, KT]
      refine Q.Depth.bind (fun r => ?_) (cache_depth _ (Q.Depth.traceK _ (sc.tryT_depthR h _ _ _)))
      split_ifs
      · trivial
      · exact KT_depth h l _

lemma KT_indep {u u' : X → Y} : ∀ l Ys, (∀ x, tb x = none → x ∉ Ys → u' x = u x) →
    (sc.KT H pk tb Hv l Ys).run u' = (sc.KT H pk tb Hv l Ys).run u
  | [], _, _ => rfl
  | p :: l, Ys, h => by
      have e : over (ctK H tb Ys p.2) u' = over (ctK H tb Ys p.2) u := by
        funext x
        cases hc : ctK H tb Ys p.2 x with
        | some y => simp [over, hc]
        | none =>
          have hc' := hc
          simp only [ctK, Option.or_eq_none_iff, tabf_none] at hc'
          simp [over, hc, h x hc'.1.1 hc'.2]
      rw [KT_cons, KT_cons, e, KT_indep l _ fun x h1 h2 => h x h1 fun h3 => h2 (mem_union_left _ h3)]

lemma KT_some {Q0 qS v0 : ℕ} (hb : sc.Bounds Q0 qS v0) {u : X → Y} {r} : ∀ l Ys,
    (sc.KT H pk tb Hv l Ys).run u = some r → r.1 ∈ l.map (fun p => p.1.1) ∧ r.2.2.length ≤ v0 ∧
      (∀ x ∈ r.2.2, tb x = none → x ∉ Hv) ∧
      ∀ f : X → Y, (∀ x y, tb x = some y → f x = y) → (∀ x ∈ r.2.2, tb x = none → f x = u x) →
        (sc.Ver pk r.1 r.2.1).run f = true
  | [], _, h => by simp [KT, Q.run] at h
  | p :: l, Ys, h => by
      rw [KT_cons] at h
      split_ifs at h with hev
      · obtain rfl := Option.some.inj h
        simp only [evK, tryT, Q.run_bind, Q.run_traceK] at hev ⊢
        refine ⟨by simp, (hb.ver _ _ _).len _, fun x hx hn hH =>
          hev.2 x hx (Or.inr (mem_union_left _ hH)) hn, fun f h1 h2 => ?_⟩
        refine (Q.congr _ (g := f) fun x hx => ?_).1.trans hev.1
        cases ht : tb x with
        | some y => simp [over, ctK, ht, h1 x y ht]
        | none =>
          have h3 := hev.2 x hx
          have h4 : (H Ys).2 x = none := by by_contra hn; exact h3 (Or.inl hn) ht
          have h5 : x ∉ Ys := fun hn => h3 (Or.inr (mem_union_right _ hn)) ht
          rw [h2 x hx ht]
          simp [over, ctK, ht, h4, tabf_none.2 h5]
      · obtain ⟨a, b⟩ := KT_some hb l _ h
        exact ⟨List.mem_cons_of_mem _ a, b⟩

lemma KT_fail (h : sc.Hyp pa) {ε : ℝ} (hε : ε ≤ 1) {N : ℕ}
    (hG : ∀ Ys : Finset X, Ys.card ≤ N → ε ≤ sc.bet pk tb (Hv ∪ Ys) (H Ys).1 (H Ys).2) :
    ∀ (n : ℕ) (Ys : Finset X), Ys.card + n * pa.q ≤ N →
      ((sc.rho.prod (Law.pi sc.μ)).iid n [] fun l => (Law.pi sc.μ).E fun u =>
        ind ((sc.KT H pk tb Hv l Ys).run u = none)) ≤ (1 - ε) ^ n
  | 0, _, _ => by simpa [Law.iid] using Law.E_le _ fun _ => ind_le_one _
  | n + 1, Ys, hY => by
      let t := fun p : (M × R) × (X → Y) => sc.tryT (H Ys).1 pk p.1
      let Dm := fun p u => Ys ∪ ((t p).calls (over (ctK H tb Ys p.2) u)).toFinset
      have hc : ∀ p u g, (∀ x ∈ Dm p u, g x = u x) →
          (t p).run (over (ctK H tb Ys p.2) g) = (t p).run (over (ctK H tb Ys p.2) u) ∧
          (t p).calls (over (ctK H tb Ys p.2) g) = (t p).calls (over (ctK H tb Ys p.2) u) :=
        fun p u g hg => Q.congr _ fun x hx => by
          simp only [over, hg x (mem_union_right _ (List.mem_toFinset.2 hx))]
      have e : ∀ l p, ((Law.pi sc.μ).E fun u => ind ((sc.KT H pk tb Hv (p :: l) Ys).run u = none))
          = (Law.pi sc.μ).E fun u => (1 - ind (evK H tb Hv Ys ((t p).run (over (ctK H tb Ys p.2) u))))
            * (Law.pi sc.μ).E fun u' => ind ((sc.KT H pk tb Hv l (Dm p u)).run u' = none) := by
        intro l p
        rw [pi_stop sc.μ (Dm p) fun u g hg => by simp only [Dm, (hc p u g hg).2]]
        congr 1; funext u
        rw [← Law.E_mul]
        congr 1; funext u'
        obtain ⟨c1, c2⟩ := hc p u (fun x => if x ∈ Dm p u then u x else u' x) fun x hx => if_pos hx
        simp only [t] at c1 c2
        rw [KT_cons, c1, c2]
        split_ifs with hev
        · rw [ind_pos hev, ind_neg (by simp)]; ring
        · rw [ind_neg hev, sub_zero, one_mul,
            sc.KT_indep H pk tb Hv (u := u') l _ fun x _ h2 => if_neg h2]
      have hp : 0 ≤ (1 - ε) ^ n := pow_nonneg (by linarith) _
      rw [Law.iid_succ]
      simp only [e]
      rw [Law.iid_comm]
      refine le_trans (b := (sc.rho.prod (Law.pi sc.μ)).E fun p => (Law.pi sc.μ).E fun u =>
        (1 - ind (evK H tb Hv Ys ((t p).run (over (ctK H tb Ys p.2) u)))) * (1 - ε) ^ n)
        (Law.E_mono _ fun p => ?_) ?_
      · rw [Law.iid_comm]
        refine Law.E_mono _ fun u => ?_
        rw [Law.iid_mul]
        refine mul_le_mul_of_nonneg_left (KT_fail h hε hG n _ ?_) (sub_nonneg.2 (ind_le_one _))
        have h1 := card_union_le Ys ((t p).calls (over (ctK H tb Ys p.2) u)).toFinset
        have h2 := (List.toFinset_card_le _).trans
          ((sc.tryT_depthR h (H Ys).1 pk p.1).len (over (ctK H tb Ys p.2) u))
        rw [add_mul] at hY
        simp only [Dm, t] at *
        omega
      · simp only [Law.E_mul', Law.E_sub, Law.E_const]
        rw [pow_succ']
        refine mul_le_mul_of_nonneg_right (sub_le_sub_left ((hG Ys (by omega)).trans_eq ?_) _) hp
        rw [bet, Law.E_prod]
        congr 1; funext ρ
        rw [pi_stop sc.μ (fun _ => Ys) fun _ _ _ => rfl]
        congr 1; funext g; congr 1; funext u
        have : over tb (over (H Ys).2 fun x => if x ∈ Ys then g x else u x) = over (ctK H tb Ys g) u := by
          funext x
          by_cases h2 : x ∈ Ys <;> cases h1 : tb x <;> cases h3 : (H Ys).2 x <;>
            simp [over, ctK, tabf, h1, h2, h3]
        rw [this]; rfl

lemma signedK (ms : List M) : ∀ n : ℕ, ((sc.rho.prod (Law.pi sc.μ)).iid n [] fun l =>
    ind (∃ p ∈ l, p.1.1 ∈ ms)) ≤ n * (ms.length / Fintype.card M)
  | 0 => by simp [Law.iid, ind]
  | n + 1 => by
      rw [Law.iid_succ]
      refine le_trans (Law.iid_mono _ _ _ (H := fun l => ind (∃ p ∈ l, p.1.1 ∈ ms)
        + (ms.length / Fintype.card M : ℝ)) fun l => ?_) ?_
      · by_cases hl : ∃ p ∈ l, p.1.1 ∈ ms
        · rw [ind_pos hl]
          exact (Law.E_le _ fun _ => ind_le_one _).trans (le_add_of_nonneg_right (by positivity))
        · rw [ind_neg hl, zero_add, Law.E_prod]
          refine le_trans (Law.E_mono _ fun ρ => Law.E_le _ fun g => ind_mono ?_) (sc.pr_signed ms)
          rintro ⟨p, hp, hm⟩
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hm
          · exact absurd ⟨p, hp, hm⟩ hl
      · rw [Law.iid_add, Law.iid_const]
        have := signedK ms n
        push_cast; linarith
end Scheme
end PlainSigFloors
