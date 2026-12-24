import Vrf.Transparency.Statement.Wrapper
import Vrf.Transparency.Main.List
import Vrf.Vole.Padded.Main
/-! The list proof meets the premises of the wrapper's theorems. -/
noncomputable section
namespace Vrf.Transparency
open Classical Fintype Vrf.Vole
namespace Lists
section
variable {K X R J W : Type} [Field K] [Algebra F2 K] [Fintype K] [Fintype W] {z : Size} (L : Lists K X R J W z)
def bare (u : z.Pad → K) (l : List K) : Fin 2 → K := (z.steps[l.length - 1]?).elim 0 (pads u)
omit [Algebra F2 K] [Fintype K] in
theorem bare_congr {u u' : z.Pad → K} : ∀ l : List K,
    (∀ j < l.length, ∀ t ∈ z.steps[j]?, pads u t = pads u' t) → told (bare u) l = told (bare u') l
  | [], _ => rfl
  | c :: l, h => by
    simp only [told, bare_congr l fun j hj => h j (by simp; omega), bare, List.length_cons, Nat.add_sub_cancel]
    cases e : z.steps[l.length]? with
    | none => rfl
    | some t => simp [h l.length (by simp) t e]
omit [Fintype K] in
theorem shift (s : L.St) (key : J → K) : ∀ l, ∃ δ : z.Pad → K, ∀ u, told (L.sent s key u) l = told (bare (u + δ)) l
  | [] => ⟨0, fun _ => rfl⟩
  | c :: l => by
    obtain ⟨δ, h⟩ := shift s key l
    cases e : z.steps[l.length]? with
    | none => exact ⟨δ, fun u => by simp [told, h, sent, bare, e]⟩
    | some t =>
      have two : ∀ p : z.Pad, p.2.val < 2 := fun ⟨a, i⟩ => i.2.trans_le (by cases a <;> simp [Size.Step.size])
      refine ⟨fun p => if p.1 = t then L.message s key (L.opened s (c :: l)) t ⟨p.2, two p⟩ else δ p, fun u => ?_⟩
      simp only [told, h, sent, bare, e, List.length_cons, Nat.add_sub_cancel, Option.elim_some]
      refine congrArg₂ _ (congrArg _ ?_) ?_
      · funext i
        by_cases hi : i.val < t.size
        · simp [pads, hi, add_comm]
        · simp only [Pi.add_apply, pads, dif_neg hi, add_zero]
          cases t <;> fin_cases i <;> first | rfl | simp [Size.Step.size] at hi
      · refine bare_congr l fun j hj a ha => ?_
        have : a ≠ t := fun c => by
          subst c
          obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 e
          obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 ha
          have := (z.count.2.2.2.1.getElem_inj_iff).1 (e1.trans e2.symm); omega
        funext i; simp [pads, this]
theorem padded : L.Padded := fun s w l =>
  let ⟨δ, h⟩ := L.shift s (fun j => L.key j fun k => algebraMap F2 K (w k)) l
  ⟨δ, fun u => (L.said_eq _ l).trans ((h u).trans (L.said_eq _ l).symm)⟩
omit [Fintype K] [Fintype W] in
theorem onBits : L.OnBits := fun s x κ h => by
  simp only [True, h, Circuit.accepts_map _ _ _ _ (algebraMap F2 K).injective]
end
variable {F : Whole} {T R J W Wit : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists F.G.K (Empty ⊕ T) R J W z}
theorem Sized.two (p : Sized F) : 2 ≤ F.dm + 1 := by have := p.work.2; omega
omit [Fintype T] in
theorem Fit.graded (f : Fit F L) (p : Sized F) : L.rel.Graded (F.dm + 1) := (L.quadratic f.key).2 _ p.two f.quad f.high
theorem Use.honest' (U : L.Use Wit) : U.outer.Honest := fun s w h y hy => by
  obtain rfl : y = (_, L.say s _) := (PMF.mem_support_pure_iff _ _).1 hy
  exact L.complete s _ (U.honest s w h).1
theorem Use.reads (U : L.Use Wit) (h : U.Reads) : U.outer.Reads L.doom := fun s _ c a _ w u _ n =>
  h s w (by_contra fun g => n (L.doom_fails s c a (up w u) g))
theorem Use.carries (U : L.Use Wit) : U.outer.Carries := ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
omit [Fintype T] [Fintype W] in
theorem itself_reads : (itself F L).Reads := fun s x h => ⟨_, rfl, by
  have : Sum.elim (0 : Bits Empty) (x ∘ .inr) = x := by funext i; rcases i with i | i; exacts [i.elim, rfl]
  simpa only [itself, this] using h⟩
theorem Sized.round (p : Sized F) : roundErr (wrap F L).S F.z (card F.G.Chal) (2 / card F.G.K) ≤ 3 / 2 ^ 128 := by
  have a : (card F.G.K : ℝ) = 2 ^ 128 := by exact_mod_cast p.field
  have b : (card F.G.Chal : ℝ) = 2 ^ 121 := by exact_mod_cast p.chal
  unfold roundErr
  rw [show (card (wrap F L).S.K : ℝ) = 2 ^ 128 from a, show (card (wrap F L).S.Chal : ℝ) = 2 ^ 121 from b,
    show (wrap F L).S.ln = 4 from rfl, show (wrap F L).S.dm = F.dm from rfl, p.work.1]
  rcases p.work.2 with ⟨d, g⟩ | ⟨d, g⟩ <;> rw [g, Nat.succ.inj d] <;> norm_num
end Lists
open Transparency.Lists
theorem theorem1_of (h : WholeExtracts) : Theorem1 := fun F T R J W Wit _ _ z L U p f r G α RG E X q n m fit => by
  refine (h (wrap F L) _ _ _ U.outer _ (2 ^ 256) L.doom p.exact.inj (f.graded p) (L.bitwise f.bits) (U.reads r) U.carries
    (by positivity) (.inl rfl)
    (by exact_mod_cast p.digest) (by exact_mod_cast p.com) G α RG E X q n m fit).trans ?_
  refine add_le_add_left ((mul_le_mul_of_nonneg_left p.round (by positivity)).trans_eq ?_) _
  ring
theorem hiding_of (h : WholeHides) : Hiding := fun F T R J W Wit _ _ z L U p f nz big t => by
  have seed : (card F.Seed : ℝ) = 2 ^ 128 := by exact_mod_cast p.seed
  have sent : (card F.z.Sent : ℝ) = 2 ^ 128 := by exact_mod_cast p.sent
  have com : (2 : ℝ) ^ 256 ≤ card F.Com := by exact_mod_cast p.com
  have := h (wrap F L) (2 ^ 256) p.exact (f.graded p) trivial t (by positivity) (by
      show (2 : ℝ) ^ 256 ≤ card F.z.Sent * min (2 ^ card T) (card F.Seed : ℝ)
      rw [seed, sent, min_eq_right (pow_le_pow_right₀ one_le_two big), ← pow_add])
    (by exact_mod_cast p.digest) (com.trans (le_self_pow₀ (le_trans (by norm_num) com) p.groups.ne'))
  have := (paddedHides _ _ _ _ _ _ _ _ _ U.outer _ F.t id Function.injective_id U.honest'
    (fun s w _ l _ => by
      obtain ⟨δ, e⟩ := L.padded s (Sum.elim 0 (U.fill s w)) l
      exact (congrArg (L.rel.heard (S := (wrap F L).S) · l) (PMF.pure_map _ _)).trans 
        (heard_shift (S := (wrap F L).S) (a := L.say s _) (b := L.blank) rfl l δ e))
    (fun s w r y hy => by
      obtain rfl : y = (_, L.say s _) := (PMF.mem_support_pure_iff _ _).1 hy
      exact ⟨(U.honest s w r).2, fun _ => nz s w r⟩)).2 _ _ this
  refine fun G RG E B q n c => (this G RG E B q n c).trans_eq ?_
  show F.t * q / (card F.Seed : ℝ) + n.choose (F.t + 1) / (card F.z.Sent : ℝ) ^ F.t + n * F.faker.stuck + _ = _
  rw [seed, sent]
end Vrf.Transparency
