import Vrf.Symmetric.AesSum.Statement
import Vrf.Symmetric.AesSum.Proof.Graph
import Vrf.Symmetric.AesSum.Proof.Ratio
import Vrf.Symmetric.AesSum.Proof.Tables
import Vrf.Math.Tape
/-! # The listing game on fixed tables: a right guess at a value whose edge is not spanned -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Vrf.Core Function Vrf.Tape
open scoped ENNReal

theorem share_shift {X : Type} [Fintype X] [AddCommGroup X] (s : X → Prop) (P : (X → X) → Prop) (val : (X → X) → X) (y : X)
    (hP : ∀ f d, P (fun u => f u + if s u then d else 0) ↔ P f)
    (hv : ∀ f d, val (fun u => f u + if s u then d else 0) = val f + d) :
    mean (unif (X → X)) (fun f => ind (P f) * ind (val f = y)) ≤
      (Fintype.card X : ℝ≥0∞)⁻¹ * mean (unif (X → X)) fun f => ind (P f) := by
  have one (d : X) : mean (unif (X → X)) (fun f => ind (P f) * ind (val f = y)) =
      mean (unif (X → X)) fun f => ind (P f) * ind (d = y - val f) := by
    rw [← mean_unif_equiv (Equiv.addRight fun u => if s u then d else 0)]
    refine mean_congr _ fun f _ => ?_
    show ind (P fun u => f u + if s u then d else 0) * ind (val (fun u => f u + if s u then d else 0) = y) = _
    rw [hP, hv, eq_sub_iff_add_eq']
  rw [← mean_const (unif X) (mean _ _), mean_congr _ fun d _ => one d, mean_comm, ← mean_mul]
  exact mean_mono _ fun f _ => by rw [mean_mul, mean_ind_eq, unif_apply, mul_comm]
theorem mean_split {Ω Y : Type} [Fintype Y] (μ : PMF Ω) (k : Ω → Y) (F : Ω → Y → ℝ≥0∞) :
    mean μ (fun ω => F ω (k ω)) = ∑ y, mean μ fun ω => ind (k ω = y) * F ω y := by
  rw [← mean_sum]
  refine mean_congr _ fun ω _ => ?_
  rw [Finset.sum_eq_single (k ω) (fun y _ e => by rw [ind_neg e.symm, zero_mul]) (by simp), ind_pos rfl, one_mul]

namespace Setting
variable (C : Setting) (G : (x : C.Call) → C.Ans x) {α : Type}
def edge (pk : C.PK) (x : C.In) : C.X × C.X := G (.inr (pk, x))
def root (s : C.Seed) : C.X := Hop.eval G (left (C.base s))
def keyOf (s : C.Seed) (P : C.X → C.X) : C.X × C.X := (P (C.root G s), P (C.root G s + C.one))
def val (P : C.X → C.X) (pk : C.PK) (x : C.In) : C.X := P (C.edge G pk x).1 + P (C.edge G pk x).2
/-- The answers to requests, for the map P on blocks. -/
def answers (pk : C.PK) (P : C.X → C.X) : Host C.Sys.Reply := fun _ => fun
  | .output x => some (C.val G P pk x)
  | .act (.inr _) => ()
  | .act (.inl a) => a.elim
  | .peek p => p.elim
/-- The requested inputs. -/
def asked (l : C.Sys.Log) : List C.In := l.filterMap fun | ⟨.output x, _⟩ => some x | _ => none
/-- The key's edge and those of the listed inputs. -/
def edges (pk : C.PK) (l : List C.In) : List (C.X × C.X) := (C.root G pk.1, C.root G pk.1 + C.one) :: l.map (C.edge G pk)
/-- The edge of a requested input was spanned before its first request. -/
def Spanned (pk : C.PK) (l : C.Sys.Log) : Prop := ∃ x l', l' <:+ l ∧ x ∉ C.asked l' ∧ x ∈ C.asked l ∧
  Joined (C.edges G pk (C.asked l')) (C.edge G pk x).1 (C.edge G pk x).2
abbrev isAsk (c : C.Sys.Ask) : Bool := C.requests (.inr c)
abbrev isGuess (c : C.Sys.Ask) : Bool := C.guesses (.inr c)
variable {C G}
theorem mem_asked {l : C.Sys.Log} {x} : x ∈ C.asked l ↔ ∃ r, ⟨.output x, r⟩ ∈ l := by
  simp only [asked, List.mem_filterMap]
  refine ⟨fun ⟨⟨c, r⟩, h, e⟩ => ?_, fun ⟨r, h⟩ => ⟨_, h, rfl⟩⟩
  cases c <;> simp at e
  exact ⟨_, e ▸ h⟩
theorem fits_iff {pk P} {l : C.Sys.Log} : Fits (C.answers G pk P) l ↔ ∀ x r, ⟨.output x, r⟩ ∈ l → r = some (C.val G P pk x) := by
  induction l with
  | nil => simp [Fits]
  | cons e l ih =>
    obtain ⟨c, r⟩ := e
    simp only [Fits, ih, List.mem_cons]
    rcases c with x | (a | g) | p
    · refine ⟨fun h y u e => e.elim (fun e => ?_) (h.2 y u), fun h => ⟨h _ _ (.inl rfl), fun y u e => h y u (.inr e)⟩⟩
      cases e; exact h.1
    · exact a.elim
    · exact ⟨fun h y u e => e.elim (fun e => by cases e) (h.2 y u), fun h => ⟨rfl, fun y u e => h y u (.inr e)⟩⟩
    · exact p.elim
theorem asked_le {h : Host C.Sys.Reply} {p : Prog C.Sys.Ask C.Sys.Reply α} {n} (hp : Law.Calls C.isAsk p n) :
    ∀ u ∈ (run h p []).support, (C.asked u.2).length ≤ n := fun u hu => by
  have := lawWith_grows (μ := fun l => ((C.asked l).length : ℕ∞)) (k := 1) (fun x l r hr => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    cases x <;> simp [asked, isAsk, requests]) hp [] u hu
  simpa [asked] using this

/-- Under a random function with the key's two images set. -/
theorem guess_fun (s : C.Seed) (y : C.X × C.X) {p : Prog C.Sys.Ask C.Sys.Reply α} {g} (hp : Law.Calls C.isGuess p g) :
    mean (unif (C.X → C.X)) (fun f => mean (run (C.answers G (s, y)
      (update (update f (C.root G s) y.1) (C.root G s + C.one) y.2)) p []) fun u => ind (C.Early u.2 ∧ ¬ C.Spanned G (s, y) u.2)) ≤
      g * (Fintype.card C.X : ℝ≥0∞)⁻¹ := by
  let U (f : C.X → C.X) := update (update f (C.root G s) y.1) (C.root G s + C.one) y.2
  let B (f : C.X → C.X) (l : C.Sys.Log) : C.Sys.Ask → Prop
    | .act (.inr g) => ¬ Joined (C.edges G (s, y) (C.asked l)) (C.edge G (s, y) g.1).1 (C.edge G (s, y) g.1).2 ∧
        C.val G (U f) (s, y) g.1 = g.2
    | _ => False
  refine le_trans (mean_mono _ fun f _ => mean_mono _ fun u hu => ind_mono fun ⟨⟨x, v, l', hl, fr, ho⟩, ns⟩ => ?main)
    (guess (unif _) (fun f => C.answers G (s, y) (U f)) B C.isGuess _ ?hc ?sh p g hp)
  case main =>
    refine ever_iff.2 ⟨_, l', hl, fun j => ns ⟨x, l', (List.suffix_cons _ _).trans hl, fun m => ?_, mem_asked.2 ⟨_, ho⟩, j⟩, ?_⟩
    · exact (mem_asked.1 m).elim fr.2
    · exact (Option.some.inj (fits_iff.1 (mem_run hu trivial).2 _ _ ho)).symm
  case hc => rintro f l (x | (a | g) | p) h <;> first | rfl | exact h.elim
  case sh =>
    rintro l (x | (a | g) | p) h
    · cases h
    · exact a.elim
    · by_cases j : Joined (C.edges G (s, y) (C.asked l)) (C.edge G (s, y) g.1).1 (C.edge G (s, y) g.1).2
      · exact mean_le _ fun f _ => by rw [ind_neg (p := B f l (.act (.inr g))) fun h => h.1 j, mul_zero]; exact zero_le
      obtain ⟨k, hk, ne, hc⟩ : ∃ k : C.X → Prop, (∀ e ∈ C.edges G (s, y) (C.asked l), k e.1 ↔ k e.2) ∧
          ¬ (k (C.edge G (s, y) g.1).1 ↔ k (C.edge G (s, y) g.1).2) ∧ ¬ k (C.root G s) := by
        obtain ⟨k, hk⟩ := not_forall.1 j
        obtain ⟨hk, ne⟩ := Classical.not_imp.1 hk
        by_cases c : k (C.root G s)
        · exact ⟨(¬ k ·), fun e he => not_congr (hk e he), fun e => ne (not_iff_not.1 e), not_not.2 c⟩
        · exact ⟨k, hk, ne, c⟩
      have hc' : ¬ k (C.root G s + C.one) := fun e => hc ((hk _ List.mem_cons_self).2 e)
      have comm (f d u) : U (fun u => f u + if k u then d else 0) u = U f u + if k u then d else 0 := by
        by_cases e : u = C.root G s + C.one
        · simp [U, e, hc']
        by_cases e' : u = C.root G s
        · subst e'; simp [U, update_of_ne e, hc]
        simp [U, update_of_ne e, update_of_ne e']
      refine le_trans (mean_mono _ fun f _ => mul_le_mul_right (ind_mono And.right) _)
        (share_shift k (fun f => Fits (C.answers G (s, y) (U f)) l) (fun f => C.val G (U f) (s, y) g.1) g.2 (fun f d => ?_) fun f d => ?_)
      · simp only [fits_iff]
        refine forall₃_congr fun x r m => iff_of_eq (congrArg (r = some ·) ?_)
        have := hk _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_asked.2 ⟨r, m⟩)))
        simp only [val, comm, this]
        rw [add_add_add_comm, C.xor, add_zero]
      · simp only [val, comm]
        rw [add_add_add_comm]
        by_cases k (C.edge G (s, y) g.1).1 <;> by_cases k (C.edge G (s, y) g.1).2 <;> simp_all
    · exact p.elim

/-- Under a random permutation. -/
theorem guess_perm (s : C.Seed) {p : C.PK → Prog C.Sys.Ask C.Sys.Reply α} {n g} (hn : ∀ pk, Law.Calls C.isAsk (p pk) n)
    (hg : ∀ pk, Law.Calls C.isGuess (p pk) g) :
    mean (unif (Equiv.Perm C.X)) (fun π => mean (run (C.answers G (s, C.keyOf G s π) π) (p (s, C.keyOf G s π)) [])
      fun u => ind (C.Early u.2 ∧ ¬ C.Spanned G (s, C.keyOf G s π) u.2)) ≤
      rho C.X (2 * n + 2) * (g * (Fintype.card C.X : ℝ≥0∞)⁻¹) := by
  let ψ (y : C.X × C.X) (u : α × C.Sys.Log) := ind ((C.Early u.2 ∧ ¬ C.Spanned G (s, y) u.2) ∧ (C.asked u.2).length ≤ n)
  let F (f : C.X → C.X) (y : C.X × C.X) := mean (run (C.answers G (s, y) f) (p (s, y)) []) (ψ y)
  calc _ ≤ mean (unif (Equiv.Perm C.X)) fun π => F π (C.keyOf G s π) :=
        mean_mono _ fun π _ => mean_mono _ fun u hu => ind_mono fun h => ⟨h, asked_le (hn _) u hu⟩
    _ ≤ rho C.X (2 * n + 2) * mean (unif (C.X → C.X)) fun f => F f (C.keyOf G s f) := by
        rw [mean_split _ (fun π : Equiv.Perm C.X => C.keyOf G s π) fun π => F π, mean_split _ (C.keyOf G s) F, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        simp only [F, ← mean_mul]
        refine views _ _ (fun π : Equiv.Perm C.X => C.answers G (s, y) π) (C.answers G (s, y)) _ _ _ fun a l _ => ?_
        by_cases c : (C.asked l).length ≤ n
        swap
        · exact mean_le _ fun π _ => by simp only [ψ, ind_neg fun h : _ ∧ _ => c h.2, mul_zero]; exact zero_le
        simp only [← mul_assoc, mean_mul_const, mul_comm _ (rho _ _)]
        simp only [mul_assoc, ← ind_and, mean_mul]
        rw [← mul_assoc]
        refine mul_le_mul_left (perm_le_fun ((C.edges G (s, y) (C.asked l)).flatMap fun e => [e.1, e.2]).toFinset ?_
          (fun f => Fits (C.answers G (s, y) f) l ∧ C.keyOf G s f = y) fun f f' h e => ?_) _
        · refine (List.toFinset_card_le _).trans ?_
          simp [edges, List.length_flatMap, comp_def]; omega
        · have e' (a) (ha : a ∈ C.edges G (s, y) (C.asked l)) : f' a.1 = f a.1 ∧ f' a.2 = f a.2 :=
            ⟨e _ (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨a, ha, by simp⟩)),
              e _ (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨a, ha, by simp⟩))⟩
          refine ⟨fits_iff.2 fun x r m => ?_, h.2 ▸ Prod.ext (e' _ List.mem_cons_self).1 (e' _ List.mem_cons_self).2⟩
          have := e' _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_asked.2 ⟨r, m⟩)))
          rw [fits_iff.1 h.1 x r m, val, val, this.1, this.2]
    _ ≤ _ := by
        gcongr
        rw [mean_update (C.root G s + C.one)]
        refine mean_le _ fun v' _ => ?_
        rw [mean_update (C.root G s)]
        refine mean_le _ fun v _ => le_trans (mean_mono _ fun f _ => ?_) (guess_fun (G := G) s (v, v') (hg (s, v, v')))
        have : C.keyOf G s (update (update f (C.root G s) v) (C.root G s + C.one) v') = (v, v') := by
          simp [keyOf, update_of_ne (show C.root G s ≠ C.root G s + C.one by simpa using C.step)]
        rw [this]
        exact mean_mono _ fun u _ => ind_mono And.left
end Setting
end Vrf.Symmetric.AesSum
